# SPDX-License-Identifier: MIT
"""Exact nix-archive-1 and NAR-MS-SMT v1 reference implementation in pure Python.

Implements:
1. Canonical `nix-archive-1` binary wire serialization (`serialize_nar`, `serialize_obj`,
   `serialize_entry`, `serialize_dir_entries`) matching `NarDistributed/NarSpec.lean`.
2. Exact 9-bit prefix-free lexicographic key codec (`encode_lex_key_int`) matching
   `NarDistributed/LexOrderBridge.lean`.
3. Exact full-depth Merkle-Sum Sparse Merkle Tree (`ExactMsSmt`) with domain-separated
   FIPS 180-4 SHA-256 (`hashlib.sha256`), compressed sparse wire proofs
   (`CompressedSmtProof`), inclusion/non-inclusion verification, and `proof_left_offset`,
   bit-for-bit identical to `NarDistributed/MsSmt.lean` and `Main.lean`.
4. Production path-compacted radix MS-SMT (`CompactedMsSmt`) achieving O(log N) hashing,
   update, disjoint merge, proof extraction, and verification while preserving exact
   order-independence and exact legacy NAR `proof_left_offset`.
5. Out-of-order `os.pwrite` scatter-gather NAR reconstruction.
"""

from __future__ import annotations

import hashlib
import os
import struct
import tempfile
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union


# ---------------------------------------------------------------------------
# 1. Official nix-archive-1 Wire Format (matches NarDistributed/NarSpec.lean)
# ---------------------------------------------------------------------------

def pad_len(n: int) -> int:
    return (8 - (n % 8)) % 8


_ZERO_PADS = tuple(b"\x00" * i for i in range(8))


def nar_str(bs: bytes) -> bytes:
    n = len(bs)
    return struct.pack("<Q", n) + bs + _ZERO_PADS[(8 - (n & 7)) & 7]


TOK_NAR_MAGIC = nar_str(b"nix-archive-1")
TOK_LPAREN = nar_str(b"(")
TOK_RPAREN = nar_str(b")")
TOK_TYPE = nar_str(b"type")
TOK_REGULAR = nar_str(b"regular")
TOK_EXECUTABLE = nar_str(b"executable")
TOK_EMPTY = nar_str(b"")
TOK_CONTENTS = nar_str(b"contents")
TOK_SYMLINK = nar_str(b"symlink")
TOK_TARGET = nar_str(b"target")
TOK_DIRECTORY = nar_str(b"directory")
TOK_ENTRY = nar_str(b"entry")
TOK_NAME = nar_str(b"name")
TOK_NODE = nar_str(b"node")

NAR_MAGIC_BYTES = TOK_NAR_MAGIC                                    # 24 bytes
DIR_OPEN_BYTES = TOK_LPAREN + TOK_TYPE + TOK_DIRECTORY             # 56 bytes
DIR_CLOSE_BYTES = TOK_RPAREN                                       # 16 bytes
NAR_DIR_HEADER_BYTES = NAR_MAGIC_BYTES + DIR_OPEN_BYTES            # 80 bytes
REG_NONEXEC_PREFIX = TOK_LPAREN + TOK_TYPE + TOK_REGULAR + TOK_CONTENTS
REG_EXEC_PREFIX = (
    TOK_LPAREN + TOK_TYPE + TOK_REGULAR + TOK_EXECUTABLE + TOK_EMPTY + TOK_CONTENTS
)
SYMLINK_PREFIX = TOK_LPAREN + TOK_TYPE + TOK_SYMLINK + TOK_TARGET
ENTRY_PREFIX = TOK_ENTRY + TOK_LPAREN + TOK_NAME


@dataclass(frozen=True)
class Regular:
    executable: bool
    contents: bytes


@dataclass(frozen=True)
class Symlink:
    target: bytes


@dataclass(frozen=True)
class Directory:
    entries: Tuple[Tuple[bytes, "NarObj"], ...]


NarObj = Union[Regular, Symlink, Directory]
NarEntry = Tuple[bytes, NarObj]


def entry_header_len(name: bytes) -> int:
    """Exact byte length preceding `serialize_obj(obj)` inside `serialize_entry((name, obj))`."""
    return 64 + len(nar_str(name))


def serialize_obj(obj: NarObj) -> bytes:
    if isinstance(obj, Regular):
        prefix = REG_EXEC_PREFIX if obj.executable else REG_NONEXEC_PREFIX
        return prefix + nar_str(obj.contents) + TOK_RPAREN
    if isinstance(obj, Symlink):
        return SYMLINK_PREFIX + nar_str(obj.target) + TOK_RPAREN
    if isinstance(obj, Directory):
        sorted_entries = sorted(obj.entries, key=lambda kv: kv[0])
        parts = [DIR_OPEN_BYTES]
        for entry in sorted_entries:
            parts.append(serialize_entry(entry))
        parts.append(DIR_CLOSE_BYTES)
        return b"".join(parts)
    raise TypeError(f"Unsupported NarObj: {type(obj)!r}")


def serialize_entry(entry: NarEntry) -> bytes:
    name, obj = entry
    return ENTRY_PREFIX + nar_str(name) + TOK_NODE + serialize_obj(obj) + TOK_RPAREN


def serialize_dir_entries(entries: Sequence[NarEntry]) -> bytes:
    return b"".join(serialize_entry(e) for e in entries)


def serialize_nar(obj: NarObj) -> bytes:
    return NAR_MAGIC_BYTES + serialize_obj(obj)


def sha256_bytes(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# 2. 9-Bit Prefix-Free Order-Preserving Key Codec (matches LexOrderBridge.lean)
# ---------------------------------------------------------------------------

def encode_lex_key_int(max_bytes: int, name: bytes) -> int:
    """Encode `name` (len <= max_bytes) into a `9 * max_bytes`-bit MSB-first integer.

    Each present byte emits `1 || bits8MSB(b)` (9 bits); trailing unused slots emit
    9 zero bits. Python integer order `<` is strictly isomorphic to unsigned-byte
    lexicographic order (`byteListLt`).
    """
    n = len(name)
    if n > max_bytes:
        raise ValueError(f"Entry name length {n} exceeds max_bytes={max_bytes}")
    acc = 0
    for b in name:
        acc = (acc << 9) | 0x100 | b
    rem = max_bytes - n
    if rem:
        acc <<= 9 * rem
    return acc


def key_bit(key_int: int, bit_depth: int, level_from_root: int) -> int:
    """Return MSB-first bit at `level_from_root` in `[0, bit_depth - 1]`."""
    return (key_int >> (bit_depth - 1 - level_from_root)) & 1


# ---------------------------------------------------------------------------
# 3. Domain-Separated SHA-256 HashSpec (matches Main.lean bit-for-bit)
# ---------------------------------------------------------------------------

EMPTY_TAG = b"nar-ms-smt-v1:empty"
LEAF_TAG = b"nar-ms-smt-v1:leaf"
BRANCH_TAG = b"nar-ms-smt-v1:branch"
COMPACT_LEAF_TAG = b"nar-ms-smt-v1:cleaf"
COMPACT_BRANCH_TAG = b"nar-ms-smt-v1:cbranch"

_EMPTY_LEAF_HASH = hashlib.sha256(EMPTY_TAG).digest()
_PACK_U64BE = struct.Struct(">Q").pack
_EMPTY_TOWER_CACHE: List[bytes] = [_EMPTY_LEAF_HASH]
U64_MAX = (1 << 64) - 1


def _check_u64(val: int, label: str = "weight") -> None:
    if not isinstance(val, int) or isinstance(val, bool) or val < 0 or val > U64_MAX:
        raise OverflowError(f"{label} out of unsigned 64-bit range [0, 2^64-1]: {val}")


def _check_key_range(key_int: int, bit_depth: int) -> None:
    if bit_depth < 0:
        raise ValueError(f"Negative bit_depth: {bit_depth}")
    if (
        not isinstance(key_int, int)
        or isinstance(key_int, bool)
        or key_int < 0
        or key_int >= (1 << bit_depth)
    ):
        raise ValueError(f"key_int out of [0, 2^{bit_depth}-1] range: {key_int}")


def leaf_hash_bytes(entry_bytes: bytes, weight: int) -> bytes:
    _check_u64(weight, "leaf_weight")
    h = hashlib.sha256(LEAF_TAG)
    h.update(entry_bytes)
    h.update(_PACK_U64BE(weight))
    return h.digest()


def branch_hash_bytes(left_hash: bytes, right_hash: bytes, weight: int) -> bytes:
    _check_u64(weight, "branch_weight")
    h = hashlib.sha256(BRANCH_TAG)
    h.update(left_hash)
    h.update(right_hash)
    h.update(_PACK_U64BE(weight))
    return h.digest()


def empty_hash_at_height(height: int) -> bytes:
    """Return cached empty-subtree digest at height `h` from bottom (0 = leaf level)."""
    cache = _EMPTY_TOWER_CACHE
    while len(cache) <= height:
        prev = cache[-1]
        cache.append(branch_hash_bytes(prev, prev, 0))
    return cache[height]


# ---------------------------------------------------------------------------
# 4. Exact Full-Depth MS-SMT (100% Bit-for-Bit Identical to Lean 4 MsSmt.lean)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CompressedSmtProof:
    """Sparse Merkle-sum wire proof omitting empty-subtree siblings."""
    bit_depth: int
    # Tuple of (level_from_root, sib_hash, sib_weight) for non-empty siblings only.
    siblings: Tuple[Tuple[int, bytes, int], ...]

    def wire_size_bytes(self) -> int:
        """Exact wire footprint: 2B bitLen + 2B count + len(siblings)*(2B level + 32B hash + 8B weight)."""
        return 4 + len(self.siblings) * 42


class _ExactNode:
    __slots__ = ("height", "digest", "weight", "left", "right", "leaf_hash_val")

    def __init__(
        self,
        height: int,
        digest: bytes,
        weight: int,
        left: Optional["_ExactNode"] = None,
        right: Optional["_ExactNode"] = None,
        leaf_hash_val: Optional[bytes] = None,
    ) -> None:
        self.height = height
        self.digest = digest
        self.weight = weight
        self.left = left
        self.right = right
        self.leaf_hash_val = leaf_hash_val


def _mk_exact_branch(height: int, left: Optional[_ExactNode], right: Optional[_ExactNode]) -> Optional[_ExactNode]:
    if left is None and right is None:
        return None
    lh = empty_hash_at_height(height - 1) if left is None else left.digest
    lw = 0 if left is None else left.weight
    rh = empty_hash_at_height(height - 1) if right is None else right.digest
    rw = 0 if right is None else right.weight
    w = lw + rw
    return _ExactNode(height, branch_hash_bytes(lh, rh, w), w, left, right)


class ExactMsSmt:
    """Exact full-depth MS-SMT matching `NarDistributed/MsSmt.lean` & `Main.lean` bit-for-bit."""

    def __init__(self, max_bytes: int, root: Optional[_ExactNode] = None) -> None:
        self.max_bytes = max_bytes
        self.bit_depth = 9 * max_bytes
        self.root = root
        empty_hash_at_height(self.bit_depth)

    @property
    def root_hash(self) -> bytes:
        if self.root is None:
            return empty_hash_at_height(self.bit_depth)
        return self.root.digest

    @property
    def sum_weight(self) -> int:
        return 0 if self.root is None else self.root.weight

    def insert_hashed(self, key_int: int, lhash: bytes, weight: int) -> None:
        self.root = self._insert_node(self.root, self.bit_depth, key_int, lhash, weight)

    def insert_entry_bytes(self, name: bytes, entry_bytes: bytes) -> None:
        k = encode_lex_key_int(self.max_bytes, name)
        w = len(entry_bytes)
        lh = leaf_hash_bytes(entry_bytes, w)
        self.root = self._insert_node(self.root, self.bit_depth, k, lh, w)

    def _insert_node(
        self,
        node: Optional[_ExactNode],
        height: int,
        key_int: int,
        lhash: bytes,
        weight: int,
    ) -> _ExactNode:
        if height == 0:
            return _ExactNode(0, lhash, weight, None, None, lhash)
        bit = (key_int >> (height - 1)) & 1
        left = None if node is None else node.left
        right = None if node is None else node.right
        if bit == 0:
            left = self._insert_node(left, height - 1, key_int, lhash, weight)
        else:
            right = self._insert_node(right, height - 1, key_int, lhash, weight)
        res = _mk_exact_branch(height, left, right)
        assert res is not None
        return res

    def merge(self, other: "ExactMsSmt") -> "ExactMsSmt":
        if self.max_bytes != other.max_bytes:
            raise ValueError("Cannot merge ExactMsSmt instances with different max_bytes")
        return ExactMsSmt(self.max_bytes, self._merge_nodes(self.root, other.root))

    def _merge_nodes(
        self, a: Optional[_ExactNode], b: Optional[_ExactNode]
    ) -> Optional[_ExactNode]:
        if a is None:
            return b
        if b is None:
            return a
        if a.height == 0:
            return a
        left = self._merge_nodes(a.left, b.left)
        right = self._merge_nodes(a.right, b.right)
        return _mk_exact_branch(a.height, left, right)

    def extract_proof(self, key_int: int) -> CompressedSmtProof:
        siblings: List[Tuple[int, bytes, int]] = []
        node = self.root
        depth = self.bit_depth
        for level in range(depth):
            if node is None:
                break
            bit = (key_int >> (depth - 1 - level)) & 1
            if bit == 0:
                sib = node.right
                node = node.left
            else:
                sib = node.left
                node = node.right
            if sib is not None:
                siblings.append((level, sib.digest, sib.weight))
        return CompressedSmtProof(depth, tuple(siblings))

    @staticmethod
    def verify_proof(
        leaf_digest: bytes,
        leaf_weight: int,
        key_int: int,
        proof: CompressedSmtProof,
    ) -> Tuple[bytes, int]:
        depth = proof.bit_depth
        _check_key_range(key_int, depth)
        _check_u64(leaf_weight, "leaf_weight")
        if len(leaf_digest) != 32:
            raise ValueError(f"Invalid leaf_digest length: {len(leaf_digest)}")
        sib_map: Dict[int, Tuple[bytes, int]] = {}
        for lvl, sh, sw in proof.siblings:
            if not (0 <= lvl < depth):
                raise ValueError(f"Sibling level out of bounds [0, {depth - 1}]: {lvl}")
            if lvl in sib_map:
                raise ValueError(f"Duplicate sibling level in compressed proof: {lvl}")
            if len(sh) != 32:
                raise ValueError(f"Invalid sibling digest length: {len(sh)}")
            _check_u64(sw, "sib_weight")
            sib_map[lvl] = (sh, sw)
        cur_hash = leaf_digest
        cur_weight = leaf_weight
        for level in range(depth - 1, -1, -1):
            height_below = depth - 1 - level
            bit = (key_int >> height_below) & 1
            sib = sib_map.get(level)
            if sib is None:
                sh = empty_hash_at_height(height_below)
                sw = 0
            else:
                sh, sw = sib
            next_weight = cur_weight + sw
            _check_u64(next_weight, "sum_weight")
            cur_weight = next_weight
            if bit == 0:
                cur_hash = branch_hash_bytes(cur_hash, sh, cur_weight)
            else:
                cur_hash = branch_hash_bytes(sh, cur_hash, cur_weight)
        return cur_hash, cur_weight

    @staticmethod
    def proof_left_offset(key_int: int, proof: CompressedSmtProof) -> int:
        depth = proof.bit_depth
        total = 0
        for level, _sh, sw in proof.siblings:
            if (key_int >> (depth - 1 - level)) & 1:
                total += sw
        return total


# ---------------------------------------------------------------------------
# 5. Production Path-Compacted Radix MS-SMT (O(log N) hashing & proofs)
# ---------------------------------------------------------------------------

def _compact_leaf_digest(key_int: int, bit_depth: int, lhash: bytes, weight: int) -> bytes:
    key_bytes = key_int.to_bytes((bit_depth + 7) // 8, "big")
    h = hashlib.sha256(COMPACT_LEAF_TAG)
    h.update(key_bytes)
    h.update(lhash)
    h.update(_PACK_U64BE(weight))
    return h.digest()


def _compact_branch_digest(split_bit: int, lh: bytes, rh: bytes, weight: int) -> bytes:
    h = hashlib.sha256(COMPACT_BRANCH_TAG)
    h.update(struct.pack(">H", split_bit))
    h.update(lh)
    h.update(rh)
    h.update(_PACK_U64BE(weight))
    return h.digest()


@dataclass(frozen=True)
class CompactedSmtProof:
    """Path-compacted radix MS-SMT proof containing only actual branch splits (O(log N))."""
    bit_depth: int
    # Tuple of (split_level_from_root, direction_bit_taken, sib_hash, sib_weight)
    steps: Tuple[Tuple[int, int, bytes, int], ...]
    # For non-inclusion proofs that terminate at an existing different leaf:
    terminal_leaf: Optional[Tuple[int, bytes, int]] = None

    def wire_size_bytes(self) -> int:
        base = 4 + len(self.steps) * 43
        if self.terminal_leaf is not None:
            base += ((self.bit_depth + 7) // 8) + 40
        return base


class _CLeaf:
    __slots__ = ("key_int", "leaf_hash", "weight", "digest")

    def __init__(self, key_int: int, bit_depth: int, leaf_hash: bytes, weight: int) -> None:
        self.key_int = key_int
        self.leaf_hash = leaf_hash
        self.weight = weight
        self.digest = _compact_leaf_digest(key_int, bit_depth, leaf_hash, weight)


class _CBranch:
    __slots__ = ("split_level", "prefix_key", "left", "right", "weight", "digest")

    def __init__(
        self,
        split_level: int,
        prefix_key: int,
        left: Union["_CLeaf", "_CBranch"],
        right: Union["_CLeaf", "_CBranch"],
    ) -> None:
        self.split_level = split_level
        self.prefix_key = prefix_key
        self.left = left
        self.right = right
        self.weight = left.weight + right.weight
        self.digest = _compact_branch_digest(split_level, left.digest, right.digest, self.weight)


_CNode = Union[_CLeaf, _CBranch]


def _first_diff_level(k1: int, k2: int, bit_depth: int) -> int:
    """Return MSB-first bit index `[0, bit_depth - 1]` where `k1` and `k2` first differ."""
    xor = k1 ^ k2
    return bit_depth - xor.bit_length()


def _node_rep_key(node: _CNode) -> int:
    return node.key_int if isinstance(node, _CLeaf) else node.prefix_key


class CompactedMsSmt:
    """Production path-compacted radix MS-SMT (PATRICIA / crit-bit Merkle-Sum trie).

    Properties:
    - O(N) memory, O(log N) average insert, disjoint merge, proof extraction, and verification.
    - Order-independent canonical structure: any insertion permutation or disjoint merge
      reduction topology produces the identical `root_hash` and `sum_weight`.
    - Exact `proof_left_offset` equals the exact legacy `nix-archive-1` entry byte offset.
    """

    def __init__(self, max_bytes: int, root: Optional[_CNode] = None) -> None:
        self.max_bytes = max_bytes
        self.bit_depth = 9 * max_bytes
        self.root = root

    @property
    def root_hash(self) -> bytes:
        if self.root is None:
            return _EMPTY_LEAF_HASH
        return self.root.digest

    @property
    def sum_weight(self) -> int:
        return 0 if self.root is None else self.root.weight

    def insert_hashed(self, key_int: int, lhash: bytes, weight: int) -> None:
        leaf = _CLeaf(key_int, self.bit_depth, lhash, weight)
        self.root = self._insert_node(self.root, leaf)

    def insert_entry_bytes(self, name: bytes, entry_bytes: bytes) -> None:
        k = encode_lex_key_int(self.max_bytes, name)
        w = len(entry_bytes)
        lh = leaf_hash_bytes(entry_bytes, w)
        self.insert_hashed(k, lh, w)

    def _insert_node(self, node: Optional[_CNode], leaf: _CLeaf) -> _CNode:
        if node is None:
            return leaf
        depth = self.bit_depth
        if isinstance(node, _CLeaf):
            if node.key_int == leaf.key_int:
                return leaf
            diff = _first_diff_level(node.key_int, leaf.key_int, depth)
            shift = depth - 1 - diff
            if (leaf.key_int >> shift) & 1:
                return _CBranch(diff, node.key_int, node, leaf)
            return _CBranch(diff, leaf.key_int, leaf, node)
        # node is _CBranch
        if leaf.key_int != node.prefix_key:
            diff = _first_diff_level(leaf.key_int, node.prefix_key, depth)
            if diff < node.split_level:
                shift = depth - 1 - diff
                if (leaf.key_int >> shift) & 1:
                    return _CBranch(diff, node.prefix_key, node, leaf)
                return _CBranch(diff, leaf.key_int, leaf, node)
        shift = depth - 1 - node.split_level
        if (leaf.key_int >> shift) & 1:
            new_right = self._insert_node(node.right, leaf)
            return _CBranch(node.split_level, node.prefix_key, node.left, new_right)
        new_left = self._insert_node(node.left, leaf)
        return _CBranch(node.split_level, node.prefix_key, new_left, node.right)

    def merge(self, other: "CompactedMsSmt") -> "CompactedMsSmt":
        if self.max_bytes != other.max_bytes:
            raise ValueError("Cannot merge CompactedMsSmt instances with different max_bytes")
        return CompactedMsSmt(self.max_bytes, self._merge_nodes(self.root, other.root))

    def _merge_nodes(self, a: Optional[_CNode], b: Optional[_CNode]) -> Optional[_CNode]:
        if a is None:
            return b
        if b is None:
            return a
        if isinstance(a, _CLeaf):
            return self._insert_node(b, a)
        if isinstance(b, _CLeaf):
            return self._insert_node(a, b)
        depth = self.bit_depth
        ka = a.prefix_key
        kb = b.prefix_key
        if ka != kb:
            diff = _first_diff_level(ka, kb, depth)
            if diff < a.split_level and diff < b.split_level:
                shift = depth - 1 - diff
                if (ka >> shift) & 1:
                    return _CBranch(diff, kb, b, a)
                return _CBranch(diff, ka, a, b)
        if a.split_level == b.split_level:
            left = self._merge_nodes(a.left, b.left)
            right = self._merge_nodes(a.right, b.right)
            assert left is not None and right is not None
            return _CBranch(a.split_level, a.prefix_key, left, right)
        if a.split_level < b.split_level:
            shift = depth - 1 - a.split_level
            if (kb >> shift) & 1:
                right = self._merge_nodes(a.right, b)
                assert right is not None
                return _CBranch(a.split_level, a.prefix_key, a.left, right)
            left = self._merge_nodes(a.left, b)
            assert left is not None
            return _CBranch(a.split_level, a.prefix_key, left, a.right)
        # b.split_level < a.split_level
        shift = depth - 1 - b.split_level
        if (ka >> shift) & 1:
            right = self._merge_nodes(a, b.right)
            assert right is not None
            return _CBranch(b.split_level, b.prefix_key, b.left, right)
        left = self._merge_nodes(a, b.left)
        assert left is not None
        return _CBranch(b.split_level, b.prefix_key, left, b.right)

    def extract_proof(self, key_int: int) -> CompactedSmtProof:
        depth = self.bit_depth
        steps: List[Tuple[int, int, bytes, int]] = []
        node = self.root
        if node is None:
            return CompactedSmtProof(depth, (), None)
        while isinstance(node, _CBranch):
            lvl = node.split_level
            bit = (key_int >> (depth - 1 - lvl)) & 1
            if bit == 0:
                steps.append((lvl, 0, node.right.digest, node.right.weight))
                node = node.left
            else:
                steps.append((lvl, 1, node.left.digest, node.left.weight))
                node = node.right
        # node is _CLeaf
        if node.key_int == key_int:
            return CompactedSmtProof(depth, tuple(steps), None)
        return CompactedSmtProof(
            depth, tuple(steps), (node.key_int, node.leaf_hash, node.weight)
        )

    @staticmethod
    def _validate_steps(steps: Sequence[Tuple[int, int, bytes, int]], depth: int) -> None:
        prev_lvl = -1
        for lvl, bit, sh, sw in steps:
            if not (0 <= lvl < depth) or lvl <= prev_lvl:
                raise ValueError(
                    f"Non-monotonic or out-of-range split_level: prev={prev_lvl}, lvl={lvl}, depth={depth}"
                )
            if bit not in (0, 1):
                raise ValueError(f"Invalid direction bit: {bit}")
            if len(sh) != 32:
                raise ValueError(f"Invalid sibling digest length: {len(sh)}")
            _check_u64(sw, "sib_weight")
            prev_lvl = lvl

    @staticmethod
    def verify_inclusion(
        key_int: int,
        lhash: bytes,
        weight: int,
        proof: CompactedSmtProof,
    ) -> Tuple[bytes, int]:
        if proof.terminal_leaf is not None:
            raise ValueError("Non-inclusion proof supplied to verify_inclusion")
        depth = proof.bit_depth
        _check_key_range(key_int, depth)
        _check_u64(weight, "leaf_weight")
        if len(lhash) != 32:
            raise ValueError(f"Invalid leaf digest length: {len(lhash)}")
        CompactedMsSmt._validate_steps(proof.steps, depth)
        cur_hash = _compact_leaf_digest(key_int, depth, lhash, weight)
        cur_weight = weight
        for lvl, bit, sh, sw in reversed(proof.steps):
            expected_bit = (key_int >> (depth - 1 - lvl)) & 1
            if bit != expected_bit:
                raise ValueError("Proof direction bit disagrees with key")
            next_weight = cur_weight + sw
            _check_u64(next_weight, "sum_weight")
            cur_weight = next_weight
            if bit == 0:
                cur_hash = _compact_branch_digest(lvl, cur_hash, sh, cur_weight)
            else:
                cur_hash = _compact_branch_digest(lvl, sh, cur_hash, cur_weight)
        return cur_hash, cur_weight

    @staticmethod
    def verify_non_inclusion(
        key_int: int,
        proof: CompactedSmtProof,
    ) -> Tuple[bytes, int]:
        depth = proof.bit_depth
        _check_key_range(key_int, depth)
        if not proof.steps and proof.terminal_leaf is None:
            return _EMPTY_LEAF_HASH, 0
        if proof.terminal_leaf is None:
            raise ValueError("Missing terminal leaf for non-inclusion proof")
        other_key, other_lhash, other_w = proof.terminal_leaf
        _check_key_range(other_key, depth)
        _check_u64(other_w, "terminal_leaf_weight")
        if len(other_lhash) != 32:
            raise ValueError(f"Invalid terminal leaf digest length: {len(other_lhash)}")
        if other_key == key_int:
            raise ValueError("Key is actually present in tree")
        CompactedMsSmt._validate_steps(proof.steps, depth)
        cur_hash = _compact_leaf_digest(other_key, depth, other_lhash, other_w)
        cur_weight = other_w
        for lvl, bit, sh, sw in reversed(proof.steps):
            if bit != ((key_int >> (depth - 1 - lvl)) & 1):
                raise ValueError("Proof direction disagrees with query key")
            if bit != ((other_key >> (depth - 1 - lvl)) & 1):
                raise ValueError("Proof direction disagrees with terminal leaf key")
            next_weight = cur_weight + sw
            _check_u64(next_weight, "sum_weight")
            cur_weight = next_weight
            if bit == 0:
                cur_hash = _compact_branch_digest(lvl, cur_hash, sh, cur_weight)
            else:
                cur_hash = _compact_branch_digest(lvl, sh, cur_hash, cur_weight)
        return cur_hash, cur_weight

    @staticmethod
    def proof_left_offset(proof: CompactedSmtProof) -> int:
        total = 0
        for _lvl, bit, _sh, sw in proof.steps:
            if bit == 1:
                total += sw
        return total

    def to_sorted_items(self) -> List[Tuple[int, bytes, int]]:
        out: List[Tuple[int, bytes, int]] = []

        def _walk(n: Optional[_CNode]) -> None:
            if n is None:
                return
            if isinstance(n, _CLeaf):
                out.append((n.key_int, n.leaf_hash, n.weight))
            else:
                _walk(n.left)
                _walk(n.right)

        _walk(self.root)
        return out


# ---------------------------------------------------------------------------
# 6. Out-of-Order os.pwrite Scatter-Gather NAR Reconstruction
# ---------------------------------------------------------------------------

def scatter_gather_pwrite_fd(
    fd: int,
    total_dir_bytes: int,
    packets: Sequence[Tuple[int, bytes]],
) -> None:
    """Write a complete legacy `nix-archive-1` directory archive out-of-order via `os.pwrite`.

    `packets` is an arbitrary-order sequence of `(dir_offset, serialized_entry_bytes)` pairs
    where `dir_offset` comes directly from `proof_left_offset`.
    """
    total_nar_size = 80 + total_dir_bytes + 16
    os.ftruncate(fd, total_nar_size)
    os.pwrite(fd, NAR_DIR_HEADER_BYTES, 0)
    os.pwrite(fd, DIR_CLOSE_BYTES, 80 + total_dir_bytes)
    for dir_off, entry_bytes in packets:
        os.pwrite(fd, entry_bytes, 80 + dir_off)


def scatter_gather_pwrite_bytes(
    total_dir_bytes: int,
    packets: Sequence[Tuple[int, bytes]],
) -> bytes:
    """Execute real `os.pwrite` scatter-gather into an unlinked temp file and read back bytes."""
    total_nar_size = 80 + total_dir_bytes + 16
    with tempfile.TemporaryFile() as tf:
        fd = tf.fileno()
        scatter_gather_pwrite_fd(fd, total_dir_bytes, packets)
        return os.pread(fd, total_nar_size, 0)


# ---------------------------------------------------------------------------
# 7. Exact Main.lean sampleStoreTree Wire-Parity Self-Test
# ---------------------------------------------------------------------------

EXPECTED_SAMPLE_NAR_LEN = 3104
EXPECTED_SAMPLE_DIR_WEIGHT = 3008
EXPECTED_SAMPLE_NAR_HASH = (
    "05a60e636726e2b791df288c2a0bbf78e9924bc425580c875786fad9bbd51602"
)
EXPECTED_SAMPLE_SMT_ROOT = (
    "334a9b7af66c77b15ab5a24225eb357e0655b5a6929516258a1e370c2c0e1d2b"
)
EXPECTED_ETC_SMT_ROOT = (
    "6b0cdf337f580a0a9d6c2b788d2d6e6bbf9253220bd19e99a2e5a80694dbd98e"
)


def build_lean_sample_store_tree() -> Tuple[Directory, Dict[bytes, Directory]]:
    bin_dir = Directory((
        (b"hello", Regular(True, b'#!/bin/sh\necho "hello from distributed nix"\n')),
        (b"worker", Regular(True, b'#!/bin/sh\nexec "$0" --parallel\n')),
    ))
    etc_dir = Directory((
        (b"config.toml", Regular(False, b'mode = "ms-smt"\nparallel = true\n')),
    ))
    lib_dir = Directory((
        (b"libnar.so", Symlink(b"libnar.so.1")),
        (b"libnar.so.1", Regular(False, b"ELF-MOCK-SHARED-OBJECT-BYTES-0123456789")),
    ))
    share_dir = Directory((
        (b"manifest.json", Regular(False, b'{"format":"nix-archive-1","smt":"ms-smt-lex-v1"}\n')),
    ))
    root = Directory((
        (b"share", share_dir),
        (b"README.md", Regular(False, b"# Distributed NAR Prototype\nVerified in Lean 4.\n")),
        (b"run.sh", Regular(True, b"#!/bin/sh\n./bin/hello\n")),
        (b"bin", bin_dir),
        (b"z-notes.txt", Regular(False, b"End-of-directory sentinel entry.\n")),
        (b"default", Symlink(b"bin/hello")),
        (b"lib", lib_dir),
        (b"etc", etc_dir),
    ))
    return root, {b"bin": bin_dir, b"etc": etc_dir, b"lib": lib_dir, b"share": share_dir}


def verify_lean_parity() -> Dict[str, object]:
    """Assert bit-for-bit wire parity against Lean 4 `Main.lean` (`nar-sim`)."""
    root_dir, subdirs = build_lean_sample_store_tree()
    legacy_nar = serialize_nar(root_dir)
    legacy_hash = sha256_hex(legacy_nar)
    assert len(legacy_nar) == EXPECTED_SAMPLE_NAR_LEN, (
        f"NAR len mismatch: {len(legacy_nar)} != {EXPECTED_SAMPLE_NAR_LEN}"
    )
    assert len(legacy_nar) % 8 == 0
    assert legacy_hash == EXPECTED_SAMPLE_NAR_HASH, (
        f"narHash mismatch: {legacy_hash} != {EXPECTED_SAMPLE_NAR_HASH}"
    )

    max_bytes = 16
    exact_smt = ExactMsSmt(max_bytes)
    compact_smt = CompactedMsSmt(max_bytes)
    entry_blobs: List[Tuple[bytes, bytes]] = []
    for entry in root_dir.entries:
        eb = serialize_entry(entry)
        entry_blobs.append((entry[0], eb))
        exact_smt.insert_entry_bytes(entry[0], eb)
        compact_smt.insert_entry_bytes(entry[0], eb)

    assert exact_smt.sum_weight == EXPECTED_SAMPLE_DIR_WEIGHT
    assert exact_smt.root_hash.hex() == EXPECTED_SAMPLE_SMT_ROOT, (
        f"MS-SMT root mismatch: {exact_smt.root_hash.hex()} != {EXPECTED_SAMPLE_SMT_ROOT}"
    )
    assert compact_smt.sum_weight == EXPECTED_SAMPLE_DIR_WEIGHT

    # Check nested etc/ directory MS-SMT root bit-for-bit
    etc_smt = ExactMsSmt(max_bytes)
    for e in subdirs[b"etc"].entries:
        etc_smt.insert_entry_bytes(e[0], serialize_entry(e))
    assert etc_smt.root_hash.hex() == EXPECTED_ETC_SMT_ROOT
    assert etc_smt.sum_weight == 224

    # Check distributed 4-host disjoint merge topology invariance on BOTH ExactMsSmt & CompactedMsSmt
    rev_blobs = list(reversed(entry_blobs))
    for cls in (ExactMsSmt, CompactedMsSmt):
        shards = []
        for idx in range(0, 8, 2):
            s = cls(max_bytes)
            for nm, eb in rev_blobs[idx : idx + 2]:
                s.insert_entry_bytes(nm, eb)
            shards.append(s)
        t_lin = shards[0].merge(shards[1]).merge(shards[2]).merge(shards[3])
        t_bal = shards[0].merge(shards[3]).merge(shards[1].merge(shards[2]))
        ref = exact_smt if cls is ExactMsSmt else compact_smt
        assert t_lin.root_hash == ref.root_hash and t_lin.sum_weight == ref.sum_weight
        assert t_bal.root_hash == ref.root_hash and t_bal.sum_weight == ref.sum_weight

    # Check exact top-level offsets, non-inclusion, and os.pwrite scatter-gather equality
    expected_top_offsets = {
        b"README.md": 0,
        b"bin": 240,
        b"default": 920,
        b"etc": 1120,
        b"lib": 1512,
        b"run.sh": 2120,
        b"share": 2360,
        b"z-notes.txt": 2776,
    }
    exact_packets: List[Tuple[int, bytes]] = []
    compact_packets: List[Tuple[int, bytes]] = []
    for nm, eb in rev_blobs:
        k = encode_lex_key_int(max_bytes, nm)
        w = len(eb)
        lh = leaf_hash_bytes(eb, w)

        ep = exact_smt.extract_proof(k)
        er, ew = ExactMsSmt.verify_proof(lh, w, k, ep)
        assert er == exact_smt.root_hash and ew == exact_smt.sum_weight
        eoff = ExactMsSmt.proof_left_offset(k, ep)
        assert eoff == expected_top_offsets[nm]
        exact_packets.append((eoff, eb))

        cp = compact_smt.extract_proof(k)
        cr, cw = CompactedMsSmt.verify_inclusion(k, lh, w, cp)
        assert cr == compact_smt.root_hash and cw == compact_smt.sum_weight
        coff = CompactedMsSmt.proof_left_offset(cp)
        assert coff == expected_top_offsets[nm]
        compact_packets.append((coff, eb))

    # Non-inclusion check for absent "etc/shadow"
    absent_k = encode_lex_key_int(max_bytes, b"etc/shadow")
    ni_ep = exact_smt.extract_proof(absent_k)
    ni_er, ni_ew = ExactMsSmt.verify_proof(empty_hash_at_height(0), 0, absent_k, ni_ep)
    assert ni_er == exact_smt.root_hash and ni_ew == exact_smt.sum_weight
    ni_cp = compact_smt.extract_proof(absent_k)
    ni_cr, ni_cw = CompactedMsSmt.verify_non_inclusion(absent_k, ni_cp)
    assert ni_cr == compact_smt.root_hash and ni_cw == compact_smt.sum_weight

    # Real os.pwrite scatter-gather reconstruction (reversed arrival order)
    recon_exact = scatter_gather_pwrite_bytes(exact_smt.sum_weight, exact_packets)
    recon_compact = scatter_gather_pwrite_bytes(compact_smt.sum_weight, compact_packets)
    assert recon_exact == legacy_nar and sha256_hex(recon_exact) == EXPECTED_SAMPLE_NAR_HASH
    assert recon_compact == legacy_nar and sha256_hex(recon_compact) == EXPECTED_SAMPLE_NAR_HASH

    # Check 2-level nested offsets matching Main.lean Section [5]
    expected_nested = {
        (b"bin", b"hello"): 456,
        (b"bin", b"worker"): 720,
        (b"etc", b"config.toml"): 1336,
        (b"lib", b"libnar.so"): 1728,
        (b"lib", b"libnar.so.1"): 1936,
        (b"share", b"manifest.json"): 2576,
    }
    for (p_name, c_name), expected_off in expected_nested.items():
        pk = encode_lex_key_int(max_bytes, p_name)
        p_off = ExactMsSmt.proof_left_offset(pk, exact_smt.extract_proof(pk))
        c_smt = CompactedMsSmt(max_bytes)
        c_entry = None
        for e in subdirs[p_name].entries:
            c_smt.insert_entry_bytes(e[0], serialize_entry(e))
            if e[0] == c_name:
                c_entry = e
        assert c_entry is not None
        ck = encode_lex_key_int(max_bytes, c_name)
        c_off = CompactedMsSmt.proof_left_offset(c_smt.extract_proof(ck))
        full_off = 80 + p_off + entry_header_len(p_name) + len(DIR_OPEN_BYTES) + c_off
        assert full_off == expected_off, f"{p_name}/{c_name}: {full_off} != {expected_off}"
        c_bytes = serialize_entry(c_entry)
        assert legacy_nar[full_off : full_off + len(c_bytes)] == c_bytes

    # Negative security checks: uint64 overflow, negative weight, non-monotonic split_level,
    # out-of-range keys, and leaf tampering must ALL be rejected cleanly.
    def _expect_exc(exc_type: type, fn: Any, msg: str) -> None:
        try:
            fn()
        except exc_type:
            return
        raise AssertionError(f"Expected {exc_type.__name__} for {msg}")

    sample_nm, sample_eb = entry_blobs[0]
    sample_k = encode_lex_key_int(max_bytes, sample_nm)
    sample_w = len(sample_eb)
    sample_lh = leaf_hash_bytes(sample_eb, sample_w)
    good_ep = exact_smt.extract_proof(sample_k)
    good_cp = compact_smt.extract_proof(sample_k)
    assert len(good_ep.siblings) >= 1 and len(good_cp.steps) >= 2

    # 1. ExactMsSmt sum overflow & negative weight & out-of-range key & tampered leaf
    ov_ep = CompressedSmtProof(
        good_ep.bit_depth,
        ((good_ep.siblings[0][0], good_ep.siblings[0][1], U64_MAX),) + good_ep.siblings[1:],
    )
    _expect_exc(OverflowError, lambda: ExactMsSmt.verify_proof(sample_lh, sample_w, sample_k, ov_ep), "exact sum overflow")
    neg_ep = CompressedSmtProof(
        good_ep.bit_depth,
        ((good_ep.siblings[0][0], good_ep.siblings[0][1], -1),) + good_ep.siblings[1:],
    )
    _expect_exc(OverflowError, lambda: ExactMsSmt.verify_proof(sample_lh, sample_w, sample_k, neg_ep), "exact negative sib weight")
    _expect_exc(ValueError, lambda: ExactMsSmt.verify_proof(sample_lh, sample_w, -1, good_ep), "exact negative key")
    _expect_exc(ValueError, lambda: ExactMsSmt.verify_proof(sample_lh, sample_w, 1 << good_ep.bit_depth, good_ep), "exact key >= 2^depth")
    tampered_er, _ = ExactMsSmt.verify_proof(leaf_hash_bytes(sample_eb + b"!", sample_w + 1), sample_w + 1, sample_k, good_ep)
    assert tampered_er != exact_smt.root_hash, "exact tamper must alter root"

    # 2. CompactedMsSmt sum overflow, negative weight, non-monotonic split_level, out-of-range key, tamper
    s0 = good_cp.steps[0]
    ov_cp = CompactedSmtProof(good_cp.bit_depth, ((s0[0], s0[1], s0[2], U64_MAX),) + good_cp.steps[1:], None)
    _expect_exc(OverflowError, lambda: CompactedMsSmt.verify_inclusion(sample_k, sample_lh, sample_w, ov_cp), "compact sum overflow")
    neg_cp = CompactedSmtProof(good_cp.bit_depth, ((s0[0], s0[1], s0[2], -5),) + good_cp.steps[1:], None)
    _expect_exc(OverflowError, lambda: CompactedMsSmt.verify_inclusion(sample_k, sample_lh, sample_w, neg_cp), "compact negative weight")
    reordered_cp = CompactedSmtProof(
        good_cp.bit_depth, (good_cp.steps[1], good_cp.steps[0]) + good_cp.steps[2:], None
    )
    _expect_exc(ValueError, lambda: CompactedMsSmt.verify_inclusion(sample_k, sample_lh, sample_w, reordered_cp), "compact non-monotonic split_level")
    oob_lvl_cp = CompactedSmtProof(
        good_cp.bit_depth, good_cp.steps[:-1] + ((good_cp.bit_depth, 0, s0[2], 0),), None
    )
    _expect_exc(ValueError, lambda: CompactedMsSmt.verify_inclusion(sample_k, sample_lh, sample_w, oob_lvl_cp), "compact split_level >= depth")
    _expect_exc(ValueError, lambda: CompactedMsSmt.verify_inclusion(-1, sample_lh, sample_w, good_cp), "compact negative key")
    _expect_exc(ValueError, lambda: CompactedMsSmt.verify_inclusion(1 << good_cp.bit_depth, sample_lh, sample_w, good_cp), "compact key >= 2^depth")
    tampered_cr, _ = CompactedMsSmt.verify_inclusion(sample_k, sample_lh, sample_w + 8, good_cp)
    assert tampered_cr != compact_smt.root_hash, "compact weight tamper must alter root"
    # Non-inclusion overflow & self-key rejection
    assert ni_cp.terminal_leaf is not None and len(ni_cp.steps) >= 1
    ns0 = ni_cp.steps[0]
    ov_ni_cp = CompactedSmtProof(ni_cp.bit_depth, ((ns0[0], ns0[1], ns0[2], U64_MAX),) + ni_cp.steps[1:], ni_cp.terminal_leaf)
    _expect_exc(OverflowError, lambda: CompactedMsSmt.verify_non_inclusion(absent_k, ov_ni_cp), "compact non-inclusion overflow")
    self_ni_cp = CompactedSmtProof(ni_cp.bit_depth, ni_cp.steps, (absent_k, ni_cp.terminal_leaf[1], ni_cp.terminal_leaf[2]))
    _expect_exc(ValueError, lambda: CompactedMsSmt.verify_non_inclusion(absent_k, self_ni_cp), "compact non-inclusion present key")

    return {
        "status": "PASS",
        "nar_bytes": len(legacy_nar),
        "dir_weight_bytes": exact_smt.sum_weight,
        "nar_hash": legacy_hash,
        "exact_smt_root": exact_smt.root_hash.hex(),
        "compact_smt_root": compact_smt.root_hash.hex(),
        "etc_smt_root": etc_smt.root_hash.hex(),
        "top_level_offsets_verified": len(expected_top_offsets),
        "nested_offsets_verified": len(expected_nested),
        "pwrite_scatter_gather_exact_match": True,
        "negative_security_checks_passed": True,
    }


if __name__ == "__main__":
    result = verify_lean_parity()
    print("Wire-parity self-test PASSED:")
    for k, v in result.items():
        print(f"  {k}: {v}")
