# SPDX-License-Identifier: MIT
# POSIX-safe, zero-eval Makefile for distributed NAR / MS-SMT formal proofs and benchmarks.

LAKE ?= lake
PYTHON ?= python3

LEAN_FILES := \
	NarDistributed.lean \
	Main.lean \
	NarDistributed/NarSpec.lean \
	NarDistributed/FunctionalAnalysis.lean \
	NarDistributed/MsSmt.lean \
	NarDistributed/LexOrderBridge.lean \
	NarDistributed/KaldorHicks.lean \
	NarDistributed/Sha256.lean \
	NarDistributed/FleetQueueing.lean

PY_FILES := \
	bench/nar_protocol.py \
	bench/microbench.py \
	bench/fleet_bench.py \
	bench/scale_sim.py \
	bench/report_charts.py \
	bench/run_all.py

.PHONY: all build sim verify-axioms test-proto bench lint test audit clean

all: build

build:
	$(LAKE) build

sim: build
	$(LAKE) exe nar-sim

verify-axioms: build
	@printf '%s\n' \
		'import pathlib, re, subprocess, sys' \
		'allowed = {"propext", "Classical.choice", "Quot.sound"}' \
		'mod_files = [' \
		'    "NarDistributed/NarSpec.lean",' \
		'    "NarDistributed/FunctionalAnalysis.lean",' \
		'    "NarDistributed/MsSmt.lean",' \
		'    "NarDistributed/LexOrderBridge.lean",' \
		'    "NarDistributed/KaldorHicks.lean",' \
		'    "NarDistributed/Sha256.lean",' \
		'    "NarDistributed/FleetQueueing.lean",' \
		']' \
		'decl_re = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:theorem|lemma)\s+([A-Za-z0-9_.\x27?!]+)")' \
		'ns_re = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")' \
		'end_re = re.compile(r"^end\s+([A-Za-z0-9_.]+)")' \
		'lines = ["import NarDistributed"]' \
		'count = 0' \
		'for fpath in mod_files:' \
		'    ns_stack = []' \
		'    for raw in pathlib.Path(fpath).read_text(encoding="utf-8").splitlines():' \
		'        s = raw.strip()' \
		'        m_ns = ns_re.match(s)' \
		'        m_end = end_re.match(s)' \
		'        if m_ns:' \
		'            ns_stack.append(m_ns.group(1))' \
		'            continue' \
		'        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):' \
		'            ns_stack.pop()' \
		'            continue' \
		'        if s.startswith("private ") or s.startswith("protected "):' \
		'            continue' \
		'        m_d = decl_re.match(s)' \
		'        if m_d:' \
		'            full = ".".join(ns_stack + [m_d.group(1)]) if ns_stack else m_d.group(1)' \
		'            lines.append(f"#print axioms {full}")' \
		'            count += 1' \
		'proc = subprocess.run([sys.argv[1], "env", "lean", "--stdin"], input="\n".join(lines) + "\n", text=True, capture_output=True)' \
		'if proc.returncode != 0:' \
		'    sys.stderr.write(proc.stdout + proc.stderr)' \
		'    sys.exit(proc.returncode)' \
		'bad = []' \
		'checked = 0' \
		'for m_ax in re.finditer(r"(\x27[^\x27]+\x27)\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", proc.stdout, re.S):' \
		'    checked += 1' \
		'    bracket = m_ax.group(2) or ""' \
		'    axs = re.findall(r"[A-Za-z0-9_.]+", bracket)' \
		'    extra = [a for a in axs if a not in allowed]' \
		'    if extra:' \
		'        bad.append((m_ax.group(1), extra))' \
		'if checked != count:' \
		'    sys.exit(f"Axiom count mismatch: checked {checked} vs expected {count}")' \
		'if bad:' \
		'    for nm, ex in bad:' \
		'        sys.stderr.write(f"FORBIDDEN AXIOM {ex}: {nm}\n")' \
		'    sys.exit(1)' \
		'print(f"[verify-axioms] PASS: {checked} public theorems verified across 7 modules (standard axioms only).")' \
		| $(PYTHON) -B - "$(LAKE)"

test-proto:
	$(PYTHON) -B bench/nar_protocol.py

bench:
	$(PYTHON) -B bench/run_all.py

lint:
	@for f in $(PY_FILES); do \
		$(PYTHON) -B -m py_compile "$$f" || exit 1; \
	done
	@printf '%s\n' \
		'import pathlib, re, sys, xml.etree.ElementTree as ET' \
		'lean_files = sys.argv[1].split()' \
		'py_files = sys.argv[2].split()' \
		'svg_files = sorted(str(p) for p in pathlib.Path("bench/charts").glob("*.svg"))' \
		'forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|extern|implemented_by|native_decide|skipKernelTC|sorryAx)\b")' \
		'def strip_lean(src):' \
		'    out = []' \
		'    i = 0' \
		'    n = len(src)' \
		'    depth = 0' \
		'    in_str = False' \
		'    while i < n:' \
		'        if depth > 0:' \
		'            if src[i:i+2] == "/-":' \
		'                depth += 1; i += 2; continue' \
		'            if src[i:i+2] == "-/":' \
		'                depth -= 1; i += 2; continue' \
		'            if src[i] == "\n":' \
		'                out.append("\n")' \
		'            i += 1; continue' \
		'        if in_str:' \
		'            if src[i] == "\\" and i + 1 < n:' \
		'                i += 2; continue' \
		'            if src[i] == "\"":' \
		'                in_str = False' \
		'            if src[i] == "\n":' \
		'                out.append("\n")' \
		'            i += 1; continue' \
		'        if src[i:i+2] == "/-":' \
		'            depth = 1; i += 2; continue' \
		'        if src[i:i+2] == "--":' \
		'            while i < n and src[i] != "\n":' \
		'                i += 1' \
		'            continue' \
		'        if src[i] == "\"":' \
		'            in_str = True; i += 1; continue' \
		'        out.append(src[i]); i += 1' \
		'    return "".join(out)' \
		'for lf in lean_files:' \
		'    raw = pathlib.Path(lf).read_text(encoding="utf-8")' \
		'    if "SPDX-License-Identifier: MIT" not in "\n".join(raw.splitlines()[:5]):' \
		'        sys.exit(f"Missing SPDX header in {lf}")' \
		'    cleaned = strip_lean(raw)' \
		'    for ln, line in enumerate(cleaned.splitlines(), 1):' \
		'        m = forbidden.search(line)' \
		'        if m:' \
		'            sys.exit(f"Forbidden Lean token `{m.group(1)}` at {lf}:{ln}")' \
		'for pf in py_files + ["Makefile"]:' \
		'    head = "\n".join(pathlib.Path(pf).read_text(encoding="utf-8").splitlines()[:5])' \
		'    if "SPDX-License-Identifier: MIT" not in head:' \
		'        sys.exit(f"Missing SPDX header in {pf}")' \
		'if not svg_files:' \
		'    sys.exit("No SVG charts found under bench/charts/")' \
		'for sf in svg_files:' \
		'    raw = pathlib.Path(sf).read_text(encoding="utf-8")' \
		'    if "SPDX-License-Identifier: MIT" not in raw:' \
		'        sys.exit(f"Missing SPDX header in {sf}")' \
		'    root = ET.fromstring(raw)' \
		'    if not root.tag.endswith("svg"):' \
		'        sys.exit(f"Invalid SVG root in {sf}")' \
		'print(f"[lint] PASS: {len(lean_files)} Lean files, {len(py_files)} Python scripts, {len(svg_files)} SVGs, and SPDX headers verified.")' \
		| $(PYTHON) -B - "$(LEAN_FILES)" "$(PY_FILES)"

test: test-proto
	@printf '%s\n' \
		'import json, pathlib, sys' \
		'for jp in ("bench/results/microbench.json", "bench/results/fleet_bench.json", "bench/results/scale_sim.json"):' \
		'    p = pathlib.Path(jp)' \
		'    if not p.is_file():' \
		'        sys.exit(f"Missing {jp}")' \
		'    data = json.loads(p.read_text(encoding="utf-8"))' \
		'    if not isinstance(data, dict) or not data:' \
		'        sys.exit(f"Empty JSON {jp}")' \
		'for cp in ("bench/results/scale_sweep.csv", "bench/results/host_scaling.csv", "bench/results/queue_cadence.csv", "bench/results/kaldor_hicks_surplus.csv"):' \
		'    p = pathlib.Path(cp)' \
		'    if not p.is_file() or len(p.read_text(encoding="utf-8").splitlines()) < 2:' \
		'        sys.exit(f"Invalid CSV {cp}")' \
		'print("[test] PASS: wire-parity self-test, 12 negative crypto checks, and benchmark result artifacts verified.")' \
		| $(PYTHON) -B -

audit: lint test build sim verify-axioms
	@echo "[audit] PASS: all formal proofs, axiom checks, wire-parity tests, and lint checks succeeded."

clean:
	rm -rf .lake bench/__pycache__
	find . -maxdepth 3 \( -name '*.pyc' -o -name '*.tmp' -o -name '*.olean' -o -name '*.ilean' \) -delete
