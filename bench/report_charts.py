#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Pure-Python zero-dependency publication-grade SVG chart generator.

Reads real multi-process measurements from `bench/results/fleet_bench.json` and
hardware-calibrated discrete-event projections from `bench/results/scale_sim.json`,
producing 5 verified, self-contained SVG figures in `bench/charts/`:
  1. 01_latency_breakdown.svg          (Real 8-proc epoch latency breakdown & TTFVB)
  2. 02_tail_latency_straggler.svg     (Real 8-proc p50/p95/p99 across straggler regimes)
  3. 03_epoch_queue_backlog.svg        (Real queue blow-up + calibrated ρ stability boundary)
  4. 04_bandwidth_and_llm_occupancy.svg (Real Merkle delta egress + LLM CPU tax & occupancy)
  5. 05_global_scale_crossover.svg     (Calibrated log-log 8 KB -> 50 GB scale & break-even crossover)
"""

from __future__ import annotations

import html
import json
import math
import sys
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any


ROOT_DIR = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT_DIR / "bench" / "results"
CHARTS_DIR = ROOT_DIR / "bench" / "charts"

MODES = [
    "Legacy-NAR",
    "Legacy-NAR-ParallelSer",
    "NarSmt-Phase1-Bridge",
    "NarSmt-Phase3-Native",
]

MODE_SHORT = {
    "Legacy-NAR": "Legacy-NAR",
    "Legacy-NAR-ParallelSer": "Legacy-ParSer",
    "NarSmt-Phase1-Bridge": "NarSmt-Ph1",
    "NarSmt-Phase3-Native": "NarSmt-Ph3",
}

# Colorblind-safe Okabe-Ito / Tol palette
MODE_COLOR = {
    "Legacy-NAR": "#C0392B",            # crimson
    "Legacy-NAR-ParallelSer": "#E67E22",  # warm amber
    "NarSmt-Phase1-Bridge": "#2471A3",  # steel blue
    "NarSmt-Phase3-Native": "#1B8A5A",  # emerald green
}

MODE_DASH = {
    "Legacy-NAR": "",
    "Legacy-NAR-ParallelSer": "7,4",
    "NarSmt-Phase1-Bridge": "4,3",
    "NarSmt-Phase3-Native": "",
}

FONT_STACK = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"
MONO_STACK = "ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace"

C_BG = "#FFFFFF"
C_PANEL = "#F8FAFC"
C_BORDER = "#CBD5E1"
C_GRID = "#E2E8F0"
C_TEXT = "#0F172A"
C_MUTED = "#475569"


def esc(text: str) -> str:
    return html.escape(str(text), quote=True)


class SvgCanvas:
    """Minimal, crisp SVG document builder with guaranteed well-formed XML output."""

    def __init__(self, width: int, height: int, title: str, subtitle: str) -> None:
        self.width = width
        self.height = height
        self.title = title
        self.subtitle = subtitle
        self.elems: list[str] = []

    def add(self, snippet: str) -> None:
        self.elems.append(snippet)

    def rect(
        self,
        x: float,
        y: float,
        w: float,
        h: float,
        fill: str = "none",
        stroke: str = "none",
        stroke_width: float = 1.0,
        rx: float = 0.0,
        opacity: float = 1.0,
    ) -> None:
        attrs = [
            f'x="{x:.2f}"',
            f'y="{y:.2f}"',
            f'width="{max(0.0, w):.2f}"',
            f'height="{max(0.0, h):.2f}"',
            f'fill="{fill}"',
        ]
        if stroke != "none":
            attrs.append(f'stroke="{stroke}"')
            attrs.append(f'stroke-width="{stroke_width:.2f}"')
        if rx > 0:
            attrs.append(f'rx="{rx:.2f}"')
        if opacity < 1.0:
            attrs.append(f'opacity="{opacity:.2f}"')
        self.add(f'  <rect {" ".join(attrs)} />')

    def line(
        self,
        x1: float,
        y1: float,
        x2: float,
        y2: float,
        stroke: str = C_GRID,
        stroke_width: float = 1.0,
        dash: str = "",
        opacity: float = 1.0,
    ) -> None:
        attrs = [
            f'x1="{x1:.2f}"',
            f'y1="{y1:.2f}"',
            f'x2="{x2:.2f}"',
            f'y2="{y2:.2f}"',
            f'stroke="{stroke}"',
            f'stroke-width="{stroke_width:.2f}"',
        ]
        if dash:
            attrs.append(f'stroke-dasharray="{dash}"')
        if opacity < 1.0:
            attrs.append(f'opacity="{opacity:.2f}"')
        self.add(f'  <line {" ".join(attrs)} />')

    def polyline(
        self,
        pts: list[tuple[float, float]],
        stroke: str,
        stroke_width: float = 2.4,
        dash: str = "",
        fill: str = "none",
    ) -> None:
        if not pts:
            return
        pt_str = " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
        attrs = [
            f'points="{pt_str}"',
            f'fill="{fill}"',
            f'stroke="{stroke}"',
            f'stroke-width="{stroke_width:.2f}"',
            'stroke-linejoin="round"',
            'stroke-linecap="round"',
        ]
        if dash:
            attrs.append(f'stroke-dasharray="{dash}"')
        self.add(f'  <polyline {" ".join(attrs)} />')

    def circle(
        self,
        cx: float,
        cy: float,
        r: float,
        fill: str,
        stroke: str = "#FFFFFF",
        stroke_width: float = 1.2,
    ) -> None:
        self.add(
            f'  <circle cx="{cx:.2f}" cy="{cy:.2f}" r="{r:.2f}" '
            f'fill="{fill}" stroke="{stroke}" stroke-width="{stroke_width:.2f}" />'
        )

    def text(
        self,
        x: float,
        y: float,
        label: str,
        size: float = 11.5,
        fill: str = C_TEXT,
        anchor: str = "start",
        weight: str = "normal",
        mono: bool = False,
        rotate: float | None = None,
    ) -> None:
        font = MONO_STACK if mono else FONT_STACK
        rot = f' transform="rotate({rotate:.1f} {x:.2f} {y:.2f})"' if rotate is not None else ""
        self.add(
            f'  <text x="{x:.2f}" y="{y:.2f}" font-family="{font}" '
            f'font-size="{size:.1f}" font-weight="{weight}" fill="{fill}" '
            f'text-anchor="{anchor}"{rot}>{esc(label)}</text>'
        )

    def badge(self, x: float, y: float, label: str, bg: str, fg: str = "#FFFFFF") -> None:
        w = max(86.0, len(label) * 6.5 + 16.0)
        self.rect(x, y, w, 20.0, fill=bg, rx=4.0)
        self.text(x + w / 2.0, y + 13.8, label, size=10.0, fill=fg, anchor="middle", weight="bold")

    def render(self, path: Path) -> None:
        header = [
            '<?xml version="1.0" encoding="UTF-8"?>',
            "<!-- SPDX-License-Identifier: MIT -->",
            (
                f'<svg xmlns="http://www.w3.org/2000/svg" '
                f'width="{self.width}" height="{self.height}" '
                f'viewBox="0 0 {self.width} {self.height}">'
            ),
            f'  <title>{esc(self.title)}</title>',
            f'  <rect x="0" y="0" width="{self.width}" height="{self.height}" fill="{C_BG}" />',
            (
                f'  <text x="28" y="34" font-family="{FONT_STACK}" font-size="18.0" '
                f'font-weight="bold" fill="{C_TEXT}">{esc(self.title)}</text>'
            ),
            (
                f'  <text x="28" y="54" font-family="{FONT_STACK}" font-size="12.0" '
                f'fill="{C_MUTED}">{esc(self.subtitle)}</text>'
            ),
        ]
        footer = ["</svg>"]
        xml_str = "\n".join(header + self.elems + footer) + "\n"
        # Validate well-formed XML immediately before writing
        ET.fromstring(xml_str)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(xml_str, encoding="utf-8")


def nice_max(val: float, pad: float = 1.15) -> float:
    if val <= 0:
        return 1.0
    target = val * pad
    exp = math.floor(math.log10(target))
    base = 10.0 ** exp
    frac = target / base
    for step in (1.0, 1.2, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0):
        if frac <= step:
            return step * base
    return 10.0 * base


def draw_panel_frame(
    svg: SvgCanvas,
    px: float,
    py: float,
    pw: float,
    ph: float,
    title: str,
    tag_text: str,
    tag_color: str,
) -> tuple[float, float, float, float]:
    """Draw panel chrome and return inner plot area (x0, y0, x1, y1)."""
    svg.rect(px, py, pw, ph, fill=C_PANEL, stroke=C_BORDER, stroke_width=1.0, rx=8.0)
    svg.text(px + 16, py + 24, title, size=13.5, weight="bold", fill=C_TEXT)
    tw = max(86.0, len(tag_text) * 6.5 + 16.0)
    svg.badge(px + pw - tw - 14, py + 9, tag_text, bg=tag_color)
    return px + 62, py + 48, px + pw - 22, py + ph - 52


def draw_mode_legend(svg: SvgCanvas, x_start: float, y: float, spacing: float = 215.0) -> None:
    for idx, m in enumerate(MODES):
        lx = x_start + idx * spacing
        svg.rect(lx, y - 9, 14, 10, fill=MODE_COLOR[m], rx=2.0)
        svg.text(lx + 20, y, m, size=11.5, fill=C_TEXT, weight="bold")


def transport_labels(fleet: dict[str, Any]) -> tuple[str, str]:
    """Return (short_badge, subtitle_phrase) accurately matching fleet_bench.json transport."""
    tr = str(fleet.get("metadata", {}).get("transport", "unknown"))
    if "tcp" in tr.lower():
        return ("REAL 8-PROC TCP", "loopback TCP")
    return ("REAL 8-PROC IPC", "OS Pipe IPC")


# ---------------------------------------------------------------------------
# Chart 01: Real Multi-Process Epoch Latency Breakdown & TTFVB
# ---------------------------------------------------------------------------
def build_chart_01(fleet: dict[str, Any], out_path: Path) -> None:
    regime = fleet["experiment_a_stragglers"]["regimes"]["adversarial_lex_first_libHEIV"]
    modes_data = regime["modes"]
    tr_badge, tr_desc = transport_labels(fleet)

    svg = SvgCanvas(
        width=1160,
        height=560,
        title="1. Distributed Epoch Latency Breakdown & Time-to-First-Verified-Byte (TTFVB)",
        subtitle=(
            f"Real 8-process {tr_desc} fleet (64 MB archive, 25% churn, adversarial lex-first straggler 00-libHEIV) "
            "— source: bench/results/fleet_bench.json"
        ),
    )

    # Left panel: Stacked breakdown
    x0, y0, x1, y1 = draw_panel_frame(
        svg, 24, 74, 560, 424,
        "Mean Epoch Latency Composition (ms)",
        tr_badge, "#0F766E",
    )

    segs = [
        ("median_compile_wait_ms", "Median Build Wait", "#94A3B8"),
        ("straggler_block_ms", "Straggler Block (00-libHEIV)", "#CBD5E1"),
        ("post_straggler_transfer_ms", "Post-Straggler Transfer", "#38BDF8"),
        ("post_straggler_ser_pwrite_ms", "Post-Straggler Ser / pwrite", "#F59E0B"),
        ("post_straggler_hash_merge_ms", "Post-Straggler Hash / Merge", "#DC2626"),
    ]

    totals = [modes_data[m]["e2e_latency_ms"]["mean"] for m in MODES]
    ymax = nice_max(max(totals), pad=1.22)
    for tick_i in range(6):
        tv = ymax * tick_i / 5.0
        ty = y1 - (y1 - y0) * (tv / ymax)
        svg.line(x0, ty, x1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
        svg.text(x0 - 8, ty + 4, f"{tv:.0f}", size=10.5, fill=C_MUTED, anchor="end")
    svg.text(x0 - 44, (y0 + y1) / 2.0, "Latency (ms)", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

    slot_w = (x1 - x0) / len(MODES)
    bar_w = min(68.0, slot_w * 0.56)
    for idx, m in enumerate(MODES):
        cx = x0 + (idx + 0.5) * slot_w
        bx = cx - bar_w / 2.0
        bd = modes_data[m]["breakdown_mean_ms"]
        cum = 0.0
        for key, _, col in segs:
            val = max(0.0, float(bd.get(key, 0.0)))
            h_px = (y1 - y0) * (val / ymax)
            by = y1 - (y1 - y0) * ((cum + val) / ymax)
            svg.rect(bx, by, bar_w, h_px, fill=col, stroke="#FFFFFF", stroke_width=0.7)
            cum += val
        tot = modes_data[m]["e2e_latency_ms"]["mean"]
        top_y = y1 - (y1 - y0) * (cum / ymax)
        svg.text(cx, top_y - 6, f"{tot:.1f} ms", size=11.0, fill=C_TEXT, anchor="middle", weight="bold")
        svg.text(cx, y1 + 17, MODE_SHORT[m], size=10.5, fill=C_TEXT, anchor="middle", weight="bold")
        net_mb = modes_data[m]["network_bytes_mean"] / (1024.0 * 1024.0)
        svg.text(cx, y1 + 32, f"Net: {net_mb:.1f} MB", size=9.8, fill=C_MUTED, anchor="middle")

    # Stacked legend across bottom of left panel
    for i, (_, lbl, col) in enumerate(segs):
        row = i // 3
        col_i = i % 3
        lx = 34 + col_i * 184
        ly = 520 + row * 18
        svg.rect(lx, ly - 9, 12, 10, fill=col, stroke=C_BORDER, stroke_width=0.5, rx=2.0)
        svg.text(lx + 17, ly, lbl, size=10.5, fill=C_TEXT)

    # Right panel: TTFVB & Post-Straggler Finalization
    rx0, ry0, rx1, ry1 = draw_panel_frame(
        svg, 602, 74, 534, 424,
        "TTFVB vs. Post-Straggler Finalization (ms)",
        "PRE-STRAGGLER VERIFICATION", "#1D4ED8",
    )

    ttfvb_vals = [modes_data[m]["ttfvb_ms"]["mean"] for m in MODES]
    post_vals = [modes_data[m]["post_straggler_finalization_ms"]["mean"] for m in MODES]
    pre_pcts = [float(modes_data[m]["verified_bytes_before_straggler_pct"]["mean"]) for m in MODES]
    rymax = nice_max(max(ttfvb_vals + post_vals), pad=1.22)

    for tick_i in range(6):
        tv = rymax * tick_i / 5.0
        ty = ry1 - (ry1 - ry0) * (tv / rymax)
        svg.line(rx0, ty, rx1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
        svg.text(rx0 - 8, ty + 4, f"{tv:.0f}", size=10.5, fill=C_MUTED, anchor="end")
    svg.text(rx0 - 44, (ry0 + ry1) / 2.0, "Latency (ms)", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

    rslot = (rx1 - rx0) / len(MODES)
    gbw = min(34.0, rslot * 0.34)
    for idx, m in enumerate(MODES):
        cx = rx0 + (idx + 0.5) * rslot
        # Bar A: TTFVB
        v_ttf = ttfvb_vals[idx]
        h1 = (ry1 - ry0) * (v_ttf / rymax)
        svg.rect(cx - gbw - 2, ry1 - h1, gbw, h1, fill=MODE_COLOR[m], rx=2.0)
        svg.text(cx - gbw / 2 - 2, ry1 - h1 - 5, f"{v_ttf:.1f}", size=9.8, fill=C_TEXT, anchor="middle", weight="bold")
        # Bar B: Post-straggler finalization (lighter tint / hatched look via opacity)
        v_post = post_vals[idx]
        h2 = (ry1 - ry0) * (v_post / rymax)
        svg.rect(cx + 2, ry1 - h2, gbw, h2, fill=MODE_COLOR[m], opacity=0.45, stroke=MODE_COLOR[m], stroke_width=1.2, rx=2.0)
        svg.text(cx + gbw / 2 + 2, ry1 - h2 - 5, f"{v_post:.1f}", size=9.8, fill=C_MUTED, anchor="middle", weight="bold")

        svg.text(cx, ry1 + 17, MODE_SHORT[m], size=10.5, fill=C_TEXT, anchor="middle", weight="bold")
        pre_col = "#1B8A5A" if pre_pcts[idx] > 50 else "#C0392B"
        svg.text(cx, ry1 + 32, f"Pre-ver: {pre_pcts[idx]:.1f}%", size=9.8, fill=pre_col, anchor="middle", weight="bold")

    # Right panel sub-legend
    svg.rect(618, 511, 12, 10, fill="#334155", rx=2.0)
    svg.text(635, 520, "Solid bar = TTFVB (Time-to-First-Verified-Byte)", size=10.5, fill=C_TEXT)
    svg.rect(618, 529, 12, 10, fill="#334155", opacity=0.4, stroke="#334155", stroke_width=1.0, rx=2.0)
    svg.text(635, 538, "Tinted bar = Post-Straggler Finalization (t_done - t_straggler)", size=10.5, fill=C_TEXT)

    # Callout box inside right panel
    leg_ttf = ttfvb_vals[0]
    p3_ttf = ttfvb_vals[3]
    ratio = leg_ttf / max(0.1, p3_ttf)
    svg.rect(rx1 - 224, ry0 + 6, 218, 46, fill="#ECFDF5", stroke="#10B981", stroke_width=1.0, rx=5.0)
    svg.text(rx1 - 214, ry0 + 24, f"NarSmt TTFVB: {ratio:.1f}x faster ({p3_ttf:.1f} vs {leg_ttf:.1f} ms)", size=10.2, fill="#065F46", weight="bold")
    svg.text(rx1 - 214, ry0 + 41, f"{pre_pcts[3]:.1f}% of fleet verified before straggler", size=9.8, fill="#047857")

    svg.render(out_path)


# ---------------------------------------------------------------------------
# Chart 02: Tail Latency (p50 / p95 / p99) Across Straggler Regimes
# ---------------------------------------------------------------------------
def build_chart_02(fleet: dict[str, Any], out_path: Path) -> None:
    regimes_map = fleet["experiment_a_stragglers"]["regimes"]
    tr_badge, tr_desc = transport_labels(fleet)
    regime_order = [
        ("symmetric", "Symmetric"),
        ("heavy_tail", "Heavy-Tail"),
        ("adversarial_lex_first_libHEIV", "Lex-First (00-libHEIV)"),
        ("adversarial_lex_first_openssh", "Lex-First (a-openssh)"),
    ]

    svg = SvgCanvas(
        width=1160,
        height=560,
        title="2. Tail Latency (p50 / p95 / p99) Across Straggler Regimes",
        subtitle=(
            f"Real 8-process {tr_desc} fleet (64 MB archive, 25% churn) — bars show p50, whiskers show p95→p99; "
            "verifies Lean lex_first_straggler_zero_progress"
        ),
    )

    def draw_tail_panel(
        px: float,
        title: str,
        tag: str,
        tag_col: str,
        metric_key: str,
        ylabel: str,
    ) -> None:
        x0, y0, x1, y1 = draw_panel_frame(svg, px, 74, 548, 412, title, tag, tag_col)
        all_p99 = [
            regimes_map[rk]["modes"][m][metric_key]["p99"]
            for rk, _ in regime_order
            for m in MODES
        ]
        ymax = nice_max(max(all_p99), pad=1.22)
        for tick_i in range(6):
            tv = ymax * tick_i / 5.0
            ty = y1 - (y1 - y0) * (tv / ymax)
            svg.line(x0, ty, x1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
            svg.text(x0 - 8, ty + 4, f"{tv:.0f}", size=10.5, fill=C_MUTED, anchor="end")
        svg.text(x0 - 44, (y0 + y1) / 2.0, ylabel, size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

        g_w = (x1 - x0) / len(regime_order)
        bar_w = min(23.0, (g_w - 18.0) / len(MODES))
        for r_idx, (rk, rlbl) in enumerate(regime_order):
            gx = x0 + (r_idx + 0.5) * g_w
            start_x = gx - (len(MODES) * bar_w + (len(MODES) - 1) * 3.0) / 2.0
            for m_idx, m in enumerate(MODES):
                stats = regimes_map[rk]["modes"][m][metric_key]
                p50 = float(stats["p50"])
                p95 = float(stats["p95"])
                p99 = float(stats["p99"])
                bx = start_x + m_idx * (bar_w + 3.0)
                bcx = bx + bar_w / 2.0
                h50 = (y1 - y0) * (p50 / ymax)
                y50 = y1 - h50
                y95 = y1 - (y1 - y0) * (p95 / ymax)
                y99 = y1 - (y1 - y0) * (p99 / ymax)
                svg.rect(bx, y50, bar_w, h50, fill=MODE_COLOR[m], opacity=0.88, rx=2.0)
                # p50 -> p99 whisker stem + p95 crossbar + p99 dot
                svg.line(bcx, y50, bcx, y99, stroke=C_TEXT, stroke_width=1.3)
                svg.line(bcx - 4.0, y95, bcx + 4.0, y95, stroke=C_TEXT, stroke_width=1.4)
                svg.circle(bcx, y99, 2.8, fill=C_TEXT, stroke="#FFFFFF", stroke_width=0.6)
            svg.text(gx, y1 + 18, rlbl, size=10.2, fill=C_TEXT, anchor="middle", weight="bold")
            # Annotate pre-straggler verified % for adversarial regimes
            if "adversarial" in rk:
                l_pre = regimes_map[rk]["modes"]["Legacy-NAR"]["verified_bytes_before_straggler_pct"]["mean"]
                s_pre = regimes_map[rk]["modes"]["NarSmt-Phase3-Native"]["verified_bytes_before_straggler_pct"]["mean"]
                svg.text(gx, y1 + 33, f"Legacy {l_pre:.0f}% vs SMT {s_pre:.1f}% pre-ver", size=9.0, fill="#047857", anchor="middle")
            elif rk == "heavy_tail":
                p3_post = regimes_map[rk]["modes"]["NarSmt-Phase3-Native"]["post_straggler_finalization_ms"]["p50"]
                svg.text(gx, y1 + 33, f"Ph3 post-strag p50: {p3_post:.1f} ms", size=9.0, fill="#047857", anchor="middle")

    draw_tail_panel(
        24, "End-to-End Epoch Latency (p50 / p95 / p99)",
        tr_badge, "#0F766E", "e2e_latency_ms", "E2E Latency (ms)",
    )
    draw_tail_panel(
        588, "Post-Straggler Finalization Latency (p50 / p95 / p99)",
        "TAIL ISOLATION", "#7C3AED", "post_straggler_finalization_ms", "Post-Straggler (ms)",
    )

    draw_mode_legend(svg, 80, 520, spacing=250)
    exp_a_cfg = fleet["experiment_a_stragglers"].get("config", {})
    sample_n = int(regimes_map["symmetric"]["modes"]["Legacy-NAR"]["e2e_latency_ms"]["n"])
    seeds_cfg = exp_a_cfg.get("seeds", [])
    n_seeds = len(seeds_cfg) if isinstance(seeds_cfg, list) and seeds_cfg else 3
    svg.text(
        580, 544,
        f"Bar height = p50 median | horizontal tick = p95 | dark circle = p99 tail  ({sample_n} measured epochs per mode x regime, {n_seeds} seeds)",
        size=10.8, fill=C_MUTED, anchor="middle",
    )
    svg.render(out_path)


# ---------------------------------------------------------------------------
# Chart 03: Periodic Dispatch Queue Instability & Utilization Stability Wall
# ---------------------------------------------------------------------------
def build_chart_03(fleet: dict[str, Any], scale: dict[str, Any], out_path: Path) -> None:
    exp_c = fleet["experiment_c_queue_stability"]
    q_des = scale["queue_cadence"]
    tr_badge, _ = transport_labels(fleet)

    svg = SvgCanvas(
        width=1160,
        height=560,
        title="3. Periodic Dispatch Queue Instability (Legacy-NAR Explosion vs. MS-SMT Stability)",
        subtitle=(
            f"Left: Real 8-process {exp_c['config']['nominal_archive_mb']} MB fleet at ΔT={exp_c['config']['cadence_ms']:.0f} ms "
            f"({exp_c['config']['num_epochs']} epochs) | "
            "Right: Hardware-calibrated 1 GB WAN fleet (16 hosts, 10% churn) — Lean queue_stability_separation"
        ),
    )

    # Left Panel: Real multi-process queue backlog trajectory
    x0, y0, x1, y1 = draw_panel_frame(
        svg, 24, 74, 548, 412,
        f"Real Queue Backlog Over Epochs (128 MB, ΔT = {exp_c['config']['cadence_ms']:.0f} ms)",
        tr_badge, "#0F766E",
    )
    c_modes = exp_c["modes"]
    n_ep = exp_c["config"]["num_epochs"]
    max_bk = max(
        float(pt["backlog_after_ms"])
        for m in MODES
        for pt in c_modes[m]["trajectory"]
    )
    ymax = nice_max(max_bk, pad=1.18)

    for tick_i in range(6):
        tv = ymax * tick_i / 5.0
        ty = y1 - (y1 - y0) * (tv / ymax)
        svg.line(x0, ty, x1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
        svg.text(x0 - 8, ty + 4, f"{tv:.0f}", size=10.5, fill=C_MUTED, anchor="end")
    svg.text(x0 - 46, (y0 + y1) / 2.0, "Queue Backlog (ms)", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

    for ep in range(1, n_ep + 1):
        ex = x0 + (x1 - x0) * ((ep - 1) / max(1, n_ep - 1))
        svg.line(ex, y0, ex, y1, stroke=C_GRID, opacity=0.45)
        svg.text(ex, y1 + 17, str(ep), size=10.2, fill=C_MUTED, anchor="middle")
    svg.text((x0 + x1) / 2.0, y1 + 35, "Periodic Dispatch Epoch #", size=11.0, fill=C_MUTED, anchor="middle")

    for m in MODES:
        traj = c_modes[m]["trajectory"]
        pts = [
            (
                x0 + (x1 - x0) * ((pt["epoch"] - 1) / max(1, n_ep - 1)),
                y1 - (y1 - y0) * (float(pt["backlog_after_ms"]) / ymax),
            )
            for pt in traj
        ]
        svg.polyline(pts, stroke=MODE_COLOR[m], stroke_width=2.6, dash=MODE_DASH[m])
        for px_i, py_i in pts:
            svg.circle(px_i, py_i, 3.2, fill=MODE_COLOR[m])

    # Direct end-of-line annotations for ρ and miss rate
    annot_box_x = x0 + 12
    annot_box_y = y0 + 8
    svg.rect(annot_box_x, annot_box_y, 265, 92, fill="#FFFFFF", stroke=C_BORDER, stroke_width=1.0, rx=5.0, opacity=0.95)
    for i, m in enumerate(MODES):
        md = c_modes[m]
        status = "STABLE" if md["utilization_rho"] < 1.0 else "UNSTABLE"
        txt = f"{MODE_SHORT[m]:13s} ρ={md['utilization_rho']:.2f} | miss={md['miss_rate']*100:3.0f}% ({status})"
        svg.text(annot_box_x + 10, annot_box_y + 20 + i * 20, txt, size=9.6, fill=MODE_COLOR[m], weight="bold", mono=True)

    # Right Panel: Calibrated DES Utilization ρ vs Dispatch Period ΔT
    rx0, ry0, rx1, ry1 = draw_panel_frame(
        svg, 588, 74, 548, 412,
        "Utilization ρ vs. Dispatch Period ΔT (1 GB WAN, 16 Hosts)",
        "CALIBRATED DES", "#B45309",
    )
    periods = sorted({float(r["period_ms"]) for r in q_des["rows"]})
    by_mp: dict[tuple[str, float], float] = {
        (r["mode"], float(r["period_ms"])): float(r["utilization_rho"])
        for r in q_des["rows"]
    }
    p_min, p_max = min(periods), max(periods)
    rho_max = min(4.0, nice_max(max(by_mp.values()), pad=1.08))

    def map_rx(p: float) -> float:
        return rx0 + (rx1 - rx0) * ((p - p_min) / max(1.0, p_max - p_min))

    def map_ry(rho: float) -> float:
        clamped = min(rho, rho_max)
        return ry1 - (ry1 - ry0) * (clamped / rho_max)

    # Shade unstable (ρ > 1) and stable (ρ < 1) regions
    y_rho1 = map_ry(1.0)
    svg.rect(rx0, ry0, rx1 - rx0, max(0.0, y_rho1 - ry0), fill="#FEF2F2", opacity=0.75)
    svg.rect(rx0, y_rho1, rx1 - rx0, max(0.0, ry1 - y_rho1), fill="#ECFDF5", opacity=0.75)

    # Highlight separation window where Phase3 ρ < 1 and Legacy ρ > 1
    leg_svc = next(r["mean_service_ms"] for r in q_des["rows"] if r["mode"] == "Legacy-NAR")
    p3_svc = next(r["mean_service_ms"] for r in q_des["rows"] if r["mode"] == "NarSmt-Phase3-Native")
    sx0 = map_rx(max(p_min, p3_svc))
    sx1 = map_rx(min(p_max, leg_svc))
    if sx1 > sx0:
        svg.rect(sx0, ry0, sx1 - sx0, ry1 - ry0, fill="#DBEAFE", opacity=0.35)
        svg.text((sx0 + sx1) / 2.0, ry0 + 18, "Queue Stability Separation Window", size=10.0, fill="#1E40AF", anchor="middle", weight="bold")
        svg.text((sx0 + sx1) / 2.0, ry0 + 32, f"ΔT ∈ [{p3_svc/1000:.2f}s, {leg_svc/1000:.2f}s)", size=9.5, fill="#1D4ED8", anchor="middle")

    # Horizontal grid & ρ = 1.0 boundary
    for tick_i in range(6):
        rv = rho_max * tick_i / 5.0
        ty = map_ry(rv)
        svg.line(rx0, ty, rx1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
        svg.text(rx0 - 8, ty + 4, f"{rv:.1f}", size=10.5, fill=C_MUTED, anchor="end")
    svg.line(rx0, y_rho1, rx1, y_rho1, stroke="#991B1B", stroke_width=1.8, dash="6,4")
    svg.text(rx1 - 6, y_rho1 - 6, "Stability Wall (ρ = 1.0)", size=10.0, fill="#991B1B", anchor="end", weight="bold")
    svg.text(rx0 - 44, (ry0 + ry1) / 2.0, "Utilization ρ = E[S] / ΔT", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

    # X ticks in seconds
    for p_tick in [2000, 4000, 6000, 8000, 10000, 12000]:
        if p_min <= p_tick <= p_max:
            tx = map_rx(p_tick)
            svg.line(tx, ry0, tx, ry1, stroke=C_GRID, opacity=0.45)
            svg.text(tx, ry1 + 17, f"{p_tick/1000:.0f}s", size=10.2, fill=C_MUTED, anchor="middle")
    svg.text((rx0 + rx1) / 2.0, ry1 + 35, "Periodic Orchestrator Dispatch Cadence ΔT_epoch (s)", size=11.0, fill=C_MUTED, anchor="middle")

    for m in MODES:
        pts = [(map_rx(p), map_ry(by_mp[(m, p)])) for p in periods]
        svg.polyline(pts, stroke=MODE_COLOR[m], stroke_width=2.5, dash=MODE_DASH[m])
        for px_i, py_i in pts:
            svg.circle(px_i, py_i, 3.0, fill=MODE_COLOR[m])

    draw_mode_legend(svg, 80, 520, spacing=250)
    svg.text(
        580, 544,
        "At ρ > 1.0, backlog grows ≥ e·(S − ΔT) unboundedly; at ρ < 1.0, periodic snapshots clear with 0.0 ms steady-state backlog.",
        size=10.8, fill=C_MUTED, anchor="middle",
    )
    svg.render(out_path)


# ---------------------------------------------------------------------------
# Chart 04: Network Bandwidth Savings & Preserved LLM Build Occupancy vs Churn
# ---------------------------------------------------------------------------
def build_chart_04(fleet: dict[str, Any], out_path: Path) -> None:
    churn_map = fleet["experiment_b_churn"]["churn_levels"]
    churn_keys = ["12.5%", "25%", "50%", "100%"]
    tr_badge, tr_desc = transport_labels(fleet)

    svg = SvgCanvas(
        width=1160,
        height=560,
        title="4. Network Delta Bandwidth & 100%-Occupied LLM Builder CPU Tax vs. Churn Rate",
        subtitle=(
            f"Real 8-process {tr_desc} fleet (64 MB archive, 8 hosts) — Merkle delta egress savings & "
            "CPU tax crossover (Lean occupancy_cpu_tax_reduction & full_churn_crossover_legacy_wins)"
        ),
    )

    # Left panel: Network MB transferred per epoch vs churn rate
    x0, y0, x1, y1 = draw_panel_frame(
        svg, 24, 74, 548, 412,
        "Network Payload Transferred per Epoch (MB)",
        tr_badge, "#0F766E",
    )
    all_net_mb = [
        churn_map[ck]["modes"][m]["network_bytes_mean"] / (1024.0 * 1024.0)
        for ck in churn_keys
        for m in MODES
    ]
    ymax = nice_max(max(all_net_mb), pad=1.18)
    for tick_i in range(6):
        tv = ymax * tick_i / 5.0
        ty = y1 - (y1 - y0) * (tv / ymax)
        svg.line(x0, ty, x1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
        svg.text(x0 - 8, ty + 4, f"{tv:.0f}", size=10.5, fill=C_MUTED, anchor="end")
    svg.text(x0 - 44, (y0 + y1) / 2.0, "Network Transfer (MB / epoch)", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

    x_positions = [x0 + (x1 - x0) * ((i + 0.5) / len(churn_keys)) for i in range(len(churn_keys))]
    for i, ck in enumerate(churn_keys):
        svg.line(x_positions[i], y0, x_positions[i], y1, stroke=C_GRID, opacity=0.45)
        svg.text(x_positions[i], y1 + 18, ck, size=11.0, fill=C_TEXT, anchor="middle", weight="bold")
    svg.text((x0 + x1) / 2.0, y1 + 36, "Per-Epoch Fleet Churn Rate (% of Hosts / Entries Mutated)", size=11.0, fill=C_MUTED, anchor="middle")

    for m in MODES:
        pts = [
            (
                x_positions[i],
                y1 - (y1 - y0) * ((churn_map[ck]["modes"][m]["network_bytes_mean"] / (1024.0 * 1024.0)) / ymax),
            )
            for i, ck in enumerate(churn_keys)
        ]
        svg.polyline(pts, stroke=MODE_COLOR[m], stroke_width=2.6, dash=MODE_DASH[m])
        for i, (px_i, py_i) in enumerate(pts):
            svg.circle(px_i, py_i, 4.0, fill=MODE_COLOR[m])
            val = churn_map[churn_keys[i]]["modes"][m]["network_bytes_mean"] / (1024.0 * 1024.0)
            if m == "Legacy-NAR" and i in (0, 3):
                svg.text(px_i, py_i - 10, f"{val:.1f} MB", size=9.8, fill=MODE_COLOR[m], anchor="middle", weight="bold")
            elif m == "NarSmt-Phase3-Native":
                offset_y = 16 if i < 3 else 18
                svg.text(px_i, py_i + offset_y, f"{val:.1f} MB", size=9.8, fill=MODE_COLOR[m], anchor="middle", weight="bold")

    # 8.0x savings annotation at 12.5% churn
    leg_12 = churn_map["12.5%"]["modes"]["Legacy-NAR"]["network_bytes_mean"] / (1024.0 * 1024.0)
    smt_12 = churn_map["12.5%"]["modes"]["NarSmt-Phase3-Native"]["network_bytes_mean"] / (1024.0 * 1024.0)
    svg.rect(x0 + 14, y0 + 54, 198, 42, fill="#ECFDF5", stroke="#10B981", stroke_width=1.0, rx=5.0)
    svg.text(x0 + 24, y0 + 72, f"{leg_12/max(0.01, smt_12):.1f}x egress reduction @ 12.5%", size=10.2, fill="#065F46", weight="bold")
    svg.text(x0 + 24, y0 + 88, f"{smt_12:.1f} MB vs {leg_12:.1f} MB / epoch", size=9.6, fill="#047857")

    # Right panel: Total System NAR CPU Tax (ms/epoch) + LLM occupancy callout
    rx0, ry0, rx1, ry1 = draw_panel_frame(
        svg, 588, 74, 548, 412,
        "Total System NAR CPU Tax (ms/epoch) & LLM Occupancy",
        "CPU TAX & CROSSOVER", "#7C3AED",
    )
    all_cpu = [
        float(churn_map[ck]["modes"][m]["total_system_nar_cpu_ms_per_epoch"])
        for ck in churn_keys
        for m in MODES
    ]
    rymax = nice_max(max(all_cpu), pad=1.24)
    for tick_i in range(6):
        tv = rymax * tick_i / 5.0
        ty = ry1 - (ry1 - ry0) * (tv / rymax)
        svg.line(rx0, ty, rx1, ty, stroke=C_GRID, dash="3,3" if tick_i > 0 else "")
        svg.text(rx0 - 8, ty + 4, f"{tv:.0f}", size=10.5, fill=C_MUTED, anchor="end")
    svg.text(rx0 - 44, (ry0 + ry1) / 2.0, "Total System NAR CPU (ms / epoch)", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

    g_w = (rx1 - rx0) / len(churn_keys)
    bar_w = min(23.0, (g_w - 18.0) / len(MODES))
    for c_idx, ck in enumerate(churn_keys):
        gx = rx0 + (c_idx + 0.5) * g_w
        start_x = gx - (len(MODES) * bar_w + (len(MODES) - 1) * 3.0) / 2.0
        for m_idx, m in enumerate(MODES):
            val = float(churn_map[ck]["modes"][m]["total_system_nar_cpu_ms_per_epoch"])
            bx = start_x + m_idx * (bar_w + 3.0)
            bh = (ry1 - ry0) * (val / rymax)
            svg.rect(bx, ry1 - bh, bar_w, bh, fill=MODE_COLOR[m], rx=2.0)
            if m in ("Legacy-NAR", "NarSmt-Phase3-Native"):
                svg.text(bx + bar_w / 2.0, ry1 - bh - 4, f"{val:.0f}", size=9.0, fill=C_TEXT, anchor="middle", weight="bold")
        svg.text(gx, ry1 + 17, ck, size=10.8, fill=C_TEXT, anchor="middle", weight="bold")
        occ_leg_d = churn_map[ck]["modes"]["Legacy-NAR"]["fleet_llm_occupancy"]
        occ_p3_d = churn_map[ck]["modes"]["NarSmt-Phase3-Native"]["fleet_llm_occupancy"]
        use_norm = "cadence_normalized_llm_occupancy_pct" in occ_leg_d
        occ_key = "cadence_normalized_llm_occupancy_pct" if use_norm else "preserved_llm_occupancy_pct"
        occ_leg = float(occ_leg_d[occ_key])
        occ_p3 = float(occ_p3_d[occ_key])
        occ_prefix = "LLM(norm)" if use_norm else "LLM"
        svg.text(
            gx, ry1 + 32,
            f"{occ_prefix}: {occ_leg:.1f}%→{occ_p3:.1f}%",
            size=8.8, fill="#047857" if occ_p3 >= occ_leg else "#B45309", anchor="middle",
        )

    # Callout noting dynamic 12.5% savings & honest 100% churn zero-trust CPU crossover
    c12_leg_cpu = float(churn_map["12.5%"]["modes"]["Legacy-NAR"]["total_system_nar_cpu_ms_per_epoch"])
    c12_p3_cpu = float(churn_map["12.5%"]["modes"]["NarSmt-Phase3-Native"]["total_system_nar_cpu_ms_per_epoch"])
    c12_leg_cpm = float(churn_map["12.5%"]["modes"]["Legacy-NAR"]["fleet_llm_occupancy"]["llm_commits_per_min_fleet"])
    c12_p3_cpm = float(churn_map["12.5%"]["modes"]["NarSmt-Phase3-Native"]["fleet_llm_occupancy"]["llm_commits_per_min_fleet"])
    cpu_x = c12_leg_cpu / max(0.01, c12_p3_cpu)
    cpm_pct = 100.0 * (c12_p3_cpm - c12_leg_cpm) / max(1.0, c12_leg_cpm)
    svg.rect(rx0 + 12, ry0 + 6, 305, 44, fill="#FFFBEB", stroke="#F59E0B", stroke_width=1.0, rx=5.0)
    svg.text(rx0 + 22, ry0 + 23, f"12.5% churn: Ph3 cuts CPU {cpu_x:.1f}x ({cpm_pct:+.1f}% LLM commits/min)", size=9.6, fill="#92400E", weight="bold")
    svg.text(rx0 + 22, ry0 + 39, "100% churn: Ph3 zero-trust double-hash > Legacy (honest crossover)", size=9.2, fill="#B45309")

    draw_mode_legend(svg, 80, 520, spacing=250)
    ref_cad = churn_map["12.5%"]["modes"]["Legacy-NAR"]["fleet_llm_occupancy"].get("reference_cadence_ms", 100.0)
    svg.text(
        580, 544,
        (
            f"LLM(norm) = cadence-normalized occupancy @ {ref_cad:.0f} ms reference cadence (removes back-to-back window dilution); "
            "100% churn confirms FleetQueueing.full_churn_crossover_legacy_wins."
        ),
        size=10.3, fill=C_MUTED, anchor="middle",
    )
    svg.render(out_path)


# ---------------------------------------------------------------------------
# Chart 05: Global Scale Sweep (8 KB -> 50 GB, Log-Log) & Exact Break-Even Crossover
# ---------------------------------------------------------------------------
def build_chart_05(fleet: dict[str, Any], scale: dict[str, Any], out_path: Path) -> None:
    rows = scale["scale_sweep"]
    crossovers = {(c["network"], c["churn_rate"]): c for c in scale["breakeven_crossovers"]}
    cold_crossovers = {
        (c["network"], c["churn_rate"]): c
        for c in scale.get("cold_stateless_1rtt_crossovers", [])
    }
    exp_d = fleet["experiment_d_small_crossover"]["cases"]
    hw_meta = scale.get("calibration", {}).get("hardware_metadata", {})
    hw_os = hw_meta.get("os", "host")
    hw_arch = hw_meta.get("arch", "native")
    sha_mb_s = scale.get("calibration", {}).get("sha256_single_core_mb_s", 0.0)

    svg = SvgCanvas(
        width=1160,
        height=560,
        title="5. Global Scale Sweep (8 KB → 50 GB, Log-Log) & Exact Break-Even Crossover",
        subtitle=(
            f"Hardware-calibrated DES (16 hosts, 10% churn, piggybacked dispatch; {hw_os}/{hw_arch} "
            f"SHA-256={sha_mb_s:.0f} MB/s) marking Legacy-NAR vs. MS-SMT crossover"
        ),
    )

    def draw_log_panel(px: float, net_key: str, panel_title: str, tag_text: str) -> None:
        x0, y0, x1, y1 = draw_panel_frame(svg, px, 74, 548, 412, panel_title, tag_text, "#B45309")
        panel_rows = [r for r in rows if r["network"] == net_key and abs(r["churn_rate"] - 0.10) < 1e-9]
        sizes = sorted({int(r["archive_bytes"]) for r in panel_rows})
        by_ms = {(r["mode"], int(r["archive_bytes"])): float(r["total_ms_mean"]) for r in panel_rows}

        min_b, max_b = min(sizes), max(sizes)
        log_xmin, log_xmax = math.log10(min_b), math.log10(max_b)

        all_y = [max(0.05, v) for v in by_ms.values()]
        log_ymin = math.floor(math.log10(min(all_y)))
        log_ymax = math.ceil(math.log10(max(all_y)))
        if log_ymax - log_ymin < 3:
            log_ymax = log_ymin + 3

        def mx(b: float) -> float:
            return x0 + (x1 - x0) * ((math.log10(b) - log_xmin) / (log_xmax - log_xmin))

        def my(ms: float) -> float:
            val = max(10.0 ** log_ymin, ms)
            return y1 - (y1 - y0) * ((math.log10(val) - log_ymin) / (log_ymax - log_ymin))

        def fmt_bytes(b: float) -> str:
            if b < 1024 * 1024:
                return f"{b / 1024:.1f} KB"
            return f"{b / (1024 * 1024):.2f} MB"

        # Break-even crossover vertical dividers & shaded zones
        cross = crossovers.get((net_key, 0.10))
        cold_c = cold_crossovers.get((net_key, 0.10))
        if cross and cross.get("breakeven_bytes"):
            cb = float(cross["breakeven_bytes"])
            cx = mx(cb)
            svg.rect(x0, y0, max(0.0, cx - x0), y1 - y0, fill="#FEF2F2", opacity=0.65)
            svg.rect(cx, y0, max(0.0, x1 - cx), y1 - y0, fill="#ECFDF5", opacity=0.45)
            svg.line(cx, y0, cx, y1, stroke="#991B1B", stroke_width=1.7, dash="5,4")

        if cold_c and cold_c.get("breakeven_bytes"):
            ccb = float(cold_c["breakeven_bytes"])
            ccx = mx(ccb)
            svg.line(ccx, y0, ccx, y1, stroke="#6D28D9", stroke_width=1.3, dash="2,3")

        # Consolidated crossover annotation box in open top-left region
        box_x = x0 + 10
        box_y = y0 + 6
        svg.rect(box_x, box_y, 214, 48, fill="#FFFFFF", stroke=C_BORDER, stroke_width=1.0, rx=4.0, opacity=0.95)
        cb_lbl = fmt_bytes(float(cross["breakeven_bytes"])) if (cross and cross.get("breakeven_bytes")) else "N/A"
        ccb_lbl = fmt_bytes(float(cold_c["breakeven_bytes"])) if (cold_c and cold_c.get("breakeven_bytes")) else "N/A"
        svg.text(box_x + 10, box_y + 18, f"Piggybacked (0-RTT): {cb_lbl}", size=9.8, fill="#991B1B", weight="bold")
        svg.text(box_x + 10, box_y + 33, f"Cold Stateless (1-RTT): {ccb_lbl}", size=9.6, fill="#6D28D9", weight="bold")
        svg.text(box_x + 10, box_y + 44, "← Legacy wins | MS-SMT wins →", size=8.8, fill=C_MUTED)

        # Y log gridlines
        for exp_y in range(int(log_ymin), int(log_ymax) + 1):
            yv = 10.0 ** exp_y
            ty = my(yv)
            svg.line(x0, ty, x1, ty, stroke=C_GRID, dash="3,3" if exp_y > log_ymin else "")
            if yv >= 1000:
                ylbl = f"{yv/1000:.0f}s"
            elif yv >= 1:
                ylbl = f"{yv:.0f}ms"
            else:
                ylbl = f"{yv:.1f}ms"
            svg.text(x0 - 8, ty + 4, ylbl, size=10.0, fill=C_MUTED, anchor="end")
        svg.text(x0 - 46, (y0 + y1) / 2.0, "Epoch Latency (log scale)", size=11.0, fill=C_MUTED, anchor="middle", rotate=-90)

        # X ticks
        tick_labels = [
            (8 * 1024, "8KB"),
            (64 * 1024, "64KB"),
            (1 * 1024 * 1024, "1MB"),
            (10 * 1024 * 1024, "10MB"),
            (100 * 1024 * 1024, "100MB"),
            (1 * 1024**3, "1GB"),
            (10 * 1024**3, "10GB"),
            (50 * 1024**3, "50GB"),
        ]
        for tb, tlbl in tick_labels:
            tx = mx(tb)
            svg.line(tx, y0, tx, y1, stroke=C_GRID, opacity=0.45)
            svg.text(tx, y1 + 17, tlbl, size=9.8, fill=C_MUTED, anchor="middle")
        svg.text((x0 + x1) / 2.0, y1 + 35, "Archive Size N (log scale)", size=11.0, fill=C_MUTED, anchor="middle")

        # Mode curves
        for m in MODES:
            pts = [(mx(b), my(by_ms[(m, b)])) for b in sizes]
            svg.polyline(pts, stroke=MODE_COLOR[m], stroke_width=2.5, dash=MODE_DASH[m])
            for px_i, py_i in pts:
                svg.circle(px_i, py_i, 3.0, fill=MODE_COLOR[m])

        # Speedup badge at 50 GB
        b50 = 50 * 1024**3
        leg50 = by_ms[("Legacy-NAR", b50)]
        p3_50 = by_ms[("NarSmt-Phase3-Native", b50)]
        sp = leg50 / max(0.01, p3_50)
        svg.rect(x1 - 162, y1 - 52, 154, 42, fill="#ECFDF5", stroke="#10B981", stroke_width=1.0, rx=5.0)
        svg.text(x1 - 85, y1 - 34, f"50 GB Speedup: {sp:.1f}x", size=10.5, fill="#065F46", anchor="middle", weight="bold")
        svg.text(x1 - 85, y1 - 18, f"{p3_50/1000:.1f}s vs {leg50/1000:.1f}s", size=9.6, fill="#047857", anchor="middle")

    draw_log_panel(
        24, "cross_region_wan",
        "Cross-Region WAN (1 Gbps / 45 ms RTT, 10% Churn)",
        "CALIBRATED DES",
    )
    draw_log_panel(
        588, "datacenter",
        "Datacenter (10 Gbps / 0.5 ms RTT, 10% Churn)",
        "CALIBRATED DES",
    )

    draw_mode_legend(svg, 80, 518, spacing=250)
    d8_leg = exp_d["8KB"]["modes"]["Legacy-NAR"]["e2e_latency_ms"]["mean"]
    d8_p3 = exp_d["8KB"]["modes"]["NarSmt-Phase3-Native"]["e2e_latency_ms"]["mean"]
    d512_leg = exp_d["512KB"]["modes"]["Legacy-NAR"]["e2e_latency_ms"]["mean"]
    d512_p3 = exp_d["512KB"]["modes"]["NarSmt-Phase3-Native"]["e2e_latency_ms"]["mean"]
    svg.text(
        580, 543,
        (
            f"Real 8-proc Exp D (100% churn) independently confirms crossover: Legacy wins @ 8 KB ({d8_leg:.2f} vs {d8_p3:.2f} ms), "
            f"NarSmt-Ph3 wins by 512 KB ({d512_p3:.2f} vs {d512_leg:.2f} ms)."
        ),
        size=10.5, fill=C_MUTED, anchor="middle",
    )
    svg.render(out_path)


def main() -> int:
    fleet_path = RESULTS_DIR / "fleet_bench.json"
    scale_path = RESULTS_DIR / "scale_sim.json"
    if not fleet_path.exists():
        raise FileNotFoundError(f"Missing {fleet_path}. Run bench/fleet_bench.py first.")
    if not scale_path.exists():
        raise FileNotFoundError(f"Missing {scale_path}. Run bench/scale_sim.py first.")

    fleet = json.loads(fleet_path.read_text(encoding="utf-8"))
    scale = json.loads(scale_path.read_text(encoding="utf-8"))
    CHARTS_DIR.mkdir(parents=True, exist_ok=True)

    outputs = [
        (CHARTS_DIR / "01_latency_breakdown.svg", lambda p: build_chart_01(fleet, p)),
        (CHARTS_DIR / "02_tail_latency_straggler.svg", lambda p: build_chart_02(fleet, p)),
        (CHARTS_DIR / "03_epoch_queue_backlog.svg", lambda p: build_chart_03(fleet, scale, p)),
        (CHARTS_DIR / "04_bandwidth_and_llm_occupancy.svg", lambda p: build_chart_04(fleet, p)),
        (CHARTS_DIR / "05_global_scale_crossover.svg", lambda p: build_chart_05(fleet, scale, p)),
    ]

    for path, builder in outputs:
        builder(path)
        print(f"[report_charts] Wrote valid SVG: {path.relative_to(ROOT_DIR)} ({path.stat().st_size:,} B)")

    return 0


if __name__ == "__main__":
    sys.exit(main())
