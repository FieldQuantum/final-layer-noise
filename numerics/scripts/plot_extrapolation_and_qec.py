"""Generate the two supplementary scaling & QEC figures from full V100/Xeon datasets:

1. `fig_runtime_extrapolation.{pdf,png}` (1x2, linear axes):
   Classical sliding-window sampling runtime vs. qubit count n = L^2 measured on
   1 x NVIDIA Tesla V100-SXM2-32GB (FP64, complex128) up to n = 2,304 qubits
   (`exp8a_runtime_v100.json`) and extrapolated on linear axes to n = 5,000 qubits,
   showing both direct uncached per-site strip contractions and row-cached linear sweeps.

2. `fig_cost_vs_error_qec.{pdf,png}` (1x3):
   (a) Classical contraction cost vs. readout/logical error rate gamma on connected
       192-qubit (24x8, d=6) and 96-qubit (16x6, d=4) Haar circuits, combining
       `exp6_haar_192_200q.json` (w=1..12) with `exp8b_haar192_wide_windows.json`
       (w=12..22, 100% interpolated with zero window extrapolation).
   (b) Global TV upper bound vs. per-2Q-gate logical error rate p_L across
       n_L = 256 .. 4,096 logical qubits (`exp8c_qec_midcircuit_clifford.json`,
       full mid-circuit 2Q depolarizing + readout faults at d=10, w=8).
   (c) Implied rotated-surface-code physical qubit count N_phys = 2 * d_code^2 * n_L
       directly from the 8 empirical full-circuit threshold points p_L*(n_L) across
       L = 16..64 (plus the readout-only necessary lower bound from `exp5a`).
"""
from __future__ import annotations

import json
import math
import os
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exp3b_col_sweep_cuts import compute_column_sweep_cut

BLUE   = "#086CC8"
ORANGE = "#E87010"
PLUM   = "#A44088"
TEAL   = "#00886C"
NAVY   = "#1E477A"
SLATE  = "#5C6672"
GOLD   = "#C48A10"

PANEL_FONT = {"family": "sans-serif", "weight": "bold", "size": 11.2, "color": "#111111"}


def style_ax(ax, panel: str, title: str, subtitle: str = "", log_y: bool = False, log_x: bool = False):
    for sp in ("top", "right", "bottom", "left"):
        ax.spines[sp].set_visible(True)
        ax.spines[sp].set_color("#1A1A1A")
        ax.spines[sp].set_linewidth(0.85)
    ax.tick_params(
        axis="both", which="major", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=3.8, width=0.8, labelsize=9.1, pad=3.8, colors="#1A1A1A",
    )
    ax.tick_params(
        axis="both", which="minor", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=2.0, width=0.6, colors="#1A1A1A",
    )
    if log_y:
        ax.set_yscale("log")
    if log_x:
        ax.set_xscale("log")
    ax.minorticks_on()
    ax.grid(True, which="major", color="#EAEAEA", linewidth=0.55, linestyle="-", zorder=0)
    ax.set_axisbelow(True)

    if subtitle:
        ax.text(-0.02, 1.115, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.50, 1.115, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=10.1, fontweight="normal", color="#111111")
        ax.text(0.50, 1.030, subtitle, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=8.55, color="#555555")
    else:
        ax.text(-0.02, 1.040, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.50, 1.040, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=10.1, fontweight="normal", color="#111111")


def eb_kwargs(color: str, marker: str, hollow: bool = False, ls: str = "-", ms: float = 4.3, lw: float = 1.2):
    return dict(
        color=color,
        marker=marker,
        markersize=ms,
        markerfacecolor=("white" if hollow else color),
        markeredgecolor=color,
        markeredgewidth=1.05,
        linestyle=ls,
        linewidth=lw,
        elinewidth=0.82,
        capsize=2.1,
        capthick=0.82,
    )


def mk_kwargs(color: str, marker: str, hollow: bool = False, ls: str = "-", ms: float = 4.5, lw: float = 1.25):
    return dict(
        color=color,
        marker=marker,
        markersize=ms,
        markerfacecolor=("white" if hollow else color),
        markeredgecolor=color,
        markeredgewidth=1.05,
        linestyle=ls,
        linewidth=lw,
    )


def exact_saturated_cut_bits(depth: int, w: int, L_ref: int = 36) -> int:
    L = max(L_ref, w + 2 * depth + 4)
    r_mid = min(L - 2, max(w, (L - 1 + w) // 2))
    return max(
        compute_column_sweep_cut(L, depth, w, r, L // 2)["col_sweep_cut_bits"]
        for r in range(max(w, r_mid - 2), min(L - 1, r_mid + 3))
    )


def interp_required_window(ws: np.ndarray, ys: np.ndarray, target_err: float) -> tuple[float, bool]:
    if ys[0] <= target_err:
        return float(ws[0]), True
    if ys[-1] <= target_err:
        idx = int(np.where(ys <= target_err)[0][0])
        w0, w1 = float(ws[idx - 1]), float(ws[idx])
        y0, y1 = math.log(float(ys[idx - 1])), math.log(float(ys[idx]))
        return w0 + (math.log(target_err) - y0) / (y1 - y0) * (w1 - w0), True
    sl, ic = np.polyfit(ws[-4:], np.log(ys[-4:]), 1)
    return float((math.log(target_err) - float(ic)) / float(sl)), False


def surface_code_distance(p_target: float, lam: float, prefactor: float = 0.08) -> int:
    for dc in range(3, 55, 2):
        if prefactor * (lam ** (-0.5 * (dc + 1))) <= p_target:
            return dc
    return 55


def main() -> None:
    base = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent))
    res_dir = base / "results"
    fig_dir = base / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIXGeneral"],
        "font.sans-serif": ["DejaVu Sans"],
        "mathtext.fontset": "stix",
        "font.size": 9.0,
        "axes.labelsize": 10.1,
        "legend.fontsize": 7.7,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    e8a_payload = json.load((res_dir / "exp8a_runtime_v100.json").open())
    e8a = e8a_payload["records"]
    e8b = json.load((res_dir / "exp8b_haar192_wide_windows.json").open())
    e8c = json.load((res_dir / "exp8c_qec_midcircuit_clifford.json").open())
    e3a = json.load((res_dir / "exp3a_haar_large.json").open())
    e5a = json.load((res_dir / "exp5a_scaling_ultra.json").open())
    e6  = json.load((res_dir / "exp6_haar_192_200q.json").open())

    # Sanity cross-check: Exp 8B w=12 on V100 matches Exp 6A w=12 to machine precision!
    for k in e8b["k_list"]:
        v6 = e6["24x8_d6_hi"]["by_k"][str(k)]["mean"]["12"]
        v8 = e8b["by_k"][str(k)]["mean"]["12"]
        assert abs(v6 - v8) < 1e-12, f"Exp 6A vs 8B w=12 mismatch at k={k}: {v6} vs {v8}"

    leg_clean = dict(frameon=False, handlelength=1.6, labelspacing=0.28, handletextpad=0.45)

    # =========================================================================
    # FIGURE 1 (1x2, LINEAR AXES): Balanced ~1.88:1 canvas, 6:5 landscape panels
    # =========================================================================
    fig, axes = plt.subplots(1, 2, figsize=(8.55, 4.30))
    fig.subplots_adjust(wspace=0.25, top=0.83, bottom=0.145, left=0.082, right=0.982)
    for a in axes:
        a.set_box_aspect(0.86)

    # Fit strip-length scaling t_site(L) = t0 + alpha * L (s/site) on consistent-treewidth points
    def get_series(regime: str, d: int, w: int, max_tw: float = 27.5):
        rows = sorted(
            [r for r in e8a if r["row_regime"] == regime and r["depth"] == d
             and r["w"] == w and r["site_gpu_time_ms"] is not None
             and r["contraction_width_log2"] <= max_tw],
            key=lambda x: x["n"],
        )
        Ls = np.array([r["L"] for r in rows], dtype=float)
        ns = np.array([r["n"] for r in rows], dtype=float)
        t_site_s = np.array([r["site_gpu_time_ms"] / 1000.0 for r in rows], dtype=float)
        t_full_s = np.array([r["est_full_sample_sec"] for r in rows], dtype=float)
        return Ls, ns, t_site_s, t_full_s

    # Panel (a): Measured V100 runtime up to n = 1,024 qubits across d = 4 and d = 6 (linear axes)
    ax = axes[0]
    style_ax(
        ax, "a", r"Measured runtime to $1{,}024$ qubits",
        r"1 $\times$ NVIDIA Tesla V100-SXM2-32GB (FP64)",
        log_y=False, log_x=False,
    )
    panel_a_cfg = [
        ("interior_bulk", 4, 1, 21.0, BLUE,   "o", False, "-",  r"$d = 4, w = 1$ (bulk cut $24$)"),
        ("interior_bulk", 4, 2, 21.0, TEAL,   "^", True,  "--", r"$d = 4, w = 2$ (bulk cut $24$)"),
        ("interior_bulk", 4, 3, 21.0, ORANGE, "s", False, "-",  r"$d = 4, w = 3$ (bulk cut $32$)"),
        ("interior_bulk", 6, 1, 26.5, NAVY,   "v", True,  "-.", r"$d = 6, w = 1$ (bulk cut $32$)"),
        ("last_row",      6, 2, 26.5, PLUM,   "D", True,  ":",  r"$d = 6, w = 2$ (boundary cut $28$)"),
    ]
    for regime, d, w, max_tw, col, mk, hol, ls, lbl in panel_a_cfg:
        Ls, ns, t_site_s, t_full_s = get_series(regime, d, w, max_tw=max_tw)
        keep = ns <= 1024
        Ls_k, ns_k, ts_k, tf_k = Ls[keep], ns[keep], t_site_s[keep], t_full_s[keep]
        # Fit t_site(L) = t0 + alpha * L on L >= 8
        m_fit = Ls_k >= 8
        alpha, t0 = np.polyfit(Ls_k[m_fit], ts_k[m_fit], 1)
        n_grid = np.linspace(float(ns_k[0]), float(ns_k[-1]), 120)
        ax.plot(n_grid, (n_grid * (t0 + alpha * np.sqrt(n_grid))) / 60.0,
                color=col, linestyle=ls, linewidth=1.25)
        ax.plot(ns_k, tf_k / 60.0, label=lbl, **mk_kwargs(col, mk, hollow=hol, ls="none", ms=4.6))

    ax.set_xlim(0, 1080)
    ax.set_ylim(0, 4.55)
    ax.set_xticks([0, 256, 512, 768, 1024])
    ax.set_xticklabels(["0", "256", "512", "768", "1,024"])
    ax.set_xlabel(r"Number of qubits $n = L^2$")
    ax.set_ylabel("Measured runtime per sample (min)")
    ax.legend(loc="upper left", fontsize=7.65, **leg_clean)

    # Panel (b): Measured up to 2,304 qubits & linear-axis extrapolation to 5,000 qubits
    ax = axes[1]
    style_ax(
        ax, "b", r"Extrapolation to $5{,}000$ qubits",
        r"1 $\times$ NVIDIA Tesla V100-SXM2-32GB (FP64)",
        log_y=False, log_x=False,
    )
    n_ext = np.linspace(36.0, 5000.0, 300)
    ext_cfg = [
        ("interior_bulk", 4, 1, 21.0, BLUE,   "o", False, "-",  r"$d = 4, w = 1$ (to $2{,}304$q)"),
        ("interior_bulk", 4, 2, 21.0, TEAL,   "^", True,  "--", r"$d = 4, w = 2$ (to $2{,}304$q)"),
        ("interior_bulk", 4, 3, 21.0, ORANGE, "s", False, "-",  r"$d = 4, w = 3$ (bulk cut $32$)"),
    ]
    alpha_w1, alpha_w3 = 0.0, 0.0
    for regime, d, w, max_tw, col, mk, hol, ls, lbl in ext_cfg:
        Ls, ns, t_site_s, t_full_s = get_series(regime, d, w, max_tw=max_tw)
        m_fit = Ls >= (10 if w == 3 else 8)
        alpha, t0 = np.polyfit(Ls[m_fit], t_site_s[m_fit], 1)
        if w == 1:
            alpha_w1 = float(alpha)
        if w == 3:
            alpha_w3 = float(alpha)
        # Uncached direct per-site contraction fit: T(n) = n * (t0 + alpha * sqrt(n))
        t_uncached_min = (n_ext * (t0 + alpha * np.sqrt(n_ext))) / 60.0
        ax.plot(n_ext, t_uncached_min, color=col, linestyle=ls, linewidth=1.3)
        ax.plot(ns, t_full_s / 60.0, label=lbl, **mk_kwargs(col, mk, hollow=hol, ls="none", ms=4.5))

    # Strictly linear O(n) row-cached column-sweep runtime: T_cached(n) = 2 * alpha * n
    t_row_w1_min = (2.0 * alpha_w1 * n_ext) / 60.0
    t_row_w3_min = (2.0 * alpha_w3 * n_ext) / 60.0
    ax.plot(n_ext, t_row_w3_min, color=NAVY, linestyle="-.", linewidth=1.3,
            label=r"Row-cached ($\propto n$, $w = 1$–$3$)")
    ax.fill_between(n_ext, t_row_w1_min, t_row_w3_min, color=NAVY, alpha=0.10)

    ax.plot([2304, 2304], [0, 19.5], color=SLATE, linestyle=":", linewidth=0.9, alpha=0.75)
    ax.text(2220, 12.8, "Measured\nto $2{,}304$q", ha="right", va="center", fontsize=7.15, color=SLATE)

    ax.annotate(
        "Uncached strips ($R^2 > 0.999$)\n" + r"$n\,(t_0 + \alpha\sqrt{n})$: $19$–$27\,$min",
        xy=(4320, 21.4), xytext=(300, 17.6),
        fontsize=7.05, color="#8A3F00",
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#FFF8F1", edgecolor=ORANGE, lw=0.75),
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=0.85),
    )
    ax.annotate(
        r"Row-cached ($\propto n$):" + "\n" + r"$0.5$–$0.7\,$min at $5{,}000$q",
        xy=(4300, 0.65), xytext=(2460, 4.2),
        fontsize=7.05, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#F4F8FD", edgecolor=NAVY, lw=0.75),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85),
    )

    ax.set_xlim(0, 5150)
    ax.set_ylim(0, 29.0)
    ax.set_xticks([0, 1000, 2000, 3000, 4000, 5000])
    ax.set_xticklabels(["0", "1,000", "2,000", "3,000", "4,000", "5,000"])
    ax.set_xlabel(r"Number of qubits $n = L^2$")
    ax.set_ylabel("Runtime per $n$-qubit sample (min)")
    ax.legend(loc="upper left", fontsize=7.15, **leg_clean)

    fig.savefig(fig_dir / "fig_runtime_extrapolation.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig_runtime_extrapolation.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE 2: Balanced ~1.76:1 (16:9) composite (near-square left a + right b, c)
    # =========================================================================
    fig = plt.figure(figsize=(9.55, 5.30))
    gs = fig.add_gridspec(
        2, 2, width_ratios=[1.16, 1.0], height_ratios=[1.0, 1.0],
        wspace=0.26, hspace=0.46, top=0.90, bottom=0.105, left=0.082, right=0.982,
    )
    ax_a = fig.add_subplot(gs[:, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 1])
    axes = [ax_a, ax_b, ax_c]

    # Panel (a): Left focal panel — Classical cost vs. readout/logical error rate
    ax = axes[0]
    ax.spines["top"].set_visible(True)
    style_ax(
        ax, "a", "Classical cost vs. readout error rate",
        r"Connected Haar ($n = 192, d = 6$ and $n = 96, d = 4$)",
        log_y=True, log_x=True,
    )
    # Align left-panel title baseline precisely with top-right panel (b)
    ax.texts[0].set_position((-0.02, 1.048))
    ax.texts[1].set_position((0.50, 1.048))
    ax.texts[2].set_position((0.50, 1.013))
    h192 = e6["24x8_d6_hi"]
    ws_merged = sorted(set(h192["windows"]) | set(e8b["windows"]))
    ws_arr = np.array(ws_merged, dtype=float)
    ks192 = [k for k in h192["k_list"] if k > 0]

    for eps_row, col, mk, hol, ls, lbl in [
        (0.05, BLUE,   "o", False, "-",  r"$d = 6$, target $\bar{\delta}_{\rm last} \leq 0.05$"),
        (0.03, ORANGE, "s", True,  "-",  r"$d = 6$, target $\bar{\delta}_{\rm last} \leq 0.03$"),
        (0.02, PLUM,   "D", False, "--", r"$d = 6$, target $\bar{\delta}_{\rm last} \leq 0.02$"),
    ]:
        gammas, costs = [], []
        for k in ks192:
            ys = []
            for w in ws_merged:
                if str(w) in h192["by_k"][str(k)]["mean"]:
                    ys.append(h192["by_k"][str(k)]["mean"][str(w)])
                else:
                    ys.append(e8b["by_k"][str(k)]["mean"][str(w)])
            ys_arr = np.array(ys, dtype=float)
            w_star, is_in = interp_required_window(ws_arr, ys_arr, eps_row)
            assert is_in, f"Expected 100% measured interpolation at k={k}, eps={eps_row}, got w*={w_star}"
            w_lo, w_hi = max(1, int(math.floor(w_star))), max(1, int(math.ceil(w_star)))
            c_lo = exact_saturated_cut_bits(6, w_lo)
            c_hi = exact_saturated_cut_bits(6, w_hi)
            cut_eff = c_lo + (w_star - w_lo) * (c_hi - c_lo)
            gammas.append(k / 192.0)
            costs.append(2.0 * 192.0 * (2.0 ** cut_eff))
        ax.plot(gammas, costs, label=lbl, **mk_kwargs(col, mk, hollow=hol, ls=ls, ms=4.5))

    # Also plot d = 4 (16x6, n = 96) at target bar_delta_last <= 0.03
    h96_d4 = e3a["16x6_d4"]
    ws96 = np.array(h96_d4["windows"], dtype=float)
    ks96 = [k for k in h96_d4["k_list"] if k > 0]
    g4, c4 = [], []
    for k in ks96:
        ys = np.array([h96_d4["by_k"][str(k)]["mean"][str(int(w))] for w in ws96], dtype=float)
        w_star, _ = interp_required_window(ws96, ys, 0.03)
        w_lo, w_hi = max(1, int(math.floor(w_star))), max(1, int(math.ceil(w_star)))
        cut_eff = exact_saturated_cut_bits(4, w_lo) + (w_star - w_lo) * (
            exact_saturated_cut_bits(4, w_hi) - exact_saturated_cut_bits(4, w_lo)
        )
        g4.append(k / 96.0)
        c4.append(2.0 * 96.0 * (2.0 ** cut_eff))
    ax.plot(g4, c4, label=r"$d = 4$, target $\bar{\delta}_{\rm last} \leq 0.03$",
            **mk_kwargs(TEAL, "^", hollow=True, ls="-.", ms=4.6))

    v100_1min = 750e9 * 60.0
    exascale_1yr = 1e18 * 3.15e7
    ax.axhline(v100_1min, color=SLATE, linestyle=":", linewidth=0.9)
    ax.text(0.0043, v100_1min * 1.65, "1 V100: 1 min", ha="left", va="bottom", fontsize=7.35, color=SLATE)
    ax.axhline(exascale_1yr, color="#8B1E3F", linestyle=":", linewidth=0.9)
    ax.text(0.165, exascale_1yr * 1.65, "1 EFLOP/s: 1 yr", ha="right", va="bottom", fontsize=7.35, color="#8B1E3F")

    ax.axvspan(0.017, 0.026, color=TEAL, alpha=0.11, zorder=1)
    ax.text(0.021, 1.2e18, "NISQ\nreadout", ha="center", va="center", fontsize=7.35, color=TEAL)

    ax.set_xlim(3.8e-3, 0.19)
    ax.set_ylim(1e11, 5e61)
    ax.set_xlabel(r"Effective readout / logical error rate $\gamma$")
    ax.set_ylabel(r"Column-sweep operations $2n\,2^{\chi(d,w^*)}$")
    ax.legend(loc="upper right", fontsize=7.6, **leg_clean)

    # Panel (b): Direct mid-circuit 2Q gate + readout QEC threshold curves (Exp 8C, L=16..64)
    ax = axes[1]
    style_ax(
        ax, "b", "Global TV vs. logical gate error",
        r"Mid-circuit 2Q + readout ($d = 10, w = 8$)",
        log_y=True, log_x=True,
    )
    for L_pick, col, mk, hol, ls in [
        (16, ORANGE, "s", True,  "--"),
        (32, BLUE,   "o", False, "-"),
        (48, PLUM,   "D", True,  "-."),
        (64, TEAL,   "^", False, "-"),
    ]:
        ent = e8c["data"][f"L{L_pick}"]
        n_L = ent["n_L"]
        pts = [c for c in ent["curves"] if c["p_gate_L"] > 0 and c["tv_ub_mean"] > 0]
        ps = np.array([c["p_gate_L"] for c in pts])
        ys = np.array([c["tv_ub_mean"] for c in pts])
        ses = np.array([c["tv_ub_se"] for c in pts])
        ax.errorbar(ps, ys, yerr=ses, label=rf"$n_L = {n_L:,}$ ($L = {L_pick}$)",
                    **eb_kwargs(col, mk, hollow=hol, ls=ls, ms=4.3))

    ax.axhline(0.10, color="#8B1E3F", linestyle=":", linewidth=1.0)
    ax.fill_between([5e-6, 1e-2], 1e-4, 0.10, color=BLUE, alpha=0.045)
    ax.text(4.8e-3, 0.116, r"Target $\mathrm{TV} = 0.10$", ha="right", va="bottom",
            fontsize=7.5, color="#8B1E3F")
    p64_star = e8c["data"]["L64"]["p_gate_L_star_tv010"]
    p64_exp = int(math.floor(math.log10(p64_star)))
    p64_mant = p64_star / (10.0 ** p64_exp)
    ax.annotate(
        r"QEC gate threshold" + "\n" + rf"$p_L^* \approx {p64_mant:.1f}\times 10^{{{p64_exp}}}$" + "\n" + r"($n_L = 4{,}096$)",
        xy=(p64_star, 0.10), xytext=(1.1e-5, 0.015),
        fontsize=7.25, color=TEAL,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#F3FBF8", edgecolor=TEAL, lw=0.75),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.85),
    )

    ax.set_xlim(8.5e-6, 5.8e-3)
    ax.set_ylim(5.0e-4, 0.65)
    ax.set_xlabel(r"Logical 2Q gate & readout error rate $p_L$")
    ax.set_ylabel(r"Mean global TV bound $\sum_{i\in T}\delta_i$")
    ax.legend(loc="lower left", fontsize=7.4, **leg_clean)

    # Panel (c): Required QEC physical qubits directly from Exp 8C empirical p_L*(n_L)
    ax = axes[2]
    style_ax(
        ax, "c", "QEC physical-qubit overhead",
        r"Surface code ($2\,d_{\rm code}^2$ phys./logical)",
        log_y=True, log_x=True,
    )
    emp_ns, emp_pstars = [], []
    for L in e8c["Ls"]:
        ent = e8c["data"][f"L{L}"]
        emp_ns.append(float(ent["n_L"]))
        emp_pstars.append(float(ent["p_gate_L_star_tv010"]))
    emp_ns_arr = np.array(emp_ns)
    emp_pstars_arr = np.array(emp_pstars)
    # Fit c_emp = mean(n_L * p_L^*) across the 8 measured sizes L = 16..64
    c_gate_mean = float(np.mean(emp_ns_arr * emp_pstars_arr))

    # Readout-only lower bound from Exp 5A (ideal gates, only readout error gamma_L^* = 2 * p_ro^*)
    ro_kstars = []
    for L in e5a["Ls"]:
        regs = e5a["data"][f"L{L}"]["regimes"]
        y2, y4 = regs["k=2"]["tv_ub"]["mean"][1], regs["k=4"]["tv_ub"]["mean"][1]
        ro_kstars.append(2.0 + (math.log(0.10) - math.log(y2)) / (math.log(y4) - math.log(y2)) * 2.0)
    c_ro_mean = float(np.mean(ro_kstars))

    n_grid = np.geomspace(256.0, 10000.0, 140)
    p_gate_grid = c_gate_mean / n_grid
    g_ro_grid = c_ro_mean / n_grid

    n_phys_willow = np.array([2 * (surface_code_distance(p, 2.14) ** 2) * n for n, p in zip(n_grid, p_gate_grid)])
    n_phys_lam10  = np.array([2 * (surface_code_distance(p, 10.0) ** 2) * n for n, p in zip(n_grid, p_gate_grid)])
    n_phys_ro     = np.array([2 * (surface_code_distance(g, 10.0) ** 2) * n for n, g in zip(n_grid, g_ro_grid)])

    emp_phys_willow = np.array([2 * (surface_code_distance(p, 2.14) ** 2) * n for n, p in zip(emp_ns_arr, emp_pstars_arr)])
    emp_phys_lam10  = np.array([2 * (surface_code_distance(p, 10.0) ** 2) * n for n, p in zip(emp_ns_arr, emp_pstars_arr)])

    ax.plot(n_grid, n_phys_willow, color=ORANGE, linestyle="-", linewidth=1.35,
            label=r"Near-term QEC ($\Lambda = 2.14$, full circuit)")
    ax.plot(emp_ns_arr, emp_phys_willow, **mk_kwargs(ORANGE, "s", hollow=True, ls="none", ms=4.3))

    ax.plot(n_grid, n_phys_lam10, color=BLUE, linestyle="-", linewidth=1.35,
            label=r"$p_{\rm phys}=10^{-3}$ ($\Lambda = 10$, full circuit)")
    ax.plot(emp_ns_arr, emp_phys_lam10, **mk_kwargs(BLUE, "o", hollow=False, ls="none", ms=4.2))

    ax.plot(n_grid, n_phys_ro, color=TEAL, linestyle="--", linewidth=1.2,
            label=r"$p_{\rm phys}=10^{-3}$ (readout-only bound)")

    dc_1024_wil = surface_code_distance(e8c["data"]["L32"]["p_gate_L_star_tv010"], 2.14)
    dc_4096_wil = surface_code_distance(e8c["data"]["L64"]["p_gate_L_star_tv010"], 2.14)
    dc_1024_l10 = surface_code_distance(e8c["data"]["L32"]["p_gate_L_star_tv010"], 10.0)
    dc_4096_l10 = surface_code_distance(e8c["data"]["L64"]["p_gate_L_star_tv010"], 10.0)

    ax.text(980, 2 * (dc_1024_wil ** 2) * 1024 * 1.48, rf"$d_{{\rm code}}={dc_1024_wil}$",
            ha="center", va="bottom", fontsize=7.4, color=ORANGE)
    ax.text(4096, 2 * (dc_4096_wil ** 2) * 4096 * 1.48, rf"$d_{{\rm code}}={dc_4096_wil}$",
            ha="center", va="bottom", fontsize=7.4, color=ORANGE)
    ax.text(1024, 2 * (dc_1024_l10 ** 2) * 1024 * 1.45, rf"$d_{{\rm code}}={dc_1024_l10}$",
            ha="center", va="bottom", fontsize=7.4, color=BLUE)
    ax.text(4096, 2 * (dc_4096_l10 ** 2) * 4096 * 1.45, rf"$d_{{\rm code}}={dc_4096_l10}$",
            ha="center", va="bottom", fontsize=7.4, color=BLUE)

    ax.set_xlim(220, 11500)
    ax.set_ylim(3e3, 4.8e7)
    ax.set_xticks([256, 1024, 4096, 10000])
    ax.set_xticklabels(["256", "1,024", "4,096", "10,000"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_xlabel(r"Logical circuit size $n_L = L^2$")
    ax.set_ylabel(r"Required physical qubits $N_{\rm phys}$")
    ax.legend(loc="upper left", fontsize=7.25, **leg_clean)

    fig.savefig(fig_dir / "fig_cost_vs_error_qec.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig_cost_vs_error_qec.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print("Saved updated V100/Xeon figures:")
    print(" ", fig_dir / "fig_runtime_extrapolation.pdf")
    print(" ", fig_dir / "fig_runtime_extrapolation.png")
    print(" ", fig_dir / "fig_cost_vs_error_qec.pdf")
    print(" ", fig_dir / "fig_cost_vs_error_qec.png")
    print(f"Full-circuit 2Q gate threshold scaling: n_L * p_L* = {c_gate_mean:.4f} (std={np.std(emp_ns_arr*emp_pstars_arr):.4f})")
    print(f"  n_L=1,024: measured p_L*={e8c['data']['L32']['p_gate_L_star_tv010']:.3e} -> d_code={dc_1024_l10} (N_phys={2*dc_1024_l10**2*1024:,} at Lambda=10) | d_code={dc_1024_wil} (N_phys={2*dc_1024_wil**2*1024:,} at Lambda=2.14)")
    print(f"  n_L=4,096: measured p_L*={e8c['data']['L64']['p_gate_L_star_tv010']:.3e} -> d_code={dc_4096_l10} (N_phys={2*dc_4096_l10**2*4096:,} at Lambda=10) | d_code={dc_4096_wil} (N_phys={2*dc_4096_wil**2*4096:,} at Lambda=2.14)")


if __name__ == "__main__":
    main()
