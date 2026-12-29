"""Generate the two supplementary scaling & QEC figures from full V100/CPU datasets:

1. `fig_runtime_extrapolation.{pdf,png}` (1x2, linear axes):
   (a) Measured double-precision (`complex128`) per-site tensor-network contraction time
       t_site (ms) vs. lattice side L = sqrt(n) on 1 x NVIDIA Tesla V100-SXM2-32GB up to
       L = 48 (n = 2,304 qubits, `exp8a_runtime_v100.json`), displaying ALL measured points
       (including heuristic treewidth jumps) without silent filtering.
   (b) Estimated independent-strip full-sample runtime n * t_site (min) extrapolated on
       linear axes to n = 5,000 qubits at d = 4 across w = 1, 2, 3, together with the
       clipped last-row boundary reference for w = 1.

2. `fig_cost_vs_error_qec.{pdf,png}` (2x2 GridSpec: tall left a + stacked right b, c):
   (a) Asymptotic bulk column-cut dimension 2^{bar_chi(d, w*)} on extended square lattices
       (L > w* + 2d) at the required window width w*(gamma) interpolated from connected
       192-qubit (24x8, d=6) and 96-qubit (16x6, d=4) Haar circuits (`exp6`, `exp8b`, `exp3a`),
       using exact parity-averaged bulk cuts bar_chi(4, w) = 16 + 4w and bar_chi(6, w) = 20 + 8w
       with +/- 1 SE propagated uncertainty bars.
   (b) Mean global TV upper bound vs. logical 2Q gate & readout error rate p_L in d=10, w=8
       Clifford circuits across n_L = 256 .. 4,096 (`exp8c_qec_midcircuit_clifford.json`),
       with floor markers for zero-hit sample means and safe log-axis error bars.
   (c) Implied rotated-surface-code patch qubits N_phys = 2 * d_code^2 * n_L (excluding
       routing ancillas) under d_code syndrome cycles per 2Q logical gate
       (d_code * 0.03 * Lambda^{-(d_code+1)/2} <= p_L*) and 1 cycle per destructive logical
       readout (0.03 * Lambda^{-(d_code+1)/2} <= p_ro* = gamma_L* / 2 from direct Bernoulli
       readout-only thresholds).
"""
from __future__ import annotations

import json
import math
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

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


def parity_avg_bulk_cut_bits(depth: int, w: float) -> float:
    """Exact parity-averaged interior bulk column-sweep cut width in binary legs
    on extended square lattices L > w + 2d:
      - depth = 4: bar_chi(4, w) = 16 + 4 * w
      - depth = 6: bar_chi(6, w) = 20 + 8 * w
    Matches 0.5 * (cut(r_even) + cut(r_odd)) identically for every integer w >= 1.
    """
    if depth == 4:
        return 16.0 + 4.0 * float(w)
    if depth == 6:
        return 20.0 + 8.0 * float(w)
    raise ValueError(f"Unsupported depth {depth}")


def interp_required_window(ws: np.ndarray, ys: np.ndarray, target_err: float) -> tuple[float, bool]:
    if ys[0] <= target_err:
        return float(ws[0]), True
    if ys[-1] <= target_err:
        idx = int(np.where(ys <= target_err)[0][0])
        w0, w1 = float(ws[idx - 1]), float(ws[idx])
        y0, y1 = math.log(float(ys[idx - 1])), math.log(float(ys[idx]))
        return w0 + (math.log(target_err) - y0) / (y1 - y0) * (w1 - w0), True
    return float("nan"), False


def surface_code_distance_gate(p_target: float, lam: float, c_cycle: float = 0.03) -> int:
    """Odd rotated-surface-code distance d_code satisfying
    d_code * c_cycle * Lambda^{-(d_code + 1)/2} <= p_target
    (accounting for d_code syndrome cycles per lattice-surgery 2Q gate).
    """
    for dc in range(3, 75, 2):
        if dc * c_cycle * (lam ** (-0.5 * (dc + 1))) <= p_target:
            return dc
    return 75


def surface_code_distance_readout(p_ro_target: float, lam: float, c_cycle: float = 0.03) -> int:
    """Odd rotated-surface-code distance d_code for a single destructive logical
    measurement round: c_cycle * Lambda^{-(d_code + 1)/2} <= p_ro_target.
    """
    for dc in range(3, 75, 2):
        if c_cycle * (lam ** (-0.5 * (dc + 1))) <= p_ro_target:
            return dc
    return 75


def fit_line_r2(xs: np.ndarray, ys: np.ndarray) -> tuple[float, float, float]:
    slope, intercept = np.polyfit(xs, ys, 1)
    pred = intercept + slope * xs
    ss_res = float(np.sum((ys - pred) ** 2))
    ss_tot = float(np.sum((ys - np.mean(ys)) ** 2))
    r2 = 1.0 - ss_res / max(1e-30, ss_tot)
    return float(slope), float(intercept), float(r2)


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
        "legend.fontsize": 7.6,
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
    e6  = json.load((res_dir / "exp6_haar_192_200q.json").open())

    for k in e8b["k_list"]:
        v6 = e6["24x8_d6_hi"]["by_k"][str(k)]["mean"]["12"]
        v8 = e8b["by_k"][str(k)]["mean"]["12"]
        assert abs(v6 - v8) < 1e-12, f"Exp 6A vs 8B w=12 mismatch at k={k}: {v6} vs {v8}"

    leg_clean = dict(frameon=False, handlelength=1.6, labelspacing=0.28, handletextpad=0.45)

    def get_all_measured(regime: str, d: int, w: int):
        rows = sorted(
            [r for r in e8a if r["row_regime"] == regime and r["depth"] == d
             and r["w"] == w and r["site_gpu_time_ms"] is not None],
            key=lambda x: x["L"],
        )
        Ls = np.array([r["L"] for r in rows], dtype=float)
        ns = np.array([r["n"] for r in rows], dtype=float)
        tws = np.array([r["contraction_width_log2"] for r in rows], dtype=float)
        t_ms = np.array([r["site_gpu_time_ms"] for r in rows], dtype=float)
        t_full_min = np.array([r["est_full_sample_sec"] / 60.0 for r in rows], dtype=float)
        return Ls, ns, tws, t_ms, t_full_min

    # =========================================================================
    # FIGURE 1 (1x2): (a) Measured t_site vs L; (b) Independent-strip estimate to 5,000q
    # Styled to match main-text Fig. 3–4 and sized for ~1:1 printing at 0.95\linewidth in SM.tex
    # =========================================================================
    fig, axes = plt.subplots(1, 2, figsize=(7.25, 3.45))
    fig.subplots_adjust(wspace=0.255, top=0.895, bottom=0.155, left=0.082, right=0.985)
    for a in axes:
        a.set_box_aspect(0.88)

    rt_panel_font = {"family": "sans-serif", "weight": "bold", "size": 11.6, "color": "#111111"}

    def style_rt_ax(ax_i, panel_letter: str, title_str: str):
        for sp in ("top", "right", "bottom", "left"):
            ax_i.spines[sp].set_visible(True)
            ax_i.spines[sp].set_color("#1F2328")
            ax_i.spines[sp].set_linewidth(0.88)
        ax_i.tick_params(
            axis="both", which="major", direction="in",
            top=True, right=True, bottom=True, left=True,
            length=3.9, width=0.82, labelsize=9.3, pad=3.7, colors="#1A1A1A",
        )
        ax_i.tick_params(
            axis="both", which="minor", direction="in",
            top=True, right=True, bottom=True, left=True,
            length=2.0, width=0.62, colors="#1A1A1A",
        )
        ax_i.minorticks_on()
        ax_i.grid(True, which="major", color="#ECEFF3", linewidth=0.58, linestyle="-", zorder=0)
        ax_i.set_axisbelow(True)
        ax_i.text(-0.020, 1.044, panel_letter, transform=ax_i.transAxes,
                  ha="left", va="bottom", fontdict=rt_panel_font)
        ax_i.text(0.50, 1.044, title_str, transform=ax_i.transAxes,
                  ha="center", va="bottom", fontsize=10.5, fontweight="normal", color="#111111")

    leg_rt = dict(frameon=False, handlelength=1.85, labelspacing=0.25, handletextpad=0.48)

    # Panel (a): Directly measured per-site contraction time t_site (ms) vs strip length L (d = 4)
    ax = axes[0]
    style_rt_ax(ax, "a", r"Measured per-site time on one V100")

    fits_d4: dict[tuple[str, int], tuple[float, float, float]] = {}

    # d = 4, w = 1, 2, 3 interior bulk + d = 4, w = 1 last row (all measured to L = 48)
    d4_series = [
        ("interior_bulk", 3, ORANGE, "s", False, "-",  r"$d = 4,\ w = 3$ (bulk, cut $32$)"),
        ("interior_bulk", 2, TEAL,   "^", True,  "--", r"$d = 4,\ w = 2$ (bulk, cut $24$)"),
        ("interior_bulk", 1, BLUE,   "o", False, "-",  r"$d = 4,\ w = 1$ (bulk, cut $24$)"),
        ("last_row",      1, PLUM,   "D", True,  ":",  r"$d = 4,\ w = 1$ (last row, cut $16$)"),
    ]
    for regime, w, col, mk, hol, ls, lbl in d4_series:
        Ls, ns, tws, tms, _ = get_all_measured(regime, 4, w)
        m_fit = Ls >= 10
        alpha_ms, t0_ms, r2 = fit_line_r2(Ls[m_fit], tms[m_fit])
        fits_d4[(regime, w)] = (alpha_ms, t0_ms, r2)

        L_grid = np.linspace(10.0, float(Ls[-1]), 100)
        ax.plot(L_grid, t0_ms + alpha_ms * L_grid, color=col, linestyle=ls, linewidth=1.4)
        ax.plot(Ls, tms, **mk_kwargs(col, mk, hollow=hol, ls="none", ms=4.65))
        ax.plot([], [], label=lbl, **mk_kwargs(col, mk, hollow=hol, ls=ls, ms=4.65, lw=1.4))

    ax.set_xlim(3.5, 50.5)
    ax.set_ylim(0, 260)
    ax.set_xticks([6, 12, 20, 30, 40, 48])
    ax.set_yticks([0, 50, 100, 150, 200, 250])
    ax.set_xlabel(r"Lattice side / strip length $L = \sqrt{n}$", fontsize=10.3, labelpad=3.8)
    ax.set_ylabel(r"Measured time per site $t_{\rm site}$ (ms)", fontsize=10.3, labelpad=3.8)
    ax.legend(loc="upper left", fontsize=8.55, **leg_rt)

    # Panel (b): Independent-strip sample-time estimate n * t_site(sqrt(n)) extrapolated to 5,000 qubits
    ax = axes[1]
    style_rt_ax(ax, "b", r"Independent-strip estimate to $5{,}000$ qubits")
    n_ext = np.linspace(36.0, 5000.0, 300)
    ext_cfg = [
        ("interior_bulk", 3, ORANGE, "s", False, "-",  r"$d = 4,\ w = 3$ (bulk)"),
        ("interior_bulk", 2, TEAL,   "^", True,  "--", r"$d = 4,\ w = 2$ (bulk)"),
        ("interior_bulk", 1, BLUE,   "o", False, "-",  r"$d = 4,\ w = 1$ (bulk)"),
        ("last_row",      1, PLUM,   "D", True,  ":",  r"$d = 4,\ w = 1$ (last-row ref.)"),
    ]
    t_ext_curves: dict[tuple[str, int], np.ndarray] = {}
    for regime, w, col, mk, hol, ls, lbl in ext_cfg:
        Ls, ns, tws, _, tf_min = get_all_measured(regime, 4, w)
        alpha_ms, t0_ms, _ = fits_d4[(regime, w)]
        t_curve_min = (n_ext * (t0_ms + alpha_ms * np.sqrt(n_ext)) / 1000.0) / 60.0
        t_ext_curves[(regime, w)] = t_curve_min
        ax.plot(n_ext, t_curve_min, color=col, linestyle=ls, linewidth=1.4)
        ax.plot(ns, tf_min, **mk_kwargs(col, mk, hollow=hol, ls="none", ms=4.55))
        ax.plot([], [], label=lbl, **mk_kwargs(col, mk, hollow=hol, ls=ls, ms=4.55, lw=1.4))

    # Shade envelope between w=1 last-row reference and w=1 interior-bulk upper bound
    ax.fill_between(
        n_ext, t_ext_curves[("last_row", 1)], t_ext_curves[("interior_bulk", 1)],
        color=BLUE, alpha=0.08,
    )

    ax.plot([2304, 2304], [0, 13.6], color=SLATE, linestyle=":", linewidth=1.0, alpha=0.82)
    ax.text(2200, 11.2, "Measured\nto $2{,}304$q", ha="right", va="center", fontsize=8.35, color=SLATE)

    t5k_w1 = float(t_ext_curves[("interior_bulk", 1)][-1])
    t5k_w3 = float(t_ext_curves[("interior_bulk", 3)][-1])
    y_arrow_w3 = float(np.interp(4420.0, n_ext, t_ext_curves[("interior_bulk", 3)]))
    ax.annotate(
        rf"$n\,(t_0 + \alpha\sqrt{{n}}),\ R^2 > 0.9995$" + "\n"
        + rf"${t5k_w1:.1f}$–${t5k_w3:.1f}\,$min at $5{{,}}000$q",
        xy=(4420, y_arrow_w3), xytext=(250, 16.2),
        fontsize=8.3, color="#8A3F00",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF8F1", edgecolor=ORANGE, lw=0.82),
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=0.92),
    )

    ax.set_xlim(0, 5180)
    ax.set_ylim(0, 31.2)
    ax.set_xticks([0, 1000, 2000, 3000, 4000, 5000])
    ax.set_xticklabels(["0", "1,000", "2,000", "3,000", "4,000", "5,000"])
    ax.set_yticks([0, 5, 10, 15, 20, 25, 30])
    ax.set_xlabel(r"Number of qubits $n = L^2$", fontsize=10.3, labelpad=3.8)
    ax.set_ylabel(r"Estimated sample time $n\,t_{\rm site}$ (min)", fontsize=10.3, labelpad=3.8)
    ax.legend(loc="upper left", fontsize=8.55, **leg_rt)

    fig.savefig(fig_dir / "fig_runtime_extrapolation.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig_runtime_v100.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig_runtime_extrapolation.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE 2: Composite (left a: bulk cut scale vs gamma + right b, c: Clifford mid-circuit & QEC)
    # =========================================================================
    # =========================================================================
    # FIGURE 2: Wider composite (~1.92:1) so left focal panel (a) is ~1:1 square
    #           and printed typography matches main-text Fig. 1–3 scale
    # =========================================================================
    fig = plt.figure(figsize=(8.65, 4.42))
    gs = fig.add_gridspec(
        2, 2, width_ratios=[1.14, 1.0], height_ratios=[1.0, 1.0],
        wspace=0.27, hspace=0.46, top=0.922, bottom=0.118, left=0.080, right=0.986,
    )
    ax_a = fig.add_subplot(gs[:, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[1, 1])
    axes = [ax_a, ax_b, ax_c]

    main_panel_font = {"family": "sans-serif", "weight": "bold", "size": 11.8, "color": "#111111"}

    def style_main_ax(ax_i, panel_letter: str, title_str: str, log_y: bool = True, log_x: bool = True):
        for sp in ("top", "right", "bottom", "left"):
            ax_i.spines[sp].set_visible(True)
            ax_i.spines[sp].set_color("#1F2328")
            ax_i.spines[sp].set_linewidth(0.88)
        ax_i.tick_params(
            axis="both", which="major", direction="in",
            top=True, right=True, bottom=True, left=True,
            length=3.9, width=0.82, labelsize=9.2, pad=3.8, colors="#1A1A1A",
        )
        ax_i.tick_params(
            axis="both", which="minor", direction="in",
            top=True, right=True, bottom=True, left=True,
            length=2.0, width=0.62, colors="#1A1A1A",
        )
        if log_y:
            ax_i.set_yscale("log")
        if log_x:
            ax_i.set_xscale("log")
        ax_i.minorticks_on()
        ax_i.grid(True, which="major", color="#ECEFF3", linewidth=0.58, linestyle="-", zorder=0)
        ax_i.set_axisbelow(True)
        # Match exact physical baseline height above top spine across tall panel a (2.46x) and half-height b, c (1.0x)
        y_hdr = 1.0244 if panel_letter == "a" else 1.060
        x_let = -0.020 if panel_letter == "a" else -0.022
        ax_i.text(x_let, y_hdr, panel_letter, transform=ax_i.transAxes,
                  ha="left", va="bottom", fontdict=main_panel_font)
        ax_i.text(0.50, y_hdr, title_str, transform=ax_i.transAxes,
                  ha="center", va="bottom", fontsize=10.4, fontweight="normal", color="#111111")

    leg_main = dict(frameon=False, handlelength=1.6, labelspacing=0.26, handletextpad=0.45)

    # Panel (a): Column-sweep FLOP lower bound 16 * n * 2^{\bar{\chi}(d, w^*)} vs. readout rate gamma
    ax = axes[0]
    style_main_ax(ax, "a", "Classical sampling cost vs. readout noise", log_y=True, log_x=True)

    h192 = e6["24x8_d6_hi"]
    ws_merged = sorted(set(h192["windows"]) | set(e8b["windows"]))
    ws_arr = np.array(ws_merged, dtype=float)
    ks192 = [k for k in h192["k_list"] if k > 0]

    # Rigorous row-cached column-sweep FLOP lower bound:
    # 2*n column-transfer steps * 8 real FLOPs per complex multiply-add * 2^{\bar{\chi}(d, w^*)}
    flop_prefac_192 = 16.0 * 192.0
    for eps_row, col, mk, hol, ls, lbl in [
        (0.05, BLUE,   "o", False, "-",  r"$d = 6,\ \bar{\delta}_{\rm last} \leq 0.05$"),
        (0.03, ORANGE, "s", True,  "-",  r"$d = 6,\ \bar{\delta}_{\rm last} \leq 0.03$"),
        (0.02, PLUM,   "D", False, "--", r"$d = 6,\ \bar{\delta}_{\rm last} \leq 0.02$"),
    ]:
        gammas, costs, ylo_l, yhi_l = [], [], [], []
        for k in ks192:
            means, ses = [], []
            for w in ws_merged:
                if str(w) in h192["by_k"][str(k)]["mean"]:
                    means.append(h192["by_k"][str(k)]["mean"][str(w)])
                    ses.append(h192["by_k"][str(k)]["se"][str(w)])
                else:
                    means.append(e8b["by_k"][str(k)]["mean"][str(w)])
                    ses.append(e8b["by_k"][str(k)]["se"][str(w)])
            m_arr = np.array(means, dtype=float)
            s_arr = np.array(ses, dtype=float)
            w_mid, ok_m = interp_required_window(ws_arr, m_arr, eps_row)
            w_lo,  ok_l = interp_required_window(ws_arr, np.maximum(1e-12, m_arr - s_arr), eps_row)
            w_hi,  ok_h = interp_required_window(ws_arr, m_arr + s_arr, eps_row)
            # Exclude finite-strip boundary saturation where +1 SE exceeds max measured w = 22
            if not (ok_m and ok_l and ok_h):
                continue
            c_mid = flop_prefac_192 * (2.0 ** parity_avg_bulk_cut_bits(6, w_mid))
            c_lo  = flop_prefac_192 * (2.0 ** parity_avg_bulk_cut_bits(6, w_lo))
            c_hi  = flop_prefac_192 * (2.0 ** parity_avg_bulk_cut_bits(6, w_hi))
            gammas.append(k / 192.0)
            costs.append(c_mid)
            ylo_l.append(max(0.0, c_mid - c_lo))
            yhi_l.append(max(0.0, c_hi - c_mid))
        ax.errorbar(gammas, costs, yerr=[ylo_l, yhi_l], label=lbl,
                    **eb_kwargs(col, mk, hollow=hol, ls=ls, ms=4.7, lw=1.4))

    # d = 4 (16x6, n = 96) at target bar_delta_last <= 0.03
    h96_d4 = e3a["16x6_d4"]
    ws96 = np.array(h96_d4["windows"], dtype=float)
    ks96 = [k for k in h96_d4["k_list"] if k > 0]
    flop_prefac_96 = 16.0 * 96.0
    g4, c4_v, c4_lo, c4_hi = [], [], [], []
    for k in ks96:
        m_arr = np.array([h96_d4["by_k"][str(k)]["mean"][str(int(w))] for w in ws96], dtype=float)
        s_arr = np.array([h96_d4["by_k"][str(k)]["se"][str(int(w))] for w in ws96], dtype=float)
        w_mid, ok_m = interp_required_window(ws96, m_arr, 0.03)
        w_lo,  ok_l = interp_required_window(ws96, np.maximum(1e-12, m_arr - s_arr), 0.03)
        w_hi,  ok_h = interp_required_window(ws96, m_arr + s_arr, 0.03)
        if not (ok_m and ok_l and ok_h):
            continue
        cm = flop_prefac_96 * (2.0 ** parity_avg_bulk_cut_bits(4, w_mid))
        cl = flop_prefac_96 * (2.0 ** parity_avg_bulk_cut_bits(4, w_lo))
        ch = flop_prefac_96 * (2.0 ** parity_avg_bulk_cut_bits(4, w_hi))
        g4.append(k / 96.0)
        c4_v.append(cm)
        c4_lo.append(max(0.0, cm - cl))
        c4_hi.append(max(0.0, ch - cm))
    ax.errorbar(g4, c4_v, yerr=[c4_lo, c4_hi],
                label=r"$d = 4,\ \bar{\delta}_{\rm last} \leq 0.03$",
                **eb_kwargs(TEAL, "^", hollow=True, ls="-.", ms=4.8, lw=1.4))

    # Peak hardware FLOP budgets: 1 Tesla V100 FP64 peak (7.8 TFLOP/s * 60 s) & Exascale (1 EFLOP/s * 1 yr)
    # No opaque white bbox so curve lines are never occluded; placed in clean open regions
    v100_1min_peak = 7.8e12 * 60.0        # 4.68e14 FLOPs
    exascale_1yr   = 1.0e18 * 3.1536e7    # 3.15e25 FLOPs
    ax.axhline(v100_1min_peak, color=SLATE, linestyle=":", linewidth=1.05)
    ax.text(0.0043, v100_1min_peak * 0.36, "1 V100: 1 min",
            ha="left", va="top", fontsize=8.5, color=SLATE)
    ax.axhline(exascale_1yr, color="#8B1E3F", linestyle=":", linewidth=1.05)
    ax.text(0.172, exascale_1yr * 2.1, "1 EFLOP/s: 1 yr",
            ha="right", va="bottom", fontsize=8.5, color="#8B1E3F")

    # Calibrated NISQ readout e_0 + e_1 range from Table S1 (31q: 1.53%, 83q: 1.70%, 67q: 2.60%)
    ax.axvspan(0.0153, 0.0260, color=TEAL, alpha=0.105, zorder=1)
    ax.text(0.020, 1.8e28, "NISQ\nreadout", ha="center", va="center",
            fontsize=8.6, color=TEAL)

    ax.set_xlim(3.8e-3, 0.19)
    ax.set_ylim(6e10, 8e57)
    ax.set_xlabel(r"Effective readout noise strength $\gamma$", fontsize=10.3, labelpad=4.0)
    ax.set_ylabel(r"Contraction cost $16n\,2^{\bar{\chi}(d,w^*)}$ (FLOPs)", fontsize=10.3, labelpad=4.0)
    ax.legend(loc="upper right", fontsize=8.6, **leg_main)

    # Panel (b): Mid-circuit 2Q gate + readout Clifford benchmark (Exp 8C, L=16..64)
    ax = axes[1]
    style_main_ax(ax, "b", "Clifford TV bound vs. fault rate", log_y=True, log_x=True)
    y_floor_b = 5.2e-4
    for L_pick, col, mk, hol, ls in [
        (16, ORANGE, "s", True,  "--"),
        (32, BLUE,   "o", False, "-"),
        (48, PLUM,   "D", True,  "-."),
        (64, TEAL,   "^", False, "-"),
    ]:
        ent = e8c["data"][f"L{L_pick}"]
        n_L = ent["n_L"]
        pts_pos = [c for c in ent["curves"] if c["p_gate_L"] > 0 and c["tv_ub_mean"] > 0]
        pts_zero = [c for c in ent["curves"] if c["p_gate_L"] > 0 and c["tv_ub_mean"] == 0]
        ps = np.array([c["p_gate_L"] for c in pts_pos], dtype=float)
        ys = np.array([c["tv_ub_mean"] for c in pts_pos], dtype=float)
        ses = np.array([c["tv_ub_se"] for c in pts_pos], dtype=float)
        # Prevent log-axis uncapped negative lower bars when y - se <= y_floor
        ylo = np.minimum(ses, np.maximum(0.0, ys - np.maximum(y_floor_b * 1.15, 0.25 * ys)))
        ax.errorbar(ps, ys, yerr=[ylo, ses], label=rf"$n_L = {n_L:,}$",
                    **eb_kwargs(col, mk, hollow=hol, ls=ls, ms=4.6, lw=1.4))
        if pts_zero:
            zx = np.array([c["p_gate_L"] for c in pts_zero], dtype=float)
            zy = np.full(len(zx), y_floor_b * 1.20)
            ax.scatter(zx, zy, marker="v", s=24, facecolors="white",
                       edgecolors=col, linewidths=1.1, zorder=6)

    ax.axhline(0.10, color="#8B1E3F", linestyle=":", linewidth=1.05)
    ax.fill_between([5e-6, 1e-2], 1e-4, 0.10, color=BLUE, alpha=0.045)
    ax.text(5.2e-3, 0.125, r"$\mathrm{TV} = 0.10$", ha="right", va="bottom",
            fontsize=8.5, color="#8B1E3F")
    p64_star = e8c["data"]["L64"]["p_gate_L_star_tv010"]
    p64_exp = int(math.floor(math.log10(p64_star)))
    p64_mant = p64_star / (10.0 ** p64_exp)
    ax.annotate(
        rf"$p_L^* \approx {p64_mant:.1f}\times 10^{{{p64_exp}}}$",
        xy=(p64_star, 0.10), xytext=(9.6e-6, 0.026),
        fontsize=8.3, color=TEAL,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F3FBF8", edgecolor=TEAL, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95),
    )

    ax.set_xlim(7.2e-6, 6.0e-3)
    ax.set_ylim(y_floor_b, 0.72)
    ax.set_xlabel(r"Logical error rate $p_L$", fontsize=10.3, labelpad=3.5)
    ax.set_ylabel(r"Global TV bound $\Sigma_{i\in T}\,\delta_i$", fontsize=10.3, labelpad=3.5)
    ax.legend(loc="lower left", fontsize=8.2,
              frameon=False, handlelength=1.45, labelspacing=0.18, handletextpad=0.4)

    # Panel (c): Required surface-code physical qubits (d_code rounds/gate, 1 round/readout)
    ax = axes[2]
    style_main_ax(ax, "c", "Surface-code qubit overhead", log_y=True, log_x=True)
    emp_ns, emp_pstars, emp_pro_stars = [], [], []
    for L in e8c["Ls"]:
        ent = e8c["data"][f"L{L}"]
        ro_ent = e8c["readout_only_data"][f"L{L}"]
        emp_ns.append(float(ent["n_L"]))
        emp_pstars.append(float(ent["p_gate_L_star_tv010"]))
        emp_pro_stars.append(float(ro_ent["p_ro_flip_L_star_tv010"]))
    emp_ns_arr = np.array(emp_ns)
    emp_pstars_arr = np.array(emp_pstars)
    emp_pro_arr = np.array(emp_pro_stars)

    c_gate_mean = float(np.mean(emp_ns_arr * emp_pstars_arr))
    c_gate_sd   = float(np.std(emp_ns_arr * emp_pstars_arr, ddof=1))
    c_pro_mean  = float(np.mean(emp_ns_arr * emp_pro_arr))
    c_gro_mean  = 2.0 * c_pro_mean

    n_grid = np.geomspace(256.0, 10000.0, 220)
    p_gate_grid = c_gate_mean / n_grid
    p_ro_grid   = c_pro_mean / n_grid

    n_phys_willow = np.array([2 * (surface_code_distance_gate(p, 2.14) ** 2) * n for n, p in zip(n_grid, p_gate_grid)])
    n_phys_lam10  = np.array([2 * (surface_code_distance_gate(p, 10.0) ** 2) * n for n, p in zip(n_grid, p_gate_grid)])
    n_phys_ro     = np.array([2 * (surface_code_distance_readout(p, 10.0) ** 2) * n for n, p in zip(n_grid, p_ro_grid)])

    emp_phys_willow = np.array([2 * (surface_code_distance_gate(p, 2.14) ** 2) * n for n, p in zip(emp_ns_arr, emp_pstars_arr)])
    emp_phys_lam10  = np.array([2 * (surface_code_distance_gate(p, 10.0) ** 2) * n for n, p in zip(emp_ns_arr, emp_pstars_arr)])

    ax.plot(n_grid, n_phys_willow, color=ORANGE, linestyle="-", linewidth=1.5,
            label=r"$\Lambda = 2.14$ (gates + readout)")
    ax.plot(emp_ns_arr, emp_phys_willow, **mk_kwargs(ORANGE, "s", hollow=True, ls="none", ms=4.6))

    ax.plot(n_grid, n_phys_lam10, color=BLUE, linestyle="-", linewidth=1.5,
            label=r"$\Lambda = 10$ (gates + readout)")
    ax.plot(emp_ns_arr, emp_phys_lam10, **mk_kwargs(BLUE, "o", hollow=False, ls="none", ms=4.5))

    ax.plot(n_grid, n_phys_ro, color=TEAL, linestyle="--", linewidth=1.35,
            label=r"$\Lambda = 10$ (readout only)")

    dc_1024_wil = surface_code_distance_gate(e8c["data"]["L32"]["p_gate_L_star_tv010"], 2.14)
    dc_4096_wil = surface_code_distance_gate(e8c["data"]["L64"]["p_gate_L_star_tv010"], 2.14)
    dc_1024_l10 = surface_code_distance_gate(e8c["data"]["L32"]["p_gate_L_star_tv010"], 10.0)
    dc_4096_l10 = surface_code_distance_gate(e8c["data"]["L64"]["p_gate_L_star_tv010"], 10.0)

    ax.text(960, 2 * (dc_1024_wil ** 2) * 1024 * 1.65, rf"$d_{{\rm code}}={dc_1024_wil}$",
            ha="center", va="bottom", fontsize=8.4, color=ORANGE)
    ax.text(3900, 2 * (dc_4096_wil ** 2) * 4096 * 1.65, rf"$d_{{\rm code}}={dc_4096_wil}$",
            ha="center", va="bottom", fontsize=8.4, color=ORANGE)
    ax.text(1024, 2 * (dc_1024_l10 ** 2) * 1024 * 1.58, rf"$d_{{\rm code}}={dc_1024_l10}$",
            ha="center", va="bottom", fontsize=8.4, color=BLUE)
    ax.text(4096, 2 * (dc_4096_l10 ** 2) * 4096 * 1.58, rf"$d_{{\rm code}}={dc_4096_l10}$",
            ha="center", va="bottom", fontsize=8.4, color=BLUE)

    ax.set_xlim(215, 11800)
    ax.set_ylim(2.6e3, 1.9e8)
    ax.set_yticks([1e4, 1e5, 1e6, 1e7, 1e8])
    ax.set_xticks([256, 1024, 4096, 10000])
    ax.set_xticklabels(["256", "1,024", "4,096", "10,000"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_xlabel(r"Logical circuit size $n_L = L^2$", fontsize=10.3, labelpad=3.5)
    ax.set_ylabel(r"Physical qubits $N_{\rm phys}$", fontsize=10.3, labelpad=3.5)
    ax.legend(loc="upper left", fontsize=8.2,
              frameon=False, handlelength=1.45, labelspacing=0.20, handletextpad=0.4)

    fig.savefig(fig_dir / "fig_cost_vs_error_qec.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig_cost_vs_error_qec.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print("=== Summary of Verified Numerical Quantities for SM S10 ===")
    for (reg, w), (a_ms, t0_ms, r2) in sorted(fits_d4.items()):
        t2304 = 2304 * (t0_ms + a_ms * 48) / 60000.0
        t5000 = 5000 * (t0_ms + a_ms * math.sqrt(5000.0)) / 60000.0
        print(f"  d=4 {reg:13s} w={w}: alpha={a_ms:.3f} ms/col, t0={t0_ms:.2f} ms, R^2={r2:.5f}, T(2304)={t2304:.2f} min, T(5000)={t5000:.2f} min")
    print(f"  Full-circuit Clifford crossing: n_L * p_L* = {c_gate_mean:.4f} +/- {c_gate_sd:.4f} (1 SD across L=16..64)")
    print(f"  Readout-only Bernoulli crossing: n_L * p_ro* = {c_pro_mean:.4f} (n_L * gamma_L* = {c_gro_mean:.4f})")
    print(f"  n_L=1,024: p_L*={e8c['data']['L32']['p_gate_L_star_tv010']:.3e} -> Lambda=10: d_code={dc_1024_l10} (N_phys={2*dc_1024_l10**2*1024:,}) | Lambda=2.14: d_code={dc_1024_wil} (N_phys={2*dc_1024_wil**2*1024:,})")
    print(f"  n_L=4,096: p_L*={e8c['data']['L64']['p_gate_L_star_tv010']:.3e} -> Lambda=10: d_code={dc_4096_l10} (N_phys={2*dc_4096_l10**2*4096:,}) | Lambda=2.14: d_code={dc_4096_wil} (N_phys={2*dc_4096_wil**2*4096:,})")


if __name__ == "__main__":
    main()
