"""Generate the four 300-DPI figures from numerics/results/*.json using Times New Roman
(matching the submitted manuscript typography, with STIX Times-compatible math font):
  1. fig_main_candidate.png       : Main 4-panel overview
  2. fig_s1_clifford.png          : Large-scale Clifford scaling up to 4,096 qubits
  3. fig_s2_haar_deep_wide_tn.png : Deep d=8 (64q) and wide d=6 (200q) exact Haar + TN scaling
  4. fig_s3_mechanisms_cor2.png   : Haar Eq. (9)/(S8), Eq. (12)/(S17), Cor. 2, and Cor. 3

Equation / theorem numbering follows the December 21 manuscript
(`paper/combined/main_12_21.tex`) and Supplemental Material (`paper/SM.tex`):
  - Theorem 1 / Eq. (14) [SM Thm. S1, Eq. (S2)] : Two-term error decay & threshold
  - Corollary 1 [SM Cor. S1]                    : Fixed-k ideal marginals
  - Corollary 2 [SM Thm. S2, Eq. (S23)]         : General readout channels (gamma_eff)
  - Corollary 3 [SM Prop. S1]                   : Global non-factorizing observables
  - SM Eq. (S5)                                 : Strip tensor-network contraction cost
  - Eq. (9) [SM Eq. (S8)]                       : Two-point conditional covariance
  - Eq. (12) [SM Eq. (S17)]                     : Single-site measurement-axis comparison
"""
from __future__ import annotations

import json
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NAVY  = "#234B7B"
JADE  = "#007A73"
RUST  = "#BA4B20"
SLATE = "#5B6675"
GOLD  = "#C88A1E"
PLUM  = "#7B3F8C"
ROSE  = "#C2416C"
TEAL  = "#2C8FA3"


def style_ax(ax, panel_letter: str, title: str):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_linewidth(0.85)
    ax.spines["bottom"].set_linewidth(0.85)
    ax.spines["left"].set_color("#333333")
    ax.spines["bottom"].set_color("#333333")
    ax.tick_params(direction="out", length=3.8, width=0.8, colors="#222222", labelsize=8.8)
    ax.grid(True, which="major", color="#D8DCE2", linewidth=0.55, alpha=0.75)
    ax.set_axisbelow(True)
    ax.set_title(title, fontsize=10.0, color="#1A1A1A", pad=7, loc="left", x=0.055)
    ax.text(
        -0.01, 1.035, panel_letter,
        transform=ax.transAxes,
        fontsize=12.5, fontweight="bold", color="#111111",
        va="bottom", ha="left",
    )


def fit_exp(xs: np.ndarray, ys: np.ndarray) -> tuple[float, float, float]:
    m = ys > 0
    x, y = xs[m], np.log(ys[m])
    slope, intercept = np.polyfit(x, y, 1)
    y_hat = slope * x + intercept
    ss_res = np.sum((y - y_hat) ** 2)
    ss_tot = np.sum((y - np.mean(y)) ** 2)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return float(np.exp(intercept)), float(-slope), float(r2)


def plot_with_zero_markers(
    ax,
    xs: np.ndarray,
    ys: np.ndarray,
    ses: np.ndarray,
    color: str,
    marker: str,
    label: str,
    y_floor: float,
    zero_thresh: float = 1e-12,
    lw: float = 1.65,
    ms: float = 4.8,
):
    """Plot positive contiguous segments cleanly without bridging straight across exact zeros;
    mark zero-hit observations with hollow downward-pointing triangles at `y_floor`.
    """
    pos = ys > zero_thresh
    # Split positive indices into contiguous runs so lines never bridge over exact zeros
    idx = np.arange(len(xs))
    runs: list[list[int]] = []
    cur: list[int] = []
    for i in idx:
        if pos[i]:
            cur.append(int(i))
        else:
            if cur:
                runs.append(cur)
                cur = []
    if cur:
        runs.append(cur)

    labeled = False
    for run in runs:
        r = np.array(run, dtype=int)
        ylo = np.minimum(ses[r], 0.75 * ys[r])
        ax.errorbar(
            xs[r], ys[r], yerr=[ylo, ses[r]],
            color=color, marker=marker, markersize=ms, lw=lw, capsize=2.2,
            label=(label if not labeled else None),
        )
        labeled = True

    zeros = ~pos
    if np.any(zeros):
        ax.scatter(
            xs[zeros], np.full(int(np.sum(zeros)), y_floor),
            marker="v", s=26, facecolors="white", edgecolors=color, linewidths=1.15, zorder=5,
        )


def _get_mechanism_block(ent: dict) -> tuple[dict, int]:
    """Return (mechanism_dict, w_mech) supporting both w_mech=3 (updated) and legacy mechanism_w4."""
    if "w_mech" in ent:
        wm = int(ent["w_mech"])
        key = f"mechanism_w{wm}"
        if key in ent and ent[key]:
            return ent[key], wm
    for wm in (3, 4, 2, 1):
        key = f"mechanism_w{wm}"
        if key in ent and ent[key]:
            return ent[key], wm
    return {}, 4


def main():
    base = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent))
    res_dir = base / "results"
    fig_dir = base / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    # Times New Roman typography matching the submitted manuscript (+ STIX math font)
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": [
            "Times New Roman",
            "Times",
            "Nimbus Roman",
            "STIXGeneral",
            "Liberation Serif",
            "DejaVu Serif",
        ],
        "mathtext.fontset": "stix",
        "font.size": 9.5,
        "axes.labelsize": 9.8,
        "legend.fontsize": 7.9,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    def load(name: str):
        p = res_dir / name
        return json.load(p.open()) if p.exists() else None

    e1a = load("exp1a_phase_diagram.json")
    e3a = load("exp3a_haar_large.json")
    e3b = load("exp3b_tn_scaling.json")
    e3b_cuts = load("exp3b_col_sweep_cuts.json")
    e4a = load("exp4a_clifford_highstat.json")
    e4b = load("exp4b_haar_strips_and_cov.json")
    e4c = load("exp4c_exact_cor2.json")

    # Prefer ultra-high-stat upgrades wherever present!
    e5a = load("exp5a_scaling_ultra.json")
    e5b = load("exp5b_cov_ultra.json")
    e5c = load("exp5c_kdecay_ultra.json")
    e6  = load("exp6_haar_192_200q.json")
    e7a = load("exp7a_haar_deep_d8.json")
    e7b_ch  = load("exp7b_channels_256c.json") or load("exp2a_channels.json")
    e7b_s1  = load("exp7b_single_site_512c.json") or load("exp2c_single_site_lemma.json")
    e7b_cov = load("exp7b_haar_cov_128c.json") or (e4b["6x4_d8"]["two_point_cov"] if e4b else None)

    ch_styles = [
        ("depolarizing",         r"Depolarizing ($q=1/2$)",                  NAVY,  "o"),
        ("amp_damping",          r"Amp. damping ($q=1$)",                    RUST,  "s"),
        ("gen_amp_damping_s08",  r"Gen. AD ($q=0.8$)",                       GOLD,  "D"),
        ("tilted_ad_pi3",        r"Tilted AD ($\theta=\pi/3$)",              JADE,  "^"),
        ("pauli_x_p",            r"Pauli $X$ ($\gamma_{\rm eff}=2p$)",       PLUM,  "v"),
        ("z_dephasing",          r"Pure $Z$ dephasing ($\gamma_{\rm eff}=0$)", SLATE, "X"),
    ]

    # =========================================================================
    # FIGURE MAIN: Proposed 4-panel Main Text Figure
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.2))
    fig.subplots_adjust(hspace=0.34, wspace=0.26)

    # (a) Clifford L=32, n=1024, d=8 (1024 circuits) — Theorem 1 / Eq. (14) [SM Eq. (S2)]
    ax = axes[0, 0]
    style_ax(ax, "a", r"Two-term decay $A e^{-c_1 w} + B e^{-c_2 k}$ ($32\times 32$ Clifford, $d=8$)")
    d32 = e4a["L32_d8"]
    ws32 = np.array(d32["windows"])
    for k, col, mk, lbl in [
        (0,  NAVY,  "o", r"$k=0$ (noiseless)"),
        (1,  PLUM,  "s", r"$k=1$ (0.10%)"),
        (2,  GOLD,  "D", r"$k=2$ (0.20%)"),
        (4,  RUST,  "^", r"$k=4$ (0.39%)"),
        (8,  JADE,  "v", r"$k=8$ (0.78%)"),
        (16, SLATE, "x", r"$k=16$ (1.56%)"),
    ]:
        ys = np.array(d32["by_k"][str(k)]["tv_ub_mean"])
        ses = np.array(d32["by_k"][str(k)]["tv_ub_se"])
        plot_with_zero_markers(ax, ws32, ys, ses, col, mk, lbl, y_floor=2.9e-4, zero_thresh=1e-6, lw=1.7)
    ax.set_yscale("log")
    ax.set_ylim(2.4e-4, 1.9)
    ax.set_xlim(0.5, 12.6)
    ax.set_xlabel("Conditioning window width $w$ (rows)")
    ax.set_ylabel(r"TV upper bound $\frac{1}{2}\sum_{i\in T}\Delta_i$")
    ax.legend(loc="lower left", ncol=2, frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA")

    # (b) High-Stat Exact Haar 24x8 (n=192, d=6)
    ax = axes[0, 1]
    h192 = e6["24x8_d6_hi"] if (e6 and "24x8_d6_hi" in e6) else e3a["24x8_d6"]
    style_ax(ax, "b", r"Exact Haar $24\times 8$ ($n=192, d=6, L_y/d=4.0$)")
    ws192 = np.array(h192["windows"])
    for k, col, mk in [
        (0,  NAVY,  "o"),
        (2,  PLUM,  "s"),
        (4,  GOLD,  "D"),
        (8,  RUST,  "^"),
        (16, JADE,  "v"),
        (24, SLATE, "P"),
    ]:
        ys = np.array([h192["by_k"][str(k)]["mean"][str(w)] for w in ws192])
        ses = np.array([h192["by_k"][str(k)]["se"][str(w)] for w in ws192])
        ax.errorbar(ws192, ys, yerr=ses, color=col, marker=mk, markersize=4.8, lw=1.7, capsize=2.2,
                    label=f"$k={k}$ ({100*k/192:.1f}%)")
    ax.set_yscale("log")
    ax.set_ylim(1.6e-3, 0.38)
    ax.set_xlim(0.5, 12.6)
    ax.set_xlabel("Conditioning window width $w$ (rows)")
    ax.set_ylabel(r"Last-row exact $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", ncol=2, frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA")

    # (c) High-Stat 192q Isolated vs Whole 2x2 Blocks STRICTLY in C_i + Inset 512c Eq. (12)/(S17)
    ax = axes[1, 0]
    style_ax(ax, "c", r"Isolated vs. block erasures strictly in $C_i$ ($192$-qubit Haar)")
    mech, w_mech_192 = _get_mechanism_block(h192)
    ms = sorted(int(x) for x in mech.keys())
    for fld, lbl, col, mk, ls in [
        ("whole_2x2",   r"$m$ whole $2\times 2$ blocks in $C_i$ ($4m$ qubits)", NAVY, "o", "-"),
        ("one_per_2x2", r"1 random qubit per block ($m$ qubits)",               RUST, "s", "-"),
        ("random_in_C", r"$m$ random qubits strictly in $C_i$ ($0$ in $B_i$)",  JADE, "^", "--"),
    ]:
        ys = [mech[str(m)][fld]["mean"] for m in ms]
        ses = [mech[str(m)][fld]["se"] for m in ms]
        ax.errorbar(ms, ys, yerr=ses, color=col, marker=mk, ls=ls, markersize=5.0, lw=1.8, capsize=2.4, label=lbl)
    ax.set_yscale("log")
    ymin_c = min(mech[str(m)]["whole_2x2"]["mean"] for m in ms) * 0.77
    ymax_c = max(mech[str(m)]["whole_2x2"]["mean"] for m in ms) * 1.65
    ax.set_ylim(ymin_c, ymax_c)
    ax.set_xlim(-0.3, max(ms) + 0.4)
    ax.set_xlabel(r"Blocks / isolated erasures $m$ (all in $C_i$, none in $B_i$)")
    ax.set_ylabel(rf"Last-row exact $\mathbb{{E}}[\Delta_i]$ ($w={w_mech_192}$)")
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA", fontsize=7.6)

    ins = ax.inset_axes([0.56, 0.62, 0.41, 0.35])
    vals_ins = [1.0, e7b_s1["ratio_single_over_h"], e7b_s1["ratio_block_over_h"]]
    bars = ins.bar([0, 1, 2], vals_ins, color=[SLATE, RUST, NAVY], width=0.58, alpha=0.9)
    ins.set_xticks([0, 1, 2])
    ins.set_xticklabels([r"$\|h\|_1$", "1 site", r"$2\times 2$"], fontsize=7.5)
    ins.set_ylim(0, 1.25)
    ins.set_yticks([0, 0.5, 1.0])
    ins.tick_params(labelsize=7.0, length=2.5)
    ins.spines["top"].set_visible(False)
    ins.spines["right"].set_visible(False)
    ins.set_title(rf"Eq. (12) / (S17) ({e7b_s1['n_circuits']}c)", fontsize=7.6, pad=3)
    for rect, v in zip(bars, vals_ins):
        ins.text(rect.get_x() + rect.get_width() / 2, v + 0.04, f"{v:.2f}", ha="center", va="bottom", fontsize=7.2)

    # (d) 256-circuit Cor. 2 / SM Thm. S2 six-channel collapse + hierarchy inset
    ax = axes[1, 1]
    n_ch = e7b_ch[0]["n_circuits"]
    style_ax(ax, "d", rf"Collapse onto $n\gamma_{{\rm eff}}$ ({n_ch}c, Cor. 2 / Thm. S2)")
    for cname, lbl, col, mk in ch_styles:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 1]
        xs = [r["n_gamma_eff"] for r in rows]
        ys = [r["tv_ret_mean"] for r in rows]
        ses = [r["tv_ret_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, color=col, marker=mk, markersize=5.0, lw=1.4, capsize=2.0, label=lbl, alpha=0.92)
    ax.set_yscale("log")
    ax.set_ylim(0.045, 0.46)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xlabel(r"Effective erasure count $n\,\gamma_{\rm eff}$")
    ax.set_ylabel(r"Retained-site $\mathbb{E}_{U,S}[\mathrm{TV}(p_{U,T}, q_{U,T,w})]$")
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA", fontsize=7.5)

    ins2 = ax.inset_axes([0.55, 0.56, 0.42, 0.39])
    r_w2 = {r["channel"]: r for r in e7b_ch if r["w"] == 2 and abs(r["gamma"] - 0.25) < 1e-6}
    h_vals = [
        r_w2["depolarizing"]["tv_out_mean"],
        r_w2["gen_amp_damping_s08"]["tv_out_mean"],
        r_w2["amp_damping"]["tv_out_mean"],
        r_w2["amp_damping"]["tv_ret_mean"],
    ]
    b2 = ins2.bar([0, 1, 2, 3], h_vals, color=[NAVY, GOLD, RUST, SLATE], width=0.62, alpha=0.9)
    ins2.set_xticks([0, 1, 2, 3])
    ins2.set_xticklabels(["Depol", "GAD", "AD", "Ret."], fontsize=7.0)
    ins2.set_ylim(0, 0.145)
    ins2.set_yticks([0, 0.05, 0.10])
    ins2.tick_params(labelsize=6.8, length=2.5)
    ins2.spines["top"].set_visible(False)
    ins2.spines["right"].set_visible(False)
    ins2.set_title(r"TV hierarchy ($n\gamma=4, w=2$)", fontsize=7.6, pad=3)
    for rect, v in zip(b2, h_vals):
        ins2.text(rect.get_x() + rect.get_width() / 2, v + 0.004, f"{v:.3f}", ha="center", va="bottom", fontsize=6.6)

    fig.savefig(fig_dir / "fig_main_candidate.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE S1: Ultra-High-Stat Clifford Suite up to L = 64 (4,096 qubits!)
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.2))
    fig.subplots_adjust(hspace=0.34, wspace=0.26)

    # (a) Phase transition d_c
    ax = axes[0, 0]
    style_ax(ax, "a", r"Noiseless MIE phase transition ($d_c$, 4-matching Clifford)")
    ds = [2, 3, 4, 5, 6, 7, 8, 10, 12]
    w8_idx = e1a["windows"].index(8)
    for L, col, mk in [(16, NAVY, "o"), (24, JADE, "s"), (32, RUST, "^")]:
        ys = [e1a["data"][f"L{L}_d{d}"]["tv_ub"]["mean"][w8_idx] for d in ds]
        ses = [e1a["data"][f"L{L}_d{d}"]["tv_ub"]["se"][w8_idx] for d in ds]
        ax.errorbar(ds, ys, yerr=ses, color=col, marker=mk, markersize=5.0, lw=1.8, capsize=2.5,
                    label=f"$L={L}$ ($n={L*L}$)")
    ax.axvspan(7.5, 12.4, color="#EEF2F6", alpha=0.8, zorder=0)
    ax.text(9.95, 1.12, "Noiseless hard\nvolume-law phase", ha="center", va="center", fontsize=8.3, color=SLATE)
    ax.axvline(5.0, color=SLATE, ls="--", lw=1.0, alpha=0.8)
    ax.text(5.2, 1.60, r"$d_c \approx 5$", fontsize=8.5, color=SLATE)
    ax.set_xlim(1.6, 12.4)
    ax.set_ylim(-0.04, 1.78)
    ax.set_xlabel("Circuit depth $d$")
    ax.set_ylabel(r"Noiseless ($\gamma=0$) $\frac{1}{2}\sum_i \Delta_i$ at $w=8$")
    ax.legend(loc="center right", bbox_to_anchor=(0.98, 0.45), frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA")

    # (b) Ultra-High-Stat Cross-Size Scaling L=16-64 (n=256-4,096, d=10, w=8)
    ax = axes[0, 1]
    style_ax(ax, "b", r"Cross-size scaling $L=16$–$64$ ($n=256$–$4{,}096, d=10$)")
    Ls = e5a["Ls"]
    ns_arr = np.array([L * L for L in Ls], dtype=float)
    w_idx = 1  # w=8
    for lbl, nice, col, mk, ls in [
        ("gamma=0",      r"$\gamma=0$ (noiseless)",        NAVY,  "o", "-"),
        ("k=1",          r"Fixed $k=1$",                   PLUM,  "s", "--"),
        ("k=2",          r"Fixed $k=2$",                   GOLD,  "D", "--"),
        ("k=4",          r"Fixed $k=4$",                   RUST,  "^", "--"),
        ("bern_1logn",   r"$\gamma = 1.0\,(\log n)/n$",    JADE,  "v", "-"),
        ("bern_1.5logn", r"$\gamma = 1.5\,(\log n)/n$",    TEAL,  "P", "-"),
        ("fixed_1logn",  r"Fixed $k = \lfloor\log n\rceil$ (Cor. 1)", ROSE, "X", "-."),
    ]:
        ys_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["mean"][w_idx] for L in Ls])
        ses_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["se"][w_idx] for L in Ls])
        pos = ys_raw > 0
        if np.any(pos):
            ylo = np.minimum(ses_raw[pos], 0.65 * ys_raw[pos])
            ax.errorbar(ns_arr[pos], ys_raw[pos], yerr=[ylo, ses_raw[pos]], color=col, marker=mk, ls=ls,
                        markersize=4.8, lw=1.7, capsize=2.0, label=nice)
    n_ref = np.array([300.0, 3800.0])
    ax.plot(n_ref, 0.46 * (n_ref ** -0.5), color=JADE, ls=":", lw=1.2, alpha=0.75)
    ax.text(1750, 0.015, r"$\propto n^{-1/2}$", fontsize=8.3, color=JADE)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xticks([256, 512, 1024, 2048, 4096])
    ax.set_xticklabels(["256", "512", "1024", "2048", "4096"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_ylim(5.0e-4, 7.6)
    ax.set_xlim(220, 4800)
    ax.set_xlabel("System size $n = L^2$ (qubits)")
    ax.set_ylabel(r"TV upper bound $\frac{1}{2}\sum_i \Delta_i$ ($w=8$)")
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, 0.99), ncol=2, frameon=True,
              facecolor="white", framealpha=0.95, edgecolor="#E0E4EA", fontsize=7.3)

    # (c) Ultra-High-Stat Exponential k-decay up to L=64
    ax = axes[1, 0]
    style_ax(ax, "c", r"Universal $2^{-k}$ decay up to $L=64$ ($n=4{,}096$, 1024–2048c)")
    for tag, col, mk, lbl in [
        ("L32_d8",  NAVY, "o", r"$L=32$ ($n=1024, d=8$)"),
        ("L48_d10", JADE, "s", r"$L=48$ ($n=2304, d=10$)"),
        ("L64_d10", RUST, "^", r"$L=64$ ($n=4096, d=10$)"),
    ]:
        ent = e5c["data"][tag]
        ks = np.array([k for k in e5c["k_list"] if k <= 10], dtype=float)
        ys = np.array([ent["by_k"][str(int(k))]["mean"] for k in ks])
        ses = np.array([ent["by_k"][str(int(k))]["se"] for k in ks])
        pos = ys > 0
        y0 = ys[0]
        yn, sn = ys[pos] / y0, ses[pos] / y0
        ylo = np.minimum(sn, 0.7 * yn)
        _, ck, r2 = fit_exp(ks[pos], yn)
        ax.errorbar(ks[pos], yn, yerr=[ylo, sn], color=col, marker=mk, markersize=5.0, lw=1.7, capsize=2.2,
                    label=f"{lbl}: $c_k={ck:.2f}$ ($R^2={r2:.3f}$)")
    k_ref = np.linspace(0, 10.2, 50)
    ax.plot(k_ref, 2.0 ** (-k_ref), color=SLATE, ls=":", lw=1.3, label=r"Reference $2^{-k}$ ($c_k=\ln 2\approx 0.69$)")
    ax.set_yscale("log")
    ax.set_ylim(4e-4, 1.6)
    ax.set_xlim(-0.3, 10.5)
    ax.set_xlabel("Number of erased qubits $k = |S|$")
    ax.set_ylabel(r"Normalized $\mathbb{E}[\Delta_i(k)] / \mathbb{E}[\Delta_i(0)]$ ($w=8$)")
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA", fontsize=7.5)

    # (d) Ultra-High-Stat (2048 circuits!) Two-Point Covariance Eq. (9) / SM Eq. (S8) on L=32, d=10
    ax = axes[1, 1]
    style_ax(ax, "d", r"Two-point covariance Eq. (9) / (S8) ($L=32, d=10$, 2048c)")
    cov10 = e5b["depths"]["d10"]
    Rs = np.array(e5b["R_list"])
    for k, col, mk in [(0, NAVY, "o"), (1, PLUM, "s"), (2, GOLD, "D"), (4, RUST, "^"), (8, JADE, "v")]:
        ys = np.array(cov10["mean"][f"k={k}"])
        ses = np.array(cov10["se"][f"k={k}"])
        plot_with_zero_markers(ax, Rs, ys, ses, col, mk, f"$k={k}$", y_floor=4.8e-4, zero_thresh=0.0, lw=1.6)
    zero_h = ax.scatter([], [], marker="v", s=24, facecolors="white", edgecolors=JADE, linewidths=1.15)
    ax.set_yscale("log")
    ax.set_ylim(3.6e-4, 0.56)
    ax.set_xlim(0, 25.5)
    ax.set_xlabel("Vertical endpoint separation $R$ (rows)")
    ax.set_ylabel(r"Exact $\mathbb{E}_{U,x_F}|c_{ij}(F)|$")
    leg_h, leg_l = ax.get_legend_handles_labels()
    leg_h.append(zero_h)
    leg_l.append(r"$0$ hits ($<1/2048$)")
    ax.legend(leg_h, leg_l, loc="upper center", bbox_to_anchor=(0.50, 0.99), ncol=3, frameon=True,
              facecolor="white", framealpha=0.95, edgecolor="#E0E4EA", fontsize=7.4, columnspacing=0.9, handlelength=1.4)

    fig.savefig(fig_dir / "fig_s1_clifford.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE S2: Deep d=8 Haar (48q & 64q) + Wide 200q Haar + Bulk TN Cut (SM Eq. (S5))
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.2))
    fig.subplots_adjust(hspace=0.34, wspace=0.29)

    # (a) Exact Deep d=8 True Haar 16x4 (n=64)
    ax = axes[0, 0]
    h64 = e7a["16x4_d8"]
    is_v2_7a = (h64.get("schema_version") == 2)
    style_ax(ax, "a", r"Exact deep $d=8$ Haar $16\times 4$ ($n=64, L_y/d=2.0$)")
    ws64 = np.array(h64["windows"])
    for k, col, mk in [(0, NAVY, "o"), (1, PLUM, "s"), (2, GOLD, "D"), (4, RUST, "^"), (6, JADE, "v"), (8, SLATE, "P")]:
        ys = np.array([h64["by_k"][str(k)]["mean"][str(w)] for w in ws64])
        ses = np.array([h64["by_k"][str(k)]["se"][str(w)] for w in ws64])
        ax.errorbar(ws64, ys, yerr=ses, color=col, marker=mk, markersize=5.0, lw=1.7, capsize=2.2,
                    label=f"$k={k}$ ({100*k/64:.1f}%)")
    ax.set_yscale("log")
    ax.set_ylim(1.0e-2, 0.50)
    ax.set_xlim(1.5, 10.6)
    ax.set_xlabel("Conditioning window width $w$ (rows)")
    ax.set_ylabel(r"Last-row exact $\mathbb{E}[\Delta_i]$" if is_v2_7a else r"Interior site $(15,1)$ exact $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", ncol=2, frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA")

    # (b) Deep d=8 k-decay across 7x4 (28q), 12x4 (48q), 16x4 (64q)
    ax = axes[0, 1]
    style_ax(ax, "b", r"Exponential $k$-decay in deep $d=8$ Haar ($n=28$–$64$)")
    ent74 = e4b["7x4_d8"]
    ks74 = np.array([k for k in ent74["k_list"] if k <= 8], dtype=float)
    ys74 = np.array([ent74["by_k"][str(int(k))]["last_delta_mean"]["3"] for k in ks74])
    ses74 = np.array([ent74["by_k"][str(int(k))]["last_delta_se"]["3"] for k in ks74])
    _, ck74, r74 = fit_exp(ks74, ys74)
    ax.errorbar(ks74, ys74, yerr=ses74, color=PLUM, marker="P", ls="--", ms=5.2, lw=1.7, capsize=2.2,
                label=rf"$7\times 4$ ($n=28, w=3$): $c_k={ck74:.2f}$ ($R^2={r74:.3f}$)")
    for tag, w_s, col, mk, lbl in [
        ("12x4_d8", "6", NAVY, "o", r"$12\times 4$ ($n=48, w=6$)"),
        ("16x4_d8", "6", RUST, "s", r"$16\times 4$ ($n=64, w=6$)"),
        ("16x4_d8", "8", JADE, "^", r"$16\times 4$ ($n=64, w=8$)"),
    ]:
        ent = e7a[tag]
        ks = np.array(ent["k_list"], dtype=float)
        ys = np.array([ent["by_k"][str(int(k))]["mean"][w_s] for k in ks])
        ses = np.array([ent["by_k"][str(int(k))]["se"][w_s] for k in ks])
        _, ck, r2 = fit_exp(ks, ys)
        ax.errorbar(ks, ys, yerr=ses, color=col, marker=mk, ms=5.0, lw=1.7, capsize=2.2,
                    label=f"{lbl}: $c_k={ck:.2f}$ ($R^2={r2:.3f}$)")
    ax.set_yscale("log")
    ax.set_ylim(1.2e-2, 0.52)
    ax.set_xlim(-0.4, 8.5)
    ax.set_xlabel("Number of erased qubits $k = |S|$")
    ax.set_ylabel(r"Last-row exact $\mathbb{E}[\Delta_i]$" if is_v2_7a else r"Exact $\mathbb{E}[\Delta_i]$ (row avg $7\times 4$; site $c=1$ for $12,16\times 4$)")
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA", fontsize=7.3)

    # (c) Width Broadening & L_x-Independence in Exact d=6 Haar: L_x = 6, 8, 10 (up to 20x10 = 200q!)
    ax = axes[1, 0]
    style_ax(ax, "c", r"Exact $d=6$ Haar up to $20\times 10$ ($n=200$, $L_x=6,8,10$)")
    for ent, tag_lbl, col, mk, ls in [
        (e3a["16x6_d6"], r"$16\times 6$ ($n=96, L_x=6$)",   NAVY, "o", "-"),
        (e3a["16x8_d6"], r"$16\times 8$ ($n=128, L_x=8$)",  GOLD, "D", "--"),
        (e3a["24x6_d6"], r"$24\times 6$ ($n=144, L_x=6$)",  JADE, "s", "-"),
        (h192,           r"$24\times 8$ ($n=192, L_x=8$)",  RUST, "^", "--"),
        (e6["20x10_d6"], r"$20\times 10$ ($n=200, L_x=10$)", PLUM, "P", "-"),
    ]:
        ks = np.array(ent["k_list"], dtype=float)
        ys = np.array([ent["by_k"][str(int(k))]["mean"]["4"] for k in ks])
        ses = np.array([ent["by_k"][str(int(k))]["se"]["4"] for k in ks])
        _, ck, _ = fit_exp(ks, ys)
        ax.errorbar(ks, ys, yerr=ses, color=col, marker=mk, ls=ls, ms=4.8, lw=1.7, capsize=2.0,
                    label=f"{tag_lbl}: $c_k={ck:.2f}$")
    ax.set_yscale("log")
    ax.set_ylim(2.0e-2, 0.28)
    ax.set_xlim(-0.8, 25.0)
    ax.set_xlabel("Number of erased qubits $k = |S|$")
    ax.set_ylabel(r"Last-row exact $\mathbb{E}[\Delta_i]$ ($w=4$)")
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#E0E4EA", fontsize=7.3)

    # (d) Exact Interior-Bulk Strip Column-Sweep Cut Width & True Per-Site V100 Time (SM Eq. (S5))
    ax = axes[1, 1]
    style_ax(ax, "d", r"Interior-bulk strip cut & V100 site time (SM Eq. (S5))")
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_color(JADE)
    ax2.spines["right"].set_linewidth(0.85)
    ax2.tick_params(axis="y", colors=JADE, labelsize=8.8)

    # Left axis: exact worst-case interior bulk column-sweep cut (double-layer binary legs, log2 chi)
    cut_key = "bulk_cut_bits" if (e3b_cuts and "bulk_cut_bits" in e3b_cuts[0]) else "col_sweep_cut"
    for (depth, w, col, mk, lbl) in [
        (4, 1, NAVY,  "o", r"Bulk cut $d=4, w=1,2$"),
        (6, 1, GOLD,  "D", r"Bulk cut $d=6, w=1$"),
        (6, 2, PLUM,  "v", r"Bulk cut $d=6, w=2$"),
        (8, 1, SLATE, "s", r"Bulk cut $d=8, w=1,2$"),
    ]:
        pts = [r for r in e3b_cuts if r["depth"] == depth and r["w"] == w]
        ax.plot([r["L"] for r in pts], [r[cut_key] for r in pts], color=col, marker=mk,
                markersize=4.8, lw=1.8, label=lbl)

    # Right axis: true per-site GPU time = 2 scalar contractions (prefer interior_bulk if present)
    has_bulk_timing = any(r.get("row_regime") == "interior_bulk" for r in e3b)
    timing_regime_lbl = "bulk" if has_bulk_timing else "last row"
    timing_specs = (
        [
            (4, 2, JADE, "X", rf"V100 ms/site ($d=4, w=2$, {timing_regime_lbl})"),
            (4, 3, ROSE, "P", rf"V100 ms/site ($d=4, w=3$, {timing_regime_lbl})"),
        ]
        if has_bulk_timing
        else [
            (4, 2, JADE, "X", rf"V100 ms/site ($d=4, w=2$, {timing_regime_lbl})"),
            (6, 2, ROSE, "P", rf"V100 ms/site ($d=6, w=2$, {timing_regime_lbl})"),
        ]
    )
    for (depth, w, col, mk, lbl) in timing_specs:
        if has_bulk_timing:
            pts_t = [r for r in e3b if r.get("row_regime") == "interior_bulk" and r["depth"] == depth and r["w"] == w and r.get("site_gpu_time_ms") is not None]
            ys_t = [r["site_gpu_time_ms"] for r in pts_t]
        else:
            pts_t = [r for r in e3b if r["depth"] == depth and r["w"] == w and r.get("gpu_time_ms") is not None]
            # Legacy exp3b_tn_scaling.json stores single-contraction gpu_time_ms; sampling 1 site requires 2 contractions!
            ys_t = [r.get("site_gpu_time_ms", 2.0 * r["gpu_time_ms"]) for r in pts_t]
        ax2.plot([r["L"] for r in pts_t], ys_t, color=col, ls=":", marker=mk,
                 markersize=5.5, lw=1.8, label=lbl)
    ax.set_ylim(18, 92)
    ax2.set_ylim(0, 114)
    ax.set_xlim(5.3, 20.8)
    ax.set_xlabel(r"Square lattice side $L$ ($n = L^2$ up to $400$)")
    ax.set_ylabel(r"Exact bulk column-sweep cut (binary legs, $\log_2\chi$)")
    ax2.set_ylabel("V100 GPU time / site (ms, 2 contractions)", color=JADE)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", bbox_to_anchor=(0.01, 0.99), ncol=2,
              fontsize=6.9, frameon=True, facecolor="white", framealpha=0.94, edgecolor="#E0E4EA")

    fig.savefig(fig_dir / "fig_s2_haar_deep_wide_tn.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE S3: High-Stat Mechanisms (Haar Eq. (9)/(S8), Eq. (12)/(S17)) & Cor. 2 / Cor. 3
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.2))
    fig.subplots_adjust(hspace=0.34, wspace=0.26)

    # (a) 128-circuit Exact Haar Two-Point Covariance Eq. (9) / SM Eq. (S8)
    ax = axes[0, 0]
    style_ax(ax, "a", r"Exact Haar covariance Eq. (9) / (S8) ($6\times 4, d=8$, 128c)")
    Rs_h = [1, 2, 3, 4, 5]
    for k, col, mk in [(0, NAVY, "o"), (1, PLUM, "s"), (2, GOLD, "D"), (4, RUST, "^"), (8, JADE, "v")]:
        ys = [e7b_cov[f"R={R}|k={k}"]["mean"] for R in Rs_h]
        ses = [e7b_cov[f"R={R}|k={k}"]["se"] for R in Rs_h]
        ax.errorbar(Rs_h, ys, yerr=ses, color=col, marker=mk, markersize=5.0, lw=1.7, capsize=2.2, label=f"$k={k}$")
    ax.set_yscale("log")
    ax.set_ylim(0.022, 0.31)
    ax.set_xlim(0.7, 5.3)
    ax.set_xticks(Rs_h)
    ax.set_xlabel("Vertical endpoint separation $R$ (rows)")
    ax.set_ylabel(r"Exact Haar $\mathbb{E}_{U,x_F}|c_{ij}(F)|$")
    ax.legend(loc="lower left", ncol=2, frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA")

    # (b) 512-circuit Exact Single-Site Comparison Lemma Eq. (12) / SM Eq. (S17)
    ax = axes[0, 1]
    style_ax(ax, "b", rf"Single-site lemma Eq. (12) / (S17) ($4\times 5$ Haar, {e7b_s1['n_circuits']}c)")
    labels_c = [
        "No erasure\n" + r"$\mathbb{E}\|h\|_1$",
        "1 random qubit\n" + r"$\mathbb{E}\|T_{\{J\}} h\|_1$",
        "2 qubits in $V$\n" + r"$\mathbb{E}\|T_{\{j_1,j_2\}} h\|_1$",
        "Full $2\\times 2$ block\n" + r"$\mathbb{E}\|T_V h\|_1$",
    ]
    means_c = [e7b_s1["E_norm_h"], e7b_s1["E_norm_single"], e7b_s1["E_norm_2_in_V"], e7b_s1["E_norm_TV_full_block"]]
    ses_c = [e7b_s1["E_norm_h_se"], e7b_s1["E_norm_single_se"], e7b_s1.get("E_norm_2_in_V_se", e7b_s1["E_norm_single_se"]), e7b_s1["E_norm_TV_se"]]
    bars = ax.bar(range(4), means_c, yerr=ses_c, color=[SLATE, RUST, GOLD, NAVY], width=0.55, capsize=4, alpha=0.92, edgecolor="#222222", lw=0.6)
    for i, (rect, m) in enumerate(zip(bars, means_c)):
        ratio = m / means_c[0]
        ax.text(rect.get_x() + rect.get_width() / 2, m + ses_c[i] + 0.012,
                f"{m:.4f}\n({100*ratio:.1f}%)", ha="center", va="bottom", fontsize=8.0)
    ax.annotate(
        f"1 isolated qubit captures {100*e7b_s1['fraction_of_block_cancellation_captured_by_1_site']:.1f}%\nof full 4-qubit block cancellation",
        xy=(1.28, means_c[1] + 0.052), xytext=(1.68, 0.445),
        fontsize=7.9, color=RUST,
        bbox=dict(boxstyle="round,pad=0.3", facecolor="#FFF6F2", edgecolor=RUST, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=RUST, lw=1.0),
    )
    ax.set_xticks(range(4))
    ax.set_xticklabels(labels_c, fontsize=8.1)
    ax.set_ylim(0, 0.53)
    ax.set_ylabel(rf"Signed residual $\ell_1$-norm ({e7b_s1['n_circuits']} Haar circuits)")

    # (c) 256-circuit Cor. 2 / SM Thm. S2 Output TV Hierarchy
    ax = axes[1, 0]
    style_ax(ax, "c", rf"TV hierarchy $\mathrm{{TV}}_{{\rm depol}} < \mathrm{{TV}}_{{\rm GAD}} < \mathrm{{TV}}_{{\rm AD}} \leq \mathrm{{TV}}_{{\rm ret}}$ ({n_ch}c, Cor. 2)")
    for cname, field, lbl, col, mk, ls in [
        ("z_dephasing",          "tv_out_mean", r"Pure $Z$ dephasing ($\gamma_{\rm eff}=0$)", JADE,  "X", ":"),
        ("amp_damping",          "tv_ret_mean", r"Retained bound $\mathbb{E}_{U,S}[\mathrm{TV}]$ (Thm. S1)", SLATE, "o", "--"),
        ("amp_damping",          "tv_out_mean", r"Amplitude damping output ($q=1$)",          RUST,  "s", "-"),
        ("gen_amp_damping_s08",  "tv_out_mean", r"Generalized AD output ($q=0.8$)",           GOLD,  "D", "-"),
        ("depolarizing",         "tv_out_mean", r"Depolarizing / Pauli-$X$ output ($q=1/2$)", NAVY,  "^", "-"),
    ]:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 2]
        xs = [16.0 * r["gamma"] for r in rows]
        ys = [r[field] for r in rows]
        ax.plot(xs, ys, color=col, marker=mk, ls=ls, markersize=5.0, lw=1.8, label=lbl)
    ax.set_yscale("log")
    ax.set_ylim(0.008, 0.45)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xlabel(r"Nominal erasure count $n\gamma$")
    ax.set_ylabel(rf"Mean TV ($4\times 4, d=8, w=2$, {n_ch} circuits)")
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor="#E0E4EA", fontsize=7.4)

    # (d) Zero-Shot-Noise Cor. 3 / SM Prop. S1 Global Non-Factorizing Observables (w=2)
    ax = axes[1, 1]
    style_ax(ax, "d", r"Cor. 3 / Prop. S1: global observables ($w=2$)")
    for cname, fld, lbl, col, mk, ls in [
        ("amp_damping",  "tv_mean",        r"$2\,\mathrm{TV}$ bound (AD, $w=2$)",                        SLATE, "o", "--"),
        ("amp_damping",  "bias_pair_mean", r"$|\Delta\langle f_{\rm pair}\rangle|$ (Amp. damping)",      RUST,  "D", "-"),
        ("amp_damping",  "bias_mag_mean",  r"$|\Delta\langle f_{\rm mag}\rangle|$ (Amp. damping)",       GOLD,  "s", "-"),
        ("depolarizing", "bias_mag_mean",  r"$|\Delta\langle f_{\rm mag}\rangle|$ (Depolarizing)",       NAVY,  "^", "-"),
        ("depolarizing", "bias_pair_mean", r"$|\Delta\langle f_{\rm pair}\rangle|$ (Depolarizing)",      JADE,  "v", "-"),
    ]:
        rows = [r for r in e4c if r["channel"] == cname and r["w"] == 2]
        xs = [r["ng"] for r in rows]
        ys = [2.0 * r[fld] if fld == "tv_mean" else r[fld] for r in rows]
        ax.plot(xs, ys, color=col, marker=mk, ls=ls, markersize=5.0, lw=1.8, label=lbl)
    r_ad8 = [r for r in e4c if r["channel"] == "amp_damping" and r["w"] == 2 and abs(r["ng"] - 8.0) < 1e-6][0]
    rel_max = max(
        r_ad8["bias_pair_mean"] / max(1e-12, r_ad8["abs_mu_pair_mean"]),
        r_ad8["bias_mag_mean"] / max(1e-12, r_ad8["abs_mu_mag_mean"]),
    )
    ax.text(
        4.0, 0.28,
        rf"AD at $n\gamma=8$: $|\mu_{{\rm pair}}|={r_ad8['abs_mu_pair_mean']:.2f}$," + "\n"
        + rf"$|\mu_{{\rm mag}}|={r_ad8['abs_mu_mag_mean']:.2f}$ (rel. err $<{100*rel_max:.2f}\%$)",
        fontsize=7.6, color="#222222",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#F6F8FA", edgecolor="#CBD2D9", lw=0.7),
    )
    ax.set_yscale("log")
    ax.set_ylim(4e-5, 1.35)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xlabel(r"Expected erasures $n\gamma$")
    ax.set_ylabel("Exact estimation bias (zero shot noise)")
    ax.legend(loc="center left", bbox_to_anchor=(0.015, 0.58), frameon=True, facecolor="white", framealpha=0.95, edgecolor="#E0E4EA", fontsize=7.2)

    fig.savefig(fig_dir / "fig_s3_mechanisms_cor2.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print(f"Generated all 4 figures (Times New Roman / STIX) in {fig_dir}")


if __name__ == "__main__":
    main()
