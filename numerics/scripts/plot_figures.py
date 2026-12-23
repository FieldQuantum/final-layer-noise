"""Generate publication-quality 300-DPI Supplemental Material figures matching the
visual style, typography, terminology, and formula conventions of the live Overleaf
manuscript (`main_12_21.tex`, Fig. 3):

  - Typography : Times New Roman (serif) + STIX math, bold sans-serif panel letters (a-d),
                 centered title + subtle gray subtitle matching main-text Fig. 3.
  - Axes style : Full closed thin black box, inward major/minor ticks on all 4 sides,
                 ultra-light major grid (#EAEAEA), delicate lines (lw=1.15), small filled
                 and open (white-filled) markers, frameless clean legends.
  - Palette    : Sampled directly from main-text Fig. 3:
                 Blue (#086CC8), Orange (#E87010), Plum (#A44088), Teal (#00886C),
                 Slate (#5C6672), Navy (#1E477A).
  - Formulas   : Bit convention of Overleaf `main_12_21.tex` (Main Text / Methods):
                 * Eq. (3)  : Delta_i = E|p_U(1_i|x_{B_i},x_{C_i}) - p_U(1_i|x_{B_i})|,
                              TV(Q_{U,S}, p_{U,T}) <= sum_{i in T} Delta_i
                 * Eq. (12) : E_{U,z}|Cov(x_i, x_j | z)| for bits x_i, x_j in {0, 1}
                 * Eqs. (13)-(15) : h(b,y) = p_U(1_i,b,y) - p_U(1_i|b) p_U(b,y), ||h||_1 = Delta_i
                 * Eq. (17) / Theorem 1, Corollaries 1-3, SM Eq. (S5)

Outputs in `numerics/figures/`:
  1. fig_s1_overview.png               -- Two-term decay (Clifford & 192q Haar), isolated vs. block
                                          losses in C_i + Eq. (15) inset, and Cor. 2 channel collapse
  2. fig_s2_clifford_scaling.png       -- Clifford depth transition, L=16-64 (4,096q) scaling,
                                          universal 2^{-k} decay, and Eq. (12) covariance
  3. fig_s3_haar_deep_wide_tn.png      -- Exact deep d=8 Haar (48-64q), wide d=6 Haar (up to 200q),
                                          and interior-bulk strip cut & V100 per-site runtime
  4. fig_s4_mechanisms_observables.png -- Exact Haar Eq. (12) covariance, Eqs. (13)-(15) single-loss
                                          comparison, Cor. 2 TV hierarchy, and Cor. 3 f_pair / O_maj
"""
from __future__ import annotations

import json
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

# Exact color palette sampled from main-text Fig. 3 (Zuchongzhi 3.0 & Sycamore)
BLUE   = "#086CC8"  # Hardware blue
ORANGE = "#E87010"  # Gate+idle+readout orange
PLUM   = "#A44088"  # Weak-readout magenta-plum
TEAL   = "#00886C"  # Patch emerald-teal
SLATE  = "#5C6672"  # Neutral cool slate
NAVY   = "#1E477A"  # Deep steel navy
GOLD   = "#C48A10"  # Muted ochre (auxiliary)

PANEL_FONT = {"family": "sans-serif", "weight": "bold", "size": 11.5, "color": "#111111"}


def style_ax(ax, panel: str, title: str, subtitle: str = "", log_y: bool = False, log_x: bool = False):
    """Apply main-text Fig. 3 axis styling: closed thin box, inward ticks on all 4 sides,
    whisper-light major grid, bold sans-serif panel label, centered title + gray subtitle."""
    for sp in ("top", "right", "bottom", "left"):
        ax.spines[sp].set_visible(True)
        ax.spines[sp].set_color("#1A1A1A")
        ax.spines[sp].set_linewidth(0.85)
    ax.tick_params(
        axis="both", which="major", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=4.0, width=0.8, labelsize=8.8, pad=4.0, colors="#1A1A1A",
    )
    ax.tick_params(
        axis="both", which="minor", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=2.2, width=0.6, colors="#1A1A1A",
    )
    if log_y:
        ax.set_yscale("log")
    if log_x:
        ax.set_xscale("log")
    ax.minorticks_on()
    ax.grid(True, which="major", color="#EAEAEA", linewidth=0.55, linestyle="-", zorder=0)
    ax.set_axisbelow(True)

    # Panel letter (bold sans-serif) + centered Times New Roman title & gray subtitle
    if subtitle:
        ax.text(-0.015, 1.135, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.50, 1.135, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=10.0, fontweight="normal", color="#111111")
        ax.text(0.50, 1.038, subtitle, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=8.5, color="#555555")
    else:
        ax.text(-0.015, 1.045, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.50, 1.045, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=10.0, fontweight="normal", color="#111111")


def style_inset(ins, title: str):
    """Apply clean closed-box Fig. 3 styling to inset axes."""
    for sp in ("top", "right", "bottom", "left"):
        ins.spines[sp].set_visible(True)
        ins.spines[sp].set_color("#333333")
        ins.spines[sp].set_linewidth(0.7)
    ins.tick_params(axis="both", which="major", direction="in", top=False, right=False,
                    length=2.6, width=0.65, labelsize=7.2, pad=2.5, colors="#1A1A1A")
    ins.set_facecolor("white")
    ins.set_title(title, fontsize=7.8, color="#222222", pad=3.5)


def eb_kwargs(color: str, marker: str, hollow: bool = False, ls: str = "-", ms: float = 4.2, lw: float = 1.15):
    """Consistent delicate Fig. 3 errorbar styling with filled / white-filled marker alternation."""
    return dict(
        color=color,
        marker=marker,
        markersize=ms,
        markerfacecolor=("white" if hollow else color),
        markeredgecolor=color,
        markeredgewidth=1.0,
        linestyle=ls,
        linewidth=lw,
        elinewidth=0.85,
        capsize=2.2,
        capthick=0.85,
    )


def fit_exp(xs, ys):
    """Log-linear fit y ~ A * exp(-c * x), returning (A, c, R^2)."""
    xs = np.asarray(xs, dtype=float)
    ys = np.asarray(ys, dtype=float)
    mask = ys > 0
    x, y = xs[mask], np.log(ys[mask])
    slope, intercept = np.polyfit(x, y, 1)
    y_pred = slope * x + intercept
    ss_res = float(np.sum((y - y_pred) ** 2))
    ss_tot = float(np.sum((y - np.mean(y)) ** 2))
    r2 = 1.0 - ss_res / max(1e-30, ss_tot)
    return float(np.exp(intercept)), float(-slope), float(r2)


def plot_with_zero_markers(
    ax,
    xs: np.ndarray,
    ys: np.ndarray,
    ses: np.ndarray,
    color: str,
    marker: str,
    hollow: bool,
    label: str,
    y_floor: float,
    zero_thresh: float = 1e-12,
    lw: float = 1.15,
    ms: float = 4.2,
):
    """Plot contiguous positive segments without bridging across exact zeros;
    mark zero-hit observations with hollow downward-pointing triangles at `y_floor`."""
    pos = ys > zero_thresh
    runs: list[list[int]] = []
    cur: list[int] = []
    for i in range(len(xs)):
        if pos[i]:
            cur.append(i)
        else:
            if cur:
                runs.append(cur)
                cur = []
    if cur:
        runs.append(cur)

    labeled = False
    kw = eb_kwargs(color, marker, hollow=hollow, lw=lw, ms=ms)
    for run in runs:
        r = np.array(run, dtype=int)
        ylo = np.minimum(ses[r], 0.75 * ys[r])
        ax.errorbar(xs[r], ys[r], yerr=[ylo, ses[r]], label=(label if not labeled else None), **kw)
        labeled = True

    zeros = ~pos
    if np.any(zeros):
        ax.scatter(
            xs[zeros], np.full(int(np.sum(zeros)), y_floor),
            marker="v", s=22, facecolors="white", edgecolors=color, linewidths=1.0, zorder=5,
        )


def _get_mechanism_block(ent: dict) -> tuple[dict, int]:
    if "w_mech" in ent:
        wm = int(ent["w_mech"])
        key = f"mechanism_w{wm}"
        if key in ent and ent[key]:
            return ent[key], wm
    for wm in (3, 4, 2, 1):
        key = f"mechanism_w{wm}"
        if key in ent and ent[key]:
            return ent[key], wm
    return {}, 3


def main():
    base = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent))
    res_dir = base / "results"
    fig_dir = base / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    # Exact Times New Roman + STIX typography matching main-text Fig. 3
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
        "font.sans-serif": ["Arial", "Helvetica Neue", "DejaVu Sans", "Helvetica"],
        "mathtext.fontset": "stix",
        "font.size": 9.2,
        "axes.labelsize": 9.5,
        "legend.fontsize": 7.8,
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
    e5a = load("exp5a_scaling_ultra.json")
    e5b = load("exp5b_cov_ultra.json")
    e5c = load("exp5c_kdecay_ultra.json")
    e6  = load("exp6_haar_192_200q.json")
    e7a = load("exp7a_haar_deep_d8.json")
    e7b_ch  = load("exp7b_channels_256c.json") or load("exp2a_channels.json")
    e7b_s1  = load("exp7b_single_site_512c.json") or load("exp2c_single_site_lemma.json")
    e7b_cov = load("exp7b_haar_cov_128c.json") or (e4b["6x4_d8"]["two_point_cov"] if e4b else None)

    ch_styles = [
        ("depolarizing",         r"Depolarization ($q = 1/2$)",               BLUE,   "o", False),
        ("amp_damping",          r"Amplitude damping ($q = 1$)",              ORANGE, "s", True),
        ("gen_amp_damping_s08",  r"Generalized AD ($q = 0.8$)",               PLUM,   "D", False),
        ("tilted_ad_pi3",        r"Tilted AD ($\theta = \pi/3$)",             TEAL,   "^", True),
        ("pauli_x_p",            r"Bit flip ($\gamma_{\rm eff} = 2p$)",       NAVY,   "v", False),
        ("z_dephasing",          r"Pure $Z$ dephasing ($\gamma_{\rm eff}=0$)", SLATE,  "X", False),
    ]

    leg_clean = dict(frameon=True, facecolor="white", framealpha=0.88, edgecolor="none", handlelength=1.8)

    # =========================================================================
    # FIGURE S1: Overview (Two-Term Decay, Isolated vs. Block Losses, Cor. 2)
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(10.5, 8.0))
    fig.subplots_adjust(hspace=0.44, wspace=0.25)

    # (a) 32x32 Clifford d=8 — Theorem 1 & Eq. (17)
    ax = axes[0, 0]
    style_ax(ax, "a", "Two-term decay on 2D Clifford circuits",
             r"$32\times 32$ lattice ($n = 1{,}024$), $d = 8$, Theorem 1 & Eq. (17)", log_y=True)
    d32 = e4a["L32_d8"]
    ws32 = np.array(d32["windows"])
    for k, col, mk, hol, lbl in [
        (0,  BLUE,   "o", False, r"$k = 0$ (noiseless)"),
        (1,  ORANGE, "s", True,  r"$k = 1$ (0.10%)"),
        (2,  PLUM,   "D", False, r"$k = 2$ (0.20%)"),
        (4,  TEAL,   "^", True,  r"$k = 4$ (0.39%)"),
        (8,  NAVY,   "v", False, r"$k = 8$ (0.78%)"),
        (16, SLATE,  "P", True,  r"$k = 16$ (1.56%)"),
    ]:
        ys = np.array(d32["by_k"][str(k)]["tv_ub_mean"])
        ses = np.array(d32["by_k"][str(k)]["tv_ub_se"])
        plot_with_zero_markers(ax, ws32, ys, ses, col, mk, hol, lbl, y_floor=2.9e-4, zero_thresh=1e-6)
    ax.set_ylim(2.3e-4, 1.8)
    ax.set_xlim(0.5, 12.6)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_xlabel("Window width $w$ (rows)")
    ax.set_ylabel(r"TV upper bound $\sum_{i\in T}\Delta_i$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.9, **leg_clean)

    # (b) Exact Haar 24x8 (n=192, d=6) — Eq. (3)
    ax = axes[0, 1]
    h192 = e6["24x8_d6_hi"] if (e6 and "24x8_d6_hi" in e6) else e3a["24x8_d6"]
    style_ax(ax, "b", "Exact Haar-random circuits",
             r"$24\times 8$ lattice ($n = 192$), $d = 6$, Eq. (3)", log_y=True)
    ws192 = np.array(h192["windows"])
    for k, col, mk, hol in [
        (0,  BLUE,   "o", False),
        (2,  ORANGE, "s", True),
        (4,  PLUM,   "D", False),
        (8,  TEAL,   "^", True),
        (16, NAVY,   "v", False),
        (24, SLATE,  "P", True),
    ]:
        ys = np.array([h192["by_k"][str(k)]["mean"][str(w)] for w in ws192])
        ses = np.array([h192["by_k"][str(k)]["se"][str(w)] for w in ws192])
        ax.errorbar(ws192, ys, yerr=ses, label=f"$k = {k}$ ({100*k/192:.1f}%)",
                    **eb_kwargs(col, mk, hollow=hol))
    ax.set_ylim(8.0e-4, 0.20)
    ax.set_xlim(0.5, 12.6)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_xlabel("Window width $w$ (rows)")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.9, **leg_clean)

    # (c) Isolated vs. block losses strictly in C_i (192q Haar) + Eq. (15) inset
    ax = axes[1, 0]
    mech, w_mech_192 = _get_mechanism_block(h192)
    style_ax(ax, "c", r"Isolated vs. block losses in $C_i$",
             rf"$24\times 8$ Haar ($n = 192$, $d = 6$, $w = {w_mech_192}$), none in $B_i$", log_y=True)
    ms = sorted(int(x) for x in mech.keys())
    for fld, lbl, col, mk, hol, ls in [
        ("whole_2x2",   r"$m$ unread $2\times 2$ blocks ($4m$ qubits)", BLUE,   "o", False, "-"),
        ("one_per_2x2", r"1 random qubit per block ($m$ qubits)",       ORANGE, "s", True,  "-"),
        ("random_in_C", r"$m$ random qubits in $C_i$",                  TEAL,   "^", False, "--"),
    ]:
        ys = [mech[str(m)][fld]["mean"] for m in ms]
        ses = [mech[str(m)][fld]["se"] for m in ms]
        ax.errorbar(ms, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ymin_c = min(mech[str(m)]["whole_2x2"]["mean"] for m in ms) * 0.78
    ymax_c = max(mech[str(m)]["whole_2x2"]["mean"] for m in ms) * 1.62
    ax.set_ylim(ymin_c, ymax_c)
    ax.set_xlim(-0.35, max(ms) + 0.45)
    ax.set_xticks(ms)
    ax.set_xlabel(r"Unread blocks or isolated losses $m$ in $C_i$")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", fontsize=7.6, **leg_clean)

    ins = ax.inset_axes([0.56, 0.57, 0.40, 0.32])
    style_inset(ins, rf"Eq. (15) ({e7b_s1['n_circuits']} circuits)")
    vals_ins = [1.0, e7b_s1["ratio_single_over_h"], e7b_s1["ratio_block_over_h"]]
    bars = ins.bar([0, 1, 2], vals_ins, color=[SLATE, ORANGE, BLUE], width=0.52,
                   alpha=0.88, edgecolor="#222222", linewidth=0.6)
    ins.set_xticks([0, 1, 2])
    ins.set_xticklabels([r"$\|h\|_1$", "1 qubit", r"$2\times 2$"], fontsize=7.4)
    ins.set_ylim(0, 1.24)
    ins.set_yticks([0, 0.5, 1.0])
    for rect, v in zip(bars, vals_ins):
        ins.text(rect.get_x() + rect.get_width() / 2, v + 0.04, f"{v:.2f}",
                 ha="center", va="bottom", fontsize=7.1, color="#1A1A1A")

    # (d) Six-channel collapse onto n * gamma_eff (Cor. 2) + output TV hierarchy inset
    ax = axes[1, 1]
    n_ch = e7b_ch[0]["n_circuits"]
    style_ax(ax, "d", "Collapse onto effective replacement rate",
             rf"$4\times 4$ Haar ($d = 8$, $w = 1$, {n_ch} circuits), Corollary 2", log_y=True)
    for cname, lbl, col, mk, hol in ch_styles:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 1]
        xs = [r["n_gamma_eff"] for r in rows]
        ys = [r["tv_ret_mean"] for r in rows]
        ses = [r["tv_ret_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, lw=1.05))
    ax.set_ylim(0.046, 0.48)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean effective replacements $n\,\gamma_{\rm eff}$")
    ax.set_ylabel(r"Retained-site $\mathbb{E}_{U,S}[\mathrm{TV}(Q_{U,S}, p_{U,T})]$")
    ax.legend(loc="lower left", fontsize=7.4, **leg_clean)

    ins2 = ax.inset_axes([0.54, 0.55, 0.42, 0.34])
    style_inset(ins2, r"Output TV ($n\gamma = 4, w = 2$)")
    r_w2 = {r["channel"]: r for r in e7b_ch if r["w"] == 2 and abs(r["gamma"] - 0.25) < 1e-6}
    h_vals = [
        r_w2["depolarizing"]["tv_out_mean"],
        r_w2["gen_amp_damping_s08"]["tv_out_mean"],
        r_w2["amp_damping"]["tv_out_mean"],
        r_w2["amp_damping"]["tv_ret_mean"],
    ]
    b2 = ins2.bar([0, 1, 2, 3], h_vals, color=[BLUE, PLUM, ORANGE, SLATE], width=0.56,
                  alpha=0.88, edgecolor="#222222", linewidth=0.6)
    ins2.set_xticks([0, 1, 2, 3])
    ins2.set_xticklabels(["Depol", "GAD", "AD", "Ret."], fontsize=7.0)
    ins2.set_ylim(0, 0.145)
    ins2.set_yticks([0, 0.05, 0.10])
    for rect, v in zip(b2, h_vals):
        ins2.text(rect.get_x() + rect.get_width() / 2, v + 0.004, f"{v:.3f}",
                  ha="center", va="bottom", fontsize=6.6, color="#1A1A1A")

    fig.savefig(fig_dir / "fig_s1_overview.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE S2: Large-Scale Clifford Scaling up to L = 64 (4,096 qubits)
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(10.5, 8.0))
    fig.subplots_adjust(hspace=0.44, wspace=0.25)

    # (a) Noiseless depth transition d_c
    ax = axes[0, 0]
    style_ax(ax, "a", "Noiseless depth transition",
             r"4-matching Clifford ($\gamma = 0$, $w = 8$)")
    ds = [2, 3, 4, 5, 6, 7, 8, 10, 12]
    w8_idx = e1a["windows"].index(8)
    for L, col, mk, hol in [(16, BLUE, "o", False), (24, TEAL, "s", True), (32, ORANGE, "^", False)]:
        ys = [e1a["data"][f"L{L}_d{d}"]["tv_ub"]["mean"][w8_idx] for d in ds]
        ses = [e1a["data"][f"L{L}_d{d}"]["tv_ub"]["se"][w8_idx] for d in ds]
        ax.errorbar(ds, ys, yerr=ses, label=f"$L = {L}$ ($n = {L*L}$)",
                    **eb_kwargs(col, mk, hollow=hol))
    ax.axvspan(7.5, 12.4, color="#F2F4F7", alpha=0.9, zorder=0)
    ax.text(9.95, 1.24, "Volume-law\nhard phase", ha="center", va="center", fontsize=8.3, color="#555555")
    ax.axvline(5.0, color="#777777", ls="--", lw=0.85, alpha=0.85)
    ax.text(5.22, 1.58, r"$d_c \approx 5$", fontsize=8.5, color="#444444")
    ax.set_xlim(1.6, 12.4)
    ax.set_ylim(-0.04, 1.78)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_xlabel("Circuit depth $d$")
    ax.set_ylabel(r"TV upper bound $\sum_{i\in T}\Delta_i$")
    ax.legend(loc="center right", bbox_to_anchor=(0.98, 0.44), **leg_clean)

    # (b) Cross-size scaling L=16-64 (n=256-4,096)
    ax = axes[0, 1]
    style_ax(ax, "b", r"System-size scaling up to $4{,}096$ qubits",
             r"$L = 16$–$64$, $d = 10$, $w = 8$, Theorem 1 & Corollary 1", log_y=True, log_x=True)
    Ls = e5a["Ls"]
    ns_arr = np.array([L * L for L in Ls], dtype=float)
    w_idx = 1  # w=8
    for lbl, nice, col, mk, hol, ls in [
        ("gamma=0",      r"$\gamma = 0$ (noiseless)",               BLUE,   "o", False, "-"),
        ("k=1",          r"Fixed $k = 1$",                          PLUM,   "s", True,  "--"),
        ("k=2",          r"Fixed $k = 2$",                          GOLD,   "D", False, "--"),
        ("k=4",          r"Fixed $k = 4$",                          ORANGE, "^", True,  "--"),
        ("bern_1logn",   r"$\gamma = 1.0\,(\log n)/n$",             TEAL,   "v", False, "-"),
        ("bern_1.5logn", r"$\gamma = 1.5\,(\log n)/n$",             NAVY,   "P", True,  "-"),
        ("fixed_1logn",  r"Fixed $k = \lfloor\log n\rceil$ (Cor. 1)", SLATE, "X", False, "-."),
    ]:
        ys_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["mean"][w_idx] for L in Ls])
        ses_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["se"][w_idx] for L in Ls])
        pos = ys_raw > 0
        if np.any(pos):
            ylo = np.minimum(ses_raw[pos], 0.65 * ys_raw[pos])
            ax.errorbar(ns_arr[pos], ys_raw[pos], yerr=[ylo, ses_raw[pos]], label=nice,
                        **eb_kwargs(col, mk, hollow=hol, ls=ls))
    n_ref = np.array([300.0, 3800.0])
    ax.plot(n_ref, 0.46 * (n_ref ** -0.5), color=TEAL, ls=":", lw=1.0, alpha=0.8)
    ax.text(1750, 0.0155, r"$\propto n^{-1/2}$", fontsize=8.3, color=TEAL)
    ax.set_xticks([256, 512, 1024, 2048, 4096])
    ax.set_xticklabels(["256", "512", "1024", "2048", "4096"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_ylim(5.0e-4, 8.5)
    ax.set_xlim(220, 4800)
    ax.set_xlabel(r"System size $n = L^2$")
    ax.set_ylabel(r"TV upper bound $\sum_{i\in T}\Delta_i$")
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, 0.99), ncol=2,
              fontsize=7.3, columnspacing=0.8, **leg_clean)

    # (c) Universal 2^{-k} decay up to L=64
    ax = axes[1, 0]
    style_ax(ax, "c", r"Universal $2^{-k}$ decay with missing outcomes",
             r"Clifford up to $L = 64$ ($w = 8$, 1,024–2,048 circuits)", log_y=True)
    for tag, col, mk, hol, lbl in [
        ("L32_d8",  BLUE,   "o", False, r"$L = 32$ ($d = 8$)"),
        ("L48_d10", TEAL,   "s", True,  r"$L = 48$ ($d = 10$)"),
        ("L64_d10", ORANGE, "^", False, r"$L = 64$ ($d = 10$)"),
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
        ax.errorbar(ks[pos], yn, yerr=[ylo, sn],
                    label=f"{lbl}: $c_k = {ck:.2f}$ ($R^2 = {r2:.3f}$)",
                    **eb_kwargs(col, mk, hollow=hol))
    k_ref = np.linspace(0, 10.2, 50)
    ax.plot(k_ref, 2.0 ** (-k_ref), color=SLATE, ls=":", lw=1.1,
            label=r"Reference $2^{-k}$ ($c_k = \ln 2 \approx 0.69$)")
    ax.set_ylim(4e-4, 1.65)
    ax.set_xlim(-0.35, 10.5)
    ax.set_xticks([0, 2, 4, 6, 8, 10])
    ax.set_xlabel("Missing outcomes $k = |S|$")
    ax.set_ylabel(r"Normalized $\mathbb{E}[\Delta_i(k)] / \mathbb{E}[\Delta_i(0)]$")
    ax.legend(loc="lower left", fontsize=7.5, **leg_clean)

    # (d) Two-point conditional covariance Eq. (12) (L=32, d=10, 2048 circuits)
    ax = axes[1, 1]
    style_ax(ax, "d", "Two-point conditional covariance",
             r"$32\times 32$ Clifford ($d = 10$, 2,048 circuits), Eq. (12)", log_y=True)
    cov10 = e5b["depths"]["d10"]
    Rs = np.array(e5b["R_list"])
    for k, col, mk, hol in [
        (0, BLUE,   "o", False),
        (1, ORANGE, "s", True),
        (2, PLUM,   "D", False),
        (4, TEAL,   "^", True),
        (8, NAVY,   "v", False),
    ]:
        ys = np.array(cov10["mean"][f"k={k}"])
        ses = np.array(cov10["se"][f"k={k}"])
        plot_with_zero_markers(ax, Rs, ys, ses, col, mk, hol, f"$k = {k}$", y_floor=6.2e-5, zero_thresh=0.0)
    zero_h = ax.scatter([], [], marker="v", s=22, facecolors="white", edgecolors=NAVY, linewidths=1.0)
    ax.set_ylim(4.5e-5, 0.145)
    ax.set_xlim(0, 25.5)
    ax.set_xticks([0, 5, 10, 15, 20, 25])
    ax.set_xlabel("Endpoint separation $R$ (rows)")
    ax.set_ylabel(r"Mean $|\mathrm{Cov}(x_i, x_j \mid z)|$")
    leg_h, leg_l = ax.get_legend_handles_labels()
    leg_h.append(zero_h)
    leg_l.append(r"$0$ hits ($< 1.2\times 10^{-4}$)")
    ax.legend(leg_h, leg_l, loc="upper center", bbox_to_anchor=(0.50, 0.99), ncol=3,
              fontsize=7.3, columnspacing=0.8, **leg_clean)

    fig.savefig(fig_dir / "fig_s2_clifford_scaling.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE S3: Deep d=8 & Wide d=6 Exact Haar + Bulk Strip Cut & V100 Timing
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(10.5, 8.0))
    fig.subplots_adjust(hspace=0.44, wspace=0.27)

    # (a) Exact Deep d=8 Haar 16x4 (n=64)
    ax = axes[0, 0]
    h64 = e7a["16x4_d8"]
    style_ax(ax, "a", r"Deep $d = 8$ Haar circuits ($64$ qubits)",
             rf"$16\times 4$ lattice ($L_y/d = 2.0$, {h64['n_circuits']} circuits), Eq. (3)", log_y=True)
    ws64 = np.array(h64["windows"])
    for k, col, mk, hol in [
        (0, BLUE,   "o", False),
        (1, ORANGE, "s", True),
        (2, PLUM,   "D", False),
        (4, TEAL,   "^", True),
        (6, NAVY,   "v", False),
        (8, SLATE,  "P", True),
    ]:
        ys = np.array([h64["by_k"][str(k)]["mean"][str(w)] for w in ws64])
        ses = np.array([h64["by_k"][str(k)]["se"][str(w)] for w in ws64])
        ax.errorbar(ws64, ys, yerr=ses, label=f"$k = {k}$ ({100*k/64:.1f}%)",
                    **eb_kwargs(col, mk, hollow=hol))
    ax.set_ylim(5.5e-3, 0.24)
    ax.set_xlim(1.5, 10.6)
    ax.set_xticks(ws64)
    ax.set_xlabel("Window width $w$ (rows)")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.9, **leg_clean)

    # (b) Exponential k-decay in deep d=8 Haar (n=28-64)
    ax = axes[0, 1]
    style_ax(ax, "b", r"Exponential decay in deep $d = 8$ Haar",
             r"$n = 28$–$64$ qubits, independent full-lattice masks", log_y=True)
    ks7 = np.array([0, 1, 2, 4, 8])
    ys7 = np.array([e4b["7x4_d8"]["by_k"][str(k)]["last_delta_mean"]["3"] for k in ks7])
    se7 = np.array([e4b["7x4_d8"]["by_k"][str(k)]["last_delta_se"]["3"] for k in ks7])
    _, ck7, r27 = fit_exp(ks7, ys7)
    ax.errorbar(ks7, ys7, yerr=se7,
                label=rf"$7\times 4$ ($w = 3$): $c_k = {ck7:.2f}$ ($R^2 = {r27:.3f}$)",
                **eb_kwargs(PLUM, "D", hollow=True, ls="--"))
    for tag, w_ref, col, mk, hol, lbl in [
        ("12x4_d8", "6", BLUE,   "o", False, r"$12\times 4$ ($w = 6$)"),
        ("16x4_d8", "6", ORANGE, "s", True,  r"$16\times 4$ ($w = 6$)"),
        ("16x4_d8", "8", TEAL,   "^", False, r"$16\times 4$ ($w = 8$)"),
    ]:
        ent = e7a[tag]
        ks = np.array(ent["k_list"])
        ys = np.array([ent["by_k"][str(k)]["mean"][w_ref] for k in ks])
        ses = np.array([ent["by_k"][str(k)]["se"][w_ref] for k in ks])
        _, ck, r2 = fit_exp(ks, ys)
        ax.errorbar(ks, ys, yerr=ses, label=f"{lbl}: $c_k = {ck:.2f}$ ($R^2 = {r2:.3f}$)",
                    **eb_kwargs(col, mk, hollow=hol))
    ax.set_ylim(5.5e-3, 0.24)
    ax.set_xlim(-0.4, 8.5)
    ax.set_xticks([0, 1, 2, 4, 6, 8])
    ax.set_xlabel("Missing outcomes $k = |S|$")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", fontsize=7.5, **leg_clean)

    # (c) Exact d=6 Haar strips up to 20x10 (n=200)
    ax = axes[1, 0]
    style_ax(ax, "c", r"Wide $d = 6$ Haar strips up to $200$ qubits",
             r"$L_x = 6, 8, 10$ ($w = 4$), exact transfer contraction", log_y=True)
    for src, tag, col, mk, hol, ls, lbl in [
        (e3a, "16x6_d6",    BLUE,   "o", False, "-",  r"$16\times 6$ ($n = 96$)"),
        (e3a, "16x8_d6",    ORANGE, "s", True,  "--", r"$16\times 8$ ($n = 128$)"),
        (e3a, "24x6_d6",    TEAL,   "^", False, "-",  r"$24\times 6$ ($n = 144$)"),
        (e6,  "24x8_d6_hi", NAVY,   "v", True,  "--", r"$24\times 8$ ($n = 192$)"),
        (e6,  "20x10_d6",   PLUM,   "D", False, "-",  r"$20\times 10$ ($n = 200$)"),
    ]:
        ent = src[tag]
        ks = np.array(ent["k_list"])
        ys = np.array([ent["by_k"][str(k)]["mean"]["4"] for k in ks])
        ses = np.array([ent["by_k"][str(k)]["se"]["4"] for k in ks])
        _, ck, _ = fit_exp(ks, ys)
        ax.errorbar(ks, ys, yerr=ses, label=f"{lbl}: $c_k = {ck:.2f}$",
                    **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(9.5e-3, 0.145)
    ax.set_xlim(-0.8, 25.2)
    ax.set_xticks([0, 5, 10, 15, 20, 25])
    ax.set_xlabel("Missing outcomes $k = |S|$")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$ ($w = 4$)")
    ax.legend(loc="upper right", fontsize=7.4, **leg_clean)

    # (d) Interior-bulk column-sweep strip cut & V100 per-site time (SM Eq. (S5))
    ax = axes[1, 1]
    style_ax(ax, "d", "Interior-bulk strip cut & V100 contraction time",
             r"$L\times L$ open lattice ($n \leq 400$), SM Eq. (S5)")
    ax.tick_params(axis="y", which="both", right=False)
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.spines["left"].set_visible(False)
    ax2.spines["bottom"].set_visible(False)
    ax2.spines["right"].set_color(TEAL)
    ax2.spines["right"].set_linewidth(0.85)
    ax2.tick_params(axis="y", which="major", direction="in", colors=TEAL, length=4.0, width=0.8, labelsize=8.8)
    ax2.tick_params(axis="y", which="minor", direction="in", colors=TEAL, length=2.2, width=0.6)
    ax2.minorticks_on()

    cut_key = "bulk_cut_bits" if (e3b_cuts and "bulk_cut_bits" in e3b_cuts[0]) else "col_sweep_cut"
    for (depth, w, col, mk, hol, lbl) in [
        (4, 1, BLUE,   "o", False, r"Bulk cut ($d = 4, w = 1,2$)"),
        (6, 1, ORANGE, "s", True,  r"Bulk cut ($d = 6, w = 1$)"),
        (6, 2, PLUM,   "D", False, r"Bulk cut ($d = 6, w = 2$)"),
        (8, 1, SLATE,  "^", False, r"Bulk cut ($d = 8, w = 1,2$)"),
    ]:
        pts = [r for r in e3b_cuts if r["depth"] == depth and r["w"] == w]
        ax.plot([r["L"] for r in pts], [r[cut_key] for r in pts],
                color=col, marker=mk, markersize=4.2,
                markerfacecolor=("white" if hol else col), markeredgecolor=col, markeredgewidth=1.0,
                lw=1.2, label=lbl)

    for (depth, w, col, mk, hol, lbl) in [
        (4, 2, TEAL, "X", False, r"V100 ms/site ($d = 4, w = 2$, bulk)"),
        (4, 3, NAVY, "P", True,  r"V100 ms/site ($d = 4, w = 3$, bulk)"),
    ]:
        pts_t = [r for r in e3b if r.get("row_regime") == "interior_bulk"
                 and r["depth"] == depth and r["w"] == w and r.get("site_gpu_time_ms") is not None]
        ys_t = [r["site_gpu_time_ms"] for r in pts_t]
        ax2.plot([r["L"] for r in pts_t], ys_t,
                 color=col, ls=":", marker=mk, markersize=4.8,
                 markerfacecolor=("white" if hol else col), markeredgecolor=col, markeredgewidth=1.0,
                 lw=1.25, label=lbl)

    ax.set_ylim(18, 92)
    ax2.set_ylim(0, 114)
    ax.set_xlim(5.2, 20.8)
    ax.set_xticks([6, 8, 10, 12, 14, 16, 18, 20])
    ax.set_xlabel(r"Lattice side $L$ ($n = L^2$)")
    ax.set_ylabel(r"Bulk column-sweep cut (binary legs, $\log_2\chi$)")
    ax2.set_ylabel("V100 time / site (ms, 2 contractions)", color=TEAL)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", bbox_to_anchor=(0.01, 0.99), ncol=2,
              fontsize=6.9, columnspacing=0.8, **leg_clean)

    fig.savefig(fig_dir / "fig_s3_haar_deep_wide_tn.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIGURE S4: Haar Mechanisms, Readout TV Hierarchy & Global Observables
    # =========================================================================
    fig, axes = plt.subplots(2, 2, figsize=(10.5, 8.0))
    fig.subplots_adjust(hspace=0.44, wspace=0.25)

    # (a) Exact Haar Two-Point Covariance Eq. (12) (6x4, d=8, 128 circuits)
    ax = axes[0, 0]
    style_ax(ax, "a", "Exact Haar two-point covariance",
             r"$6\times 4$ lattice ($d = 8$, 128 circuits), Eq. (12)", log_y=True)
    Rs_h = [1, 2, 3, 4, 5]
    for k, col, mk, hol in [
        (0, BLUE,   "o", False),
        (1, ORANGE, "s", True),
        (2, PLUM,   "D", False),
        (4, TEAL,   "^", True),
        (8, NAVY,   "v", False),
    ]:
        ys = [e7b_cov[f"R={R}|k={k}"]["mean"] for R in Rs_h]
        ses = [e7b_cov[f"R={R}|k={k}"]["se"] for R in Rs_h]
        ax.errorbar(Rs_h, ys, yerr=ses, label=f"$k = {k}$", **eb_kwargs(col, mk, hollow=hol))
    ax.set_ylim(5.5e-3, 0.082)
    ax.set_xlim(0.7, 5.3)
    ax.set_xticks(Rs_h)
    ax.set_xlabel("Endpoint separation $R$ (rows)")
    ax.set_ylabel(r"Mean $|\mathrm{Cov}(x_i, x_j \mid z)|$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.9, **leg_clean)

    # (b) Single-Qubit Loss Comparison Eqs. (13)-(15) (4x5 Haar, 512 circuits)
    ax = axes[0, 1]
    style_ax(ax, "b", "Single-qubit loss comparison",
             rf"$4\times 5$ Haar ($d = 6$, {e7b_s1['n_circuits']} circuits), Eqs. (13)–(15)")
    labels_c = [
        "No loss\n" + r"$\mathbb{E}\|h\|_1$",
        "1 random qubit\n" + r"$\mathbb{E}\|T_{\{J\}} h\|_1$",
        "2 qubits in $V$\n" + r"$\mathbb{E}\|T_{\{j_1,j_2\}} h\|_1$",
        "Unread $2\\times 2$ block\n" + r"$\mathbb{E}\|T_V h\|_1$",
    ]
    means_c = [e7b_s1["E_norm_h"], e7b_s1["E_norm_single"], e7b_s1["E_norm_2_in_V"], e7b_s1["E_norm_TV_full_block"]]
    ses_c = [e7b_s1["E_norm_h_se"], e7b_s1["E_norm_single_se"],
             e7b_s1.get("E_norm_2_in_V_se", e7b_s1["E_norm_single_se"]), e7b_s1["E_norm_TV_se"]]
    bars = ax.bar(
        range(4), means_c, yerr=ses_c,
        color=[SLATE, ORANGE, PLUM, BLUE], width=0.52, alpha=0.88,
        edgecolor="#1A1A1A", linewidth=0.75,
        error_kw=dict(elinewidth=0.9, capsize=3.0, capthick=0.9, ecolor="#1A1A1A"),
    )
    for i, (rect, m) in enumerate(zip(bars, means_c)):
        ratio = m / means_c[0]
        ax.text(rect.get_x() + rect.get_width() / 2, m + ses_c[i] + 0.006,
                f"{m:.4f}\n({100*ratio:.1f}%)", ha="center", va="bottom", fontsize=7.9, color="#1A1A1A")
    ax.annotate(
        f"1 isolated loss captures {100*e7b_s1['fraction_of_block_cancellation_captured_by_1_site']:.1f}%\nof full 4-qubit block reduction",
        xy=(1.28, means_c[1] + 0.026), xytext=(1.70, 0.223),
        fontsize=7.8, color="#8A3F00",
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#FFF8F1", edgecolor=ORANGE, lw=0.8),
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=0.95),
    )
    ax.set_xticks(range(4))
    ax.set_xticklabels(labels_c, fontsize=8.0)
    ax.tick_params(axis="x", which="both", top=False, bottom=True)
    ax.xaxis.set_minor_locator(plt.NullLocator())
    ax.set_ylim(0, 0.268)
    ax.set_ylabel(r"Weighted shift norm $\mathbb{E}\|T_E h\|_1$")

    # (c) Cor. 2 Output TV Hierarchy (256 circuits)
    ax = axes[1, 0]
    style_ax(ax, "c", "Readout output TV hierarchy",
             rf"$4\times 4$ Haar ($d = 8$, $w = 2$, {n_ch} circuits), Corollary 2", log_y=True)
    for cname, field, lbl, col, mk, hol, ls in [
        ("z_dephasing",         "tv_out", r"Pure $Z$ dephasing ($\gamma_{\rm eff} = 0$)",          TEAL,   "X", False, ":"),
        ("amp_damping",         "tv_ret", r"Retained bound $\mathbb{E}_{U,S}[\mathrm{TV}(Q_{U,S},p_{U,T})]$", SLATE, "o", False, "--"),
        ("amp_damping",         "tv_out", r"Amplitude damping ($q = 1$)",                          ORANGE, "s", True,  "-"),
        ("gen_amp_damping_s08", "tv_out", r"Generalized AD ($q = 0.8$)",                           PLUM,   "D", False, "-"),
        ("depolarizing",        "tv_out", r"Depolarization / bit flip ($q = 1/2$)",                BLUE,   "^", False, "-"),
    ]:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 2]
        xs = [16.0 * r["gamma"] for r in rows]
        ys = [r[f"{field}_mean"] for r in rows]
        ses = [r[f"{field}_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(8.2e-3, 0.42)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean replacements $n\gamma$")
    ax.set_ylabel("Mean TV distance")
    ax.legend(loc="lower left", fontsize=7.3, **leg_clean)

    # (d) Cor. 3 Global Product-Basis Observables (f_pair & O_maj)
    ax = axes[1, 1]
    style_ax(ax, "d", "Global product-basis observables",
             r"$4\times 4$ Haar ($d = 8$, $w = 2$, 64 circuits), Corollary 3", log_y=True)
    ad2 = [r for r in e4c if r["channel"] == "amp_damping" and r["w"] == 2]
    dp2 = [r for r in e4c if r["channel"] == "depolarizing" and r["w"] == 2]
    ngs = [r["ng"] for r in ad2]
    ax.errorbar(ngs, [2.0 * r["tv_mean"] for r in ad2], yerr=[2.0 * r["tv_se"] for r in ad2],
                label=r"$2\,\mathrm{TV}$ bound (AD, $w = 2$)", **eb_kwargs(SLATE, "o", hollow=False, ls="--"))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in ad2], yerr=[r["bias_pair_se"] for r in ad2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (Amplitude damping)", **eb_kwargs(ORANGE, "s", hollow=True))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in ad2], yerr=[r["bias_mag_se"] for r in ad2],
                label=r"$|\Delta\langle O_{\rm maj}\rangle|$ (Amplitude damping)", **eb_kwargs(PLUM, "D", hollow=False))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in dp2], yerr=[r["bias_mag_se"] for r in dp2],
                label=r"$|\Delta\langle O_{\rm maj}\rangle|$ (Depolarization)", **eb_kwargs(BLUE, "^", hollow=False))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in dp2], yerr=[r["bias_pair_se"] for r in dp2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (Depolarization)", **eb_kwargs(TEAL, "v", hollow=True))
    ad_ng8 = next(r for r in ad2 if abs(r["ng"] - 8.0) < 1e-6)
    rel_pair = 100.0 * ad_ng8["bias_pair_mean"] / max(1e-12, ad_ng8["abs_mu_pair_mean"])
    rel_mag = 100.0 * ad_ng8["bias_mag_mean"] / max(1e-12, ad_ng8["abs_mu_mag_mean"])
    rel_max = max(rel_pair, rel_mag)
    ax.text(
        5.35, 0.31,
        f"AD at $n\\gamma = 8$: $|\\mu_{{\\rm pair}}| = {ad_ng8['abs_mu_pair_mean']:.2f}$,\n"
        f"$|\\mu_{{\\rm maj}}| = {ad_ng8['abs_mu_mag_mean']:.2f}$ (rel. bias $< {rel_max + 0.01:.2f}\\%$)",
        ha="center", va="center", fontsize=7.6, color="#222222",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#F7F8FA", edgecolor="#CCCCCC", lw=0.7),
    )
    ax.set_ylim(4.5e-5, 1.45)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean replacements $n\gamma$")
    ax.set_ylabel("Exact estimation bias (zero shot noise)")
    ax.legend(loc="center left", bbox_to_anchor=(0.02, 0.54), fontsize=7.3, **leg_clean)

    fig.savefig(fig_dir / "fig_s4_mechanisms_observables.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print("Generated all 4 SM figures (Fig. 3 style: Times New Roman + STIX) in", fig_dir)


if __name__ == "__main__":
    main()
