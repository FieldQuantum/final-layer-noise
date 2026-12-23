"""Generate three focused, non-redundant 1x3 Supplemental Material figures matching the
visual design, typography, terminology, and bit-convention formulas of main-text Fig. 3
and `main_12_21.tex` / `SM.tex`.

  - Layout     : Three crisp 1x3 horizontal strips (11.4 x 3.65 in, 300 DPI), zero insets,
                 zero duplicated panels (cutting 16 redundant panels down to 9 essential ones).
  - Visual DNA : Closed thin black box (0.85 pt), inward major/minor ticks on all 4 sides,
                 whisper-light major grid (#EAEAEA), Fig. 3 palette (#086CC8, #E87010, #A44088,
                 #00886C, #1E477A, #5C6672), delicate lines (1.15 pt), alternating filled and
                 white-filled markers, bold sans-serif panel letters (a-c), Times New Roman
                 centered title + gray subtitle, STIX math font, frameless clean legends.
  - Formulas   : Binary-bit convention of main-text Methods (`main_12_21.tex`):
                 * Eq. (3) & Eq. (17) : Delta_i = E|p_U(1_i|x_{B_i},x_{C_i}) - p_U(1_i|x_{B_i})|,
                                        TV(Q_{U,S}, p_{U,T}) <= sum_{i in T} Delta_i
                 * Eq. (12)           : E_{U,z}|Cov(x_i, x_j | z)| for bits x_i, x_j in {0, 1}
                 * Eqs. (13)-(15)     : h(b,y) = p_U(1_i,b,y) - p_U(1_i|b) p_U(b,y), ||h||_1 = Delta_i

Outputs in `numerics/figures/`:
  1. fig_s9_decay_scaling.png   -- Two-term decay, threshold scaling to 4,096q, & exact deep/wide Haar
  2. fig_s10_mechanisms.png     -- Exact Haar covariance Eq. (12), C_i-only losses, & Eq. (15) comparison
  3. fig_s11_applications.png   -- Six-channel collapse onto n*gamma_eff, TV hierarchy, & Cor. 3 observables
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
BLUE   = "#086CC8"
ORANGE = "#E87010"
PLUM   = "#A44088"
TEAL   = "#00886C"
NAVY   = "#1E477A"
SLATE  = "#5C6672"
GOLD   = "#C48A10"

PANEL_FONT = {"family": "sans-serif", "weight": "bold", "size": 11.2, "color": "#111111"}


def style_ax(ax, panel: str, title: str, subtitle: str = "", log_y: bool = False, log_x: bool = False):
    """Apply main-text Fig. 3 axis styling."""
    for sp in ("top", "right", "bottom", "left"):
        ax.spines[sp].set_visible(True)
        ax.spines[sp].set_color("#1A1A1A")
        ax.spines[sp].set_linewidth(0.85)
    ax.tick_params(
        axis="both", which="major", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=3.8, width=0.8, labelsize=8.6, pad=3.8, colors="#1A1A1A",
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
        ax.text(-0.02, 1.135, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.51, 1.135, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=9.8, fontweight="normal", color="#111111")
        ax.text(0.51, 1.036, subtitle, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=8.3, color="#555555")
    else:
        ax.text(-0.02, 1.045, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.51, 1.045, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=9.8, fontweight="normal", color="#111111")


def eb_kwargs(color: str, marker: str, hollow: bool = False, ls: str = "-", ms: float = 4.0, lw: float = 1.15):
    return dict(
        color=color,
        marker=marker,
        markersize=ms,
        markerfacecolor=("white" if hollow else color),
        markeredgecolor=color,
        markeredgewidth=1.0,
        linestyle=ls,
        linewidth=lw,
        elinewidth=0.82,
        capsize=2.1,
        capthick=0.82,
    )


def fit_exp(xs, ys):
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
):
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
    kw = eb_kwargs(color, marker, hollow=hollow)
    for run in runs:
        r = np.array(run, dtype=int)
        ylo = np.minimum(ses[r], 0.75 * ys[r])
        ax.errorbar(xs[r], ys[r], yerr=[ylo, ses[r]], label=(label if not labeled else None), **kw)
        labeled = True

    zeros = ~pos
    if np.any(zeros):
        ax.scatter(
            xs[zeros], np.full(int(np.sum(zeros)), y_floor),
            marker="v", s=20, facecolors="white", edgecolors=color, linewidths=1.0, zorder=5,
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
        "font.size": 9.0,
        "axes.labelsize": 9.3,
        "legend.fontsize": 7.4,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    def load(name: str):
        p = res_dir / name
        return json.load(p.open()) if p.exists() else None

    e4a = load("exp4a_clifford_highstat.json")
    e4c = load("exp4c_exact_cor2.json")
    e5a = load("exp5a_scaling_ultra.json")
    e6  = load("exp6_haar_192_200q.json")
    e7a = load("exp7a_haar_deep_d8.json")
    e7b_ch  = load("exp7b_channels_256c.json")
    e7b_s1  = load("exp7b_single_site_512c.json")
    e7b_cov = load("exp7b_haar_cov_128c.json")

    leg_clean = dict(frameon=True, facecolor="white", framealpha=0.88, edgecolor="none", handlelength=1.6)

    # =========================================================================
    # FIG. S9 (1x3): Two-term decay, scaling threshold to 4,096q, & exact Haar
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65))
    fig.subplots_adjust(wspace=0.28, top=0.80, bottom=0.17, left=0.07, right=0.985)

    # (a) 32x32 Clifford d=8 two-term decay
    ax = axes[0]
    style_ax(ax, "a", "Two-term decay (Clifford)",
             r"$32\times 32$ ($n = 1{,}024$), $d = 8$, Eq. (17)", log_y=True)
    d32 = e4a["L32_d8"]
    ws32 = np.array(d32["windows"])
    for k, col, mk, hol, lbl in [
        (0,  BLUE,   "o", False, r"$k = 0$"),
        (1,  ORANGE, "s", True,  r"$k = 1$ (0.10%)"),
        (2,  PLUM,   "D", False, r"$k = 2$ (0.20%)"),
        (4,  TEAL,   "^", True,  r"$k = 4$ (0.39%)"),
        (8,  NAVY,   "v", False, r"$k = 8$ (0.78%)"),
        (16, SLATE,  "P", True,  r"$k = 16$ (1.56%)"),
    ]:
        ys = np.array(d32["by_k"][str(k)]["tv_ub_mean"])
        ses = np.array(d32["by_k"][str(k)]["tv_ub_se"])
        plot_with_zero_markers(ax, ws32, ys, ses, col, mk, hol, lbl, y_floor=2.9e-4, zero_thresh=1e-6)
    ax.set_ylim(2.2e-4, 1.8)
    ax.set_xlim(0.5, 12.6)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_xlabel("Window width $w$ (rows)")
    ax.set_ylabel(r"TV upper bound $\sum_{i\in T}\Delta_i$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.65, fontsize=7.0, **leg_clean)

    # (b) Cross-size scaling L=16-64 (4,096q): constant k vs log(n)/n
    ax = axes[1]
    style_ax(ax, "b", r"Threshold scaling to $4{,}096$ qubits",
             r"Clifford $L = 16$–$64$, $d = 10$, $w = 8$", log_y=True, log_x=True)
    Ls = e5a["Ls"]
    ns_arr = np.array([L * L for L in Ls], dtype=float)
    w_idx = 1  # w=8
    for lbl, nice, col, mk, hol, ls in [
        ("gamma=0",      r"$\gamma = 0$",               BLUE,   "o", False, "-"),
        ("k=1",          r"Fixed $k = 1$",              ORANGE, "s", True,  "--"),
        ("k=4",          r"Fixed $k = 4$",              PLUM,   "D", False, "--"),
        ("bern_1logn",   r"$\gamma = (\log n)/n$",      TEAL,   "^", True,  "-"),
        ("bern_1.5logn", r"$\gamma = 1.5\,(\log n)/n$", NAVY,   "v", False, "-"),
        ("fixed_1logn",  r"$k = \lfloor\log n\rceil$ (Cor. 1)", SLATE, "P", True, "-."),
    ]:
        ys_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["mean"][w_idx] for L in Ls])
        ses_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["se"][w_idx] for L in Ls])
        pos = ys_raw > 0
        if np.any(pos):
            ylo = np.minimum(ses_raw[pos], 0.65 * ys_raw[pos])
            ax.errorbar(ns_arr[pos], ys_raw[pos], yerr=[ylo, ses_raw[pos]], label=nice,
                        **eb_kwargs(col, mk, hollow=hol, ls=ls))
    n_ref = np.array([320.0, 3800.0])
    ax.plot(n_ref, 0.44 * (n_ref ** -0.5), color=TEAL, ls=":", lw=1.0, alpha=0.8)
    ax.text(1750, 0.0145, r"$\propto n^{-1/2}$", fontsize=7.9, color=TEAL)
    ax.set_xticks([256, 512, 1024, 2048, 4096])
    ax.set_xticklabels(["256", "512", "1024", "2048", "4096"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_ylim(5.0e-4, 5.5)
    ax.set_xlim(220, 4800)
    ax.set_xlabel(r"System size $n = L^2$")
    ax.set_ylabel(r"TV upper bound $\sum_{i\in T}\Delta_i$")
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, 0.99), ncol=2,
              fontsize=6.9, columnspacing=0.65, **leg_clean)

    # (c) Exact deep (d=8) & wide (d=6) Haar-random circuits unified k-decay
    ax = axes[2]
    style_ax(ax, "c", "Exact Haar-random circuits",
             r"Deep ($d = 8$) & wide ($d = 6$) up to $200$ qubits", log_y=True)
    for src, tag, w_ref, col, mk, hol, ls, lbl in [
        (e7a, "12x4_d8",    "6", BLUE,   "o", False, "-",  r"$12\times 4, d = 8$ ($w = 6$)"),
        (e7a, "16x4_d8",    "6", ORANGE, "s", True,  "-",  r"$16\times 4, d = 8$ ($w = 6$)"),
        (e6,  "24x8_d6_hi", "4", TEAL,   "^", False, "--", r"$24\times 8, d = 6$ ($w = 4$)"),
        (e6,  "20x10_d6",   "4", PLUM,   "D", True,  "--", r"$20\times 10, d = 6$ ($w = 4$)"),
    ]:
        ent = src[tag]
        ks = np.array(ent["k_list"])
        ys = np.array([ent["by_k"][str(k)]["mean"][w_ref] for k in ks])
        ses = np.array([ent["by_k"][str(k)]["se"][w_ref] for k in ks])
        _, ck, _ = fit_exp(ks, ys)
        ax.errorbar(ks, ys, yerr=ses, label=f"{lbl}: $c_k = {ck:.2f}$",
                    **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(8.5e-3, 0.21)
    ax.set_xlim(-0.8, 25.2)
    ax.set_xticks([0, 4, 8, 12, 16, 20, 24])
    ax.set_xlabel("Missing outcomes $k = |S|$")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="upper right", fontsize=7.0, **leg_clean)

    fig.savefig(fig_dir / "fig_s9_decay_scaling.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIG. S10 (1x3): Direct test of the proof mechanisms in exact Haar circuits
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65))
    fig.subplots_adjust(wspace=0.28, top=0.80, bottom=0.17, left=0.07, right=0.985)

    # (a) Two-point conditional covariance Eq. (12) on 6x4 d=8 Haar (128c)
    ax = axes[0]
    style_ax(ax, "a", "Two-point conditional covariance",
             r"$6\times 4$ Haar ($d = 8$, 128 circuits), Eq. (12)", log_y=True)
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
    ax.set_ylim(5.2e-3, 0.085)
    ax.set_xlim(0.7, 5.3)
    ax.set_xticks(Rs_h)
    ax.set_xlabel("Endpoint separation $R$ (rows)")
    ax.set_ylabel(r"Mean $|\mathrm{Cov}(x_i, x_j \mid z)|$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.8, fontsize=7.2, **leg_clean)

    # (b) Isolated vs. block losses strictly in C_i (192q Haar, none in B_i)
    ax = axes[1]
    h192 = e6["24x8_d6_hi"]
    mech, w_mech = _get_mechanism_block(h192)
    style_ax(ax, "b", r"Losses strictly outside window ($C_i$)",
             rf"$24\times 8$ Haar ($n = 192$, $d = 6$, $w = {w_mech}$)", log_y=True)
    ms = sorted(int(x) for x in mech.keys())
    for fld, lbl, col, mk, hol, ls in [
        ("whole_2x2",   r"$m$ unread $2\times 2$ blocks ($4m$ qubits)", BLUE,   "o", False, "-"),
        ("one_per_2x2", r"1 random qubit per block ($m$ qubits)",       ORANGE, "s", True,  "-"),
        ("random_in_C", r"$m$ random qubits in $C_i$",                  TEAL,   "^", False, "--"),
    ]:
        ys = [mech[str(m)][fld]["mean"] for m in ms]
        ses = [mech[str(m)][fld]["se"] for m in ms]
        ax.errorbar(ms, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(0.032, 0.132)
    ax.set_xlim(-0.4, max(ms) + 0.45)
    ax.set_xticks(ms)
    ax.set_xlabel(r"Blocks or isolated losses $m$ in $C_i$")
    ax.set_ylabel(r"Last-row mean $\mathbb{E}[\Delta_i]$")
    ax.legend(loc="lower left", fontsize=7.1, **leg_clean)

    # (c) Single-qubit loss comparison Eqs. (13)-(15) (4x5 Haar, 512c)
    ax = axes[2]
    style_ax(ax, "c", "Single-qubit loss comparison",
             rf"$4\times 5$ Haar ($d = 6$, {e7b_s1['n_circuits']} circuits), Eq. (15)")
    labels_c = [
        "No loss\n" + r"$\|h\|_1$",
        "1 qubit\n" + r"$\|T_{\{J\}}h\|_1$",
        "2 qubits\n" + r"$\|T_{\{j_1,j_2\}}h\|_1$",
        r"$2\times 2$ block" + "\n" + r"$\|T_V h\|_1$",
    ]
    means_c = [e7b_s1["E_norm_h"], e7b_s1["E_norm_single"], e7b_s1["E_norm_2_in_V"], e7b_s1["E_norm_TV_full_block"]]
    ses_c = [e7b_s1["E_norm_h_se"], e7b_s1["E_norm_single_se"],
             e7b_s1["E_norm_2_in_V_se"], e7b_s1["E_norm_TV_se"]]
    bars = ax.bar(
        range(4), means_c, yerr=ses_c,
        color=[SLATE, ORANGE, PLUM, BLUE], width=0.52, alpha=0.88,
        edgecolor="#1A1A1A", linewidth=0.75,
        error_kw=dict(elinewidth=0.9, capsize=2.8, capthick=0.9, ecolor="#1A1A1A"),
    )
    for i, (rect, m) in enumerate(zip(bars, means_c)):
        ratio = m / means_c[0]
        ax.text(rect.get_x() + rect.get_width() / 2, m + ses_c[i] + 0.006,
                f"{m:.3f}\n({100*ratio:.1f}%)", ha="center", va="bottom", fontsize=7.5, color="#1A1A1A")
    ax.annotate(
        f"1 qubit captures {100*e7b_s1['fraction_of_block_cancellation_captured_by_1_site']:.1f}%\nof 4-qubit block drop",
        xy=(1.26, means_c[1] + 0.024), xytext=(1.75, 0.220),
        fontsize=7.3, color="#8A3F00",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#FFF8F1", edgecolor=ORANGE, lw=0.75),
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=0.9),
    )
    ax.set_xticks(range(4))
    ax.set_xticklabels(labels_c, fontsize=7.8)
    ax.tick_params(axis="x", which="both", top=False, bottom=True)
    ax.xaxis.set_minor_locator(plt.NullLocator())
    ax.set_ylim(0, 0.268)
    ax.set_ylabel(r"Weighted shift norm $\mathbb{E}\|T_E h\|_1$")

    fig.savefig(fig_dir / "fig_s10_mechanisms.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # =========================================================================
    # FIG. S11 (1x3): Applications — general channels (Cor. 2) & observables (Cor. 3)
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65))
    fig.subplots_adjust(wspace=0.28, top=0.80, bottom=0.17, left=0.07, right=0.985)

    # (a) Six-channel collapse onto n * gamma_eff (Cor. 2)
    ax = axes[0]
    n_ch = e7b_ch[0]["n_circuits"]
    style_ax(ax, "a", r"Collapse onto $n\gamma_{\rm eff}$",
             rf"$4\times 4$ Haar ($d = 8$, $w = 1$, {n_ch} circuits), Cor. 2", log_y=True)
    ch_styles = [
        ("depolarizing",         r"Depolarization ($q = 1/2$)",               BLUE,   "o", False),
        ("amp_damping",          r"Amplitude damping ($q = 1$)",              ORANGE, "s", True),
        ("gen_amp_damping_s08",  r"Generalized AD ($q = 0.8$)",               PLUM,   "D", False),
        ("tilted_ad_pi3",        r"Tilted AD ($\theta = \pi/3$)",             TEAL,   "^", True),
        ("pauli_x_p",            r"Bit flip ($\gamma_{\rm eff} = 2p$)",       NAVY,   "v", False),
        ("z_dephasing",          r"Pure $Z$ dephasing ($\gamma_{\rm eff}=0$)", SLATE,  "X", False),
    ]
    for cname, lbl, col, mk, hol in ch_styles:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 1]
        xs = [r["n_gamma_eff"] for r in rows]
        ys = [r["tv_ret_mean"] for r in rows]
        ses = [r["tv_ret_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, lw=1.05))
    ax.set_ylim(0.044, 0.48)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean effective replacements $n\gamma_{\rm eff}$")
    ax.set_ylabel(r"Retained $\mathbb{E}_{U,S}[\mathrm{TV}(Q_{U,S}, p_{U,T})]$")
    ax.legend(loc="lower left", fontsize=6.9, **leg_clean)

    # (b) Output TV hierarchy (Cor. 2, w=2)
    ax = axes[1]
    style_ax(ax, "b", "Readout output TV hierarchy",
             rf"$4\times 4$ Haar ($d = 8$, $w = 2$, {n_ch} circuits), Cor. 2", log_y=True)
    for cname, field, lbl, col, mk, hol, ls in [
        ("z_dephasing",         "tv_out", r"Pure $Z$ dephasing ($\gamma_{\rm eff} = 0$)",          TEAL,   "X", False, ":"),
        ("amp_damping",         "tv_ret", r"Retained bound $\mathbb{E}_{U,S}[\mathrm{TV}]$",       SLATE,  "o", False, "--"),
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
    ax.legend(loc="lower left", fontsize=6.9, **leg_clean)

    # (c) Global nonfactorizing observables (Cor. 3 / Prop. S1)
    ax = axes[2]
    style_ax(ax, "c", "Global product-basis observables",
             r"$4\times 4$ Haar ($d = 8$, $w = 2$, 64 circuits), Cor. 3", log_y=True)
    ad2 = [r for r in e4c if r["channel"] == "amp_damping" and r["w"] == 2]
    dp2 = [r for r in e4c if r["channel"] == "depolarizing" and r["w"] == 2]
    ngs = [r["ng"] for r in ad2]
    ax.errorbar(ngs, [2.0 * r["tv_mean"] for r in ad2], yerr=[2.0 * r["tv_se"] for r in ad2],
                label=r"$2\,\mathrm{TV}$ bound (AD)", **eb_kwargs(SLATE, "o", hollow=False, ls="--"))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in ad2], yerr=[r["bias_pair_se"] for r in ad2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (AD)", **eb_kwargs(ORANGE, "s", hollow=True))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in ad2], yerr=[r["bias_mag_se"] for r in ad2],
                label=r"$|\Delta\langle O_{\rm maj}\rangle|$ (AD)", **eb_kwargs(PLUM, "D", hollow=False))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in dp2], yerr=[r["bias_mag_se"] for r in dp2],
                label=r"$|\Delta\langle O_{\rm maj}\rangle|$ (Depol.)", **eb_kwargs(BLUE, "^", hollow=False))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in dp2], yerr=[r["bias_pair_se"] for r in dp2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (Depol.)", **eb_kwargs(TEAL, "v", hollow=True))
    ax.set_ylim(5.0e-5, 1.45)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean replacements $n\gamma$")
    ax.set_ylabel("Exact estimation bias")
    ax.legend(loc="center left", bbox_to_anchor=(0.015, 0.61), fontsize=6.9, **leg_clean)

    fig.savefig(fig_dir / "fig_s11_applications.png", bbox_inches="tight", facecolor="white")
    plt.close(fig)

    print("Generated 3 focused 1x3 SM figures (Fig. 3 style) in", fig_dir)


if __name__ == "__main__":
    main()
