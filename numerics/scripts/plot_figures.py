"""Redraw the Overleaf S8 vector figures (and matching 300-DPI PNG previews)
from the saved JSON datasets in `numerics/results/`.

Use BASE=/path/to/numerics to select the JSON inputs and figures directory.
Panel labels follow Overleaf SM Section S8 notation, with delta_i for binary-bit
prediction errors, Y for the pre-window history, and h_bit for the binary-bit
weighted shift table. One-standard-error bars are clipped only by the axes.

Outputs in `numerics/figures/`:
  - Vector PDFs (for Overleaf SM.tex) : S8_window.pdf, S8_losses.pdf, S8_channels.pdf
  - Raster PNGs (300 DPI previews)    : fig_s9_decay_scaling.png, fig_s10_mechanisms.png,
                                        fig_s11_applications.png
"""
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
        length=3.8, width=0.8, labelsize=9.25, pad=3.8, colors="#1A1A1A",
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
                fontsize=10.45, fontweight="normal", color="#111111")
        ax.text(0.51, 1.036, subtitle, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=9.2, color="#555555")
    else:
        ax.text(-0.02, 1.045, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
        ax.text(0.51, 1.045, title, transform=ax.transAxes, ha="center", va="bottom",
                fontsize=10.45, fontweight="normal", color="#111111")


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
    zero_dx: float = 0.0,
    zero_label: str | None = None,
    zero_label_offset: tuple[float, float] = (-3.8, 0.4),
    zero_label_ha: str = "right",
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
        ylo = ses[r]
        ax.errorbar(xs[r], ys[r], yerr=[ylo, ses[r]], label=(label if not labeled else None), **kw)
        labeled = True

    zeros = ~pos
    if np.any(zeros):
        zx = xs[zeros] + zero_dx
        zy = np.full(int(np.sum(zeros)), y_floor)
        ax.scatter(
            zx, zy,
            marker="v", s=22, facecolors="white", edgecolors=color, linewidths=1.05, zorder=6,
        )
        if zero_label:
            for xi, yi in zip(zx, zy):
                ax.annotate(
                    zero_label,
                    xy=(xi, yi),
                    xytext=zero_label_offset,
                    textcoords="offset points",
                    ha=zero_label_ha,
                    va="center",
                    fontsize=7.2,
                    color=color,
                    zorder=7,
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


def _save_both(fig, fig_dir: Path, pdf_name: str, png_name: str) -> None:
    fig.savefig(fig_dir / pdf_name, bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / png_name, dpi=300, bbox_inches="tight", facecolor="white")


def main():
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
        "axes.labelsize": 10.25,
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

    leg_clean = dict(
        frameon=False,
        handlelength=1.5,
        labelspacing=0.26,
        handletextpad=0.43,
    )

    # =========================================================================
    # FIG. S9 / S8_window (1x3): Clifford bounds and Haar last-row errors
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65))
    fig.subplots_adjust(wspace=0.28, top=0.80, bottom=0.17, left=0.07, right=0.985)

    # (a) 32x32 Clifford d=8 two-term decay
    ax = axes[0]
    style_ax(ax, "a", "Window error (Clifford)",
             r"$32\times 32$ ($n = 1{,}024$), $d = 8$", log_y=True)
    d32 = e4a["L32_d8"]
    ws32 = np.array(d32["windows"], dtype=float)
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
        dx = -0.22 if k == 16 else 0.0
        z_lbl = f"0/{d32['n_circuits']}" if k == 16 else None
        plot_with_zero_markers(ax, ws32, ys, ses, col, mk, hol, lbl,
                               y_floor=2.95e-4, zero_thresh=1e-6, zero_dx=dx,
                               zero_label=z_lbl)
    ax.set_ylim(2.2e-4, 1.8)
    ax.set_xlim(0.5, 12.65)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_xlabel("Window width $w$ (rows)")
    ax.set_ylabel(r"Mean TV bound $\sum_{i\in T}\delta_i$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.65, fontsize=8.15, **leg_clean)

    # (b) Cross-size scaling L=16-64 (4,096q): constant k vs log(n)/n
    ax = axes[1]
    style_ax(ax, "b", r"Finite-size scaling to $4{,}096$ qubits",
             r"Clifford $L = 16$–$64$, $d = 10$, $w = 8$", log_y=True, log_x=True)
    Ls = e5a["Ls"]
    ns_arr = np.array([L * L for L in Ls], dtype=float)
    w_idx = 1  # w=8
    for lbl, nice, col, mk, hol, ls in [
        ("gamma=0",      r"$\gamma = 0$",                BLUE,   "o", False, "-"),
        ("k=1",          r"Fixed $k = 1$",               ORANGE, "s", True,  "--"),
        ("k=4",          r"Fixed $k = 4$",               PLUM,   "D", False, "--"),
        ("bern_1logn",   r"$\gamma = (\log n)/n$",       TEAL,   "^", True,  "-"),
        ("bern_1.5logn", r"$\gamma = 1.5\,(\log n)/n$",  NAVY,   "v", False, "-"),
        ("fixed_1logn",  r"$k = \mathrm{round}(\log n)$", SLATE, "P", True,  "-."),
    ]:
        ys_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["mean"][w_idx] for L in Ls])
        ses_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["se"][w_idx] for L in Ls])
        pos = ys_raw > 0
        if np.any(pos):
            ylo = ses_raw[pos]
            ax.errorbar(ns_arr[pos], ys_raw[pos], yerr=[ylo, ses_raw[pos]], label=nice,
                        **eb_kwargs(col, mk, hollow=hol, ls=ls))
    n_ref = np.array([320.0, 3800.0])
    ax.plot(n_ref, 0.44 * (n_ref ** -0.5), color=TEAL, ls=":", lw=1.0, alpha=0.8)
    ax.text(1480, 0.0155, r"$\propto n^{-1/2}$", fontsize=7.9, color=TEAL)
    ax.set_xticks([256, 512, 1024, 2048, 4096])
    ax.set_xticklabels(["256", "512", "1024", "2048", "4096"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_ylim(3.0e-4, 5.5)
    ax.set_xlim(220, 4800)
    ax.set_xlabel(r"System size $n = L^2$")
    ax.set_ylabel(r"Mean TV bound $\sum_{i\in T}\delta_i$")
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, 0.99), ncol=2,
              fontsize=8.15, columnspacing=0.65, **leg_clean)

    # (c) Exact deep (d=8) & wide (d=6) Haar-random circuits unified k-decay
    ax = axes[2]
    style_ax(ax, "c", "Connected Haar circuits",
             r"Last row of strips up to $200$ qubits", log_y=True)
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
        ax.errorbar(ks, ys, yerr=ses, label=f"{lbl}, $c = {ck:.2f}$",
                    **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(8.5e-3, 0.21)
    ax.set_xlim(-0.8, 25.2)
    ax.set_xticks([0, 4, 8, 12, 16, 20, 24])
    ax.set_xlabel("Missing outcomes $k = |S|$")
    ax.set_ylabel(r"Last-row error $\bar{\delta}_{\rm last}$")
    ax.legend(loc="upper right", fontsize=8.15, **leg_clean)

    _save_both(fig, fig_dir, "S8_window.pdf", "fig_s9_decay_scaling.png")
    plt.close(fig)

    # =========================================================================
    # FIG. S10 / S8_losses (1x3): Direct test of proof mechanisms in exact Haar
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65))
    fig.subplots_adjust(wspace=0.28, top=0.80, bottom=0.17, left=0.07, right=0.985)

    # (a) Two-point conditional covariance on 6x4 d=8 Haar (128c)
    ax = axes[0]
    style_ax(ax, "a", "Two-point conditional covariance",
             r"$6\times 4$ Haar ($d = 8$, 128 circuits)", log_y=True)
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
    ax.set_xlabel("Endpoint separation (rows)")
    ax.set_ylabel(r"Mean $|\mathrm{Cov}(x_i, x_j \mid z)|$")
    ax.legend(loc="lower left", ncol=2, columnspacing=0.8, fontsize=8.35, **leg_clean)

    # (b) Isolated vs. block losses outside an intact window (192q Haar, none in B_i)
    ax = axes[1]
    h192 = e6["24x8_d6_hi"]
    mech, w_mech = _get_mechanism_block(h192)
    style_ax(ax, "b", r"Losses outside an intact window",
             rf"$24\times 8$ Haar ($n = 192$, $d = 6$, $w = {w_mech}$)", log_y=True)
    ms = sorted(int(x) for x in mech.keys())
    for fld, lbl, col, mk, hol, ls in [
        ("whole_2x2",   r"$m$ unread $2\times 2$ blocks ($4m$ qubits)", BLUE,   "o", False, "-"),
        ("one_per_2x2", r"1 random qubit per block ($m$ qubits)",       ORANGE, "s", True,  "-"),
        ("random_in_C", r"$m$ random qubits in $Y$",                    TEAL,   "^", False, "--"),
    ]:
        ys = [mech[str(m)][fld]["mean"] for m in ms]
        ses = [mech[str(m)][fld]["se"] for m in ms]
        ax.errorbar(ms, ys, yerr=ses, label=lbl,
                    **eb_kwargs(col, mk, hollow=hol, ls=ls, ms=5.5 if hol else 3.8))
    ax.set_ylim(0.032, 0.132)
    ax.set_xlim(-0.4, max(ms) + 0.45)
    ax.set_xticks(ms)
    ax.set_xlabel(r"Squares or individual losses $m$ in $Y$")
    ax.set_ylabel(r"Last-row error $\bar{\delta}_{\rm last}$")
    ax.legend(loc="lower left", fontsize=8.35, **leg_clean)

    # (c) Single-qubit loss comparison (4x5 Haar, 512c)
    ax = axes[2]
    style_ax(ax, "c", "Single-qubit loss comparison",
             rf"$4\times 5$ Haar ($d = 6$, {e7b_s1['n_circuits']} circuits)")
    labels_c = [
        "No loss\n" + r"$\|h_{\rm bit}\|_1$",
        "1 qubit\n" + r"$\|T_{\{J\}}h_{\rm bit}\|_1$",
        "2 qubits\n" + r"$\|T_{\{j_1,j_2\}}h_{\rm bit}\|_1$",
        r"$2\times 2$ block" + "\n" + r"$\|T_V h_{\rm bit}\|_1$",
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
                f"{m:.3f}\n({100*ratio:.1f}%)", ha="center", va="bottom", fontsize=8.5, color="#1A1A1A")
    ax.annotate(
        f"One loss accounts for {100*e7b_s1['fraction_of_block_cancellation_captured_by_1_site']:.1f}%\nof the full-block reduction",
        xy=(1.26, means_c[1] + 0.024), xytext=(1.31, 0.220),
        fontsize=7.9, color="#8A3F00",
        bbox=dict(boxstyle="round,pad=0.28", facecolor="#FFF8F1", edgecolor=ORANGE, lw=0.75),
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=0.9),
    )
    ax.set_xticks(range(4))
    ax.set_xticklabels(labels_c, fontsize=8.5)
    ax.tick_params(axis="x", which="both", top=False, bottom=True)
    ax.xaxis.set_minor_locator(plt.NullLocator())
    ax.set_ylim(0, 0.268)
    ax.set_ylabel(r"Weighted shift norm $\mathbb{E}\|T_E h_{\rm bit}\|_1$")

    _save_both(fig, fig_dir, "S8_losses.pdf", "fig_s10_mechanisms.png")
    plt.close(fig)

    # =========================================================================
    # FIG. S11 / S8_channels (1x3): General readout channels & global observables
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.65))
    fig.subplots_adjust(wspace=0.28, top=0.80, bottom=0.17, left=0.07, right=0.985)

    # (a) Six-channel collapse onto n * gamma_eff
    ax = axes[0]
    n_ch = e7b_ch[0]["n_circuits"]
    style_ax(ax, "a", r"Retained-site error",
             rf"$4\times 4$ Haar ($d = 8$, $w = 1$, {n_ch} circuits)", log_y=True)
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
    ax.set_ylabel(r"Retained-site TV $D_{\rm ret}$")
    ax.legend(loc="lower left", fontsize=8.15, **leg_clean)

    # (b) Output TV distances (w=2)
    ax = axes[1]
    style_ax(ax, "b", "Output error after replacement",
             rf"$4\times 4$ Haar ($d = 8$, $w = 2$, {n_ch} circuits)", log_y=True)
    for cname, field, lbl, col, mk, hol, ls in [
        ("z_dephasing",         "tv_out", r"Pure $Z$ dephasing ($\gamma_{\rm eff} = 0$)", TEAL,   "X", False, ":"),
        ("amp_damping",         "tv_ret", r"Retained TV (AD)",                            SLATE,  "o", False, "--"),
        ("amp_damping",         "tv_out", r"Amplitude damping ($q = 1$)",                 ORANGE, "s", True,  "-"),
        ("gen_amp_damping_s08", "tv_out", r"Generalized AD ($q = 0.8$)",                  PLUM,   "D", False, "-"),
        ("depolarizing",        "tv_out", r"Depolarization / bit flip ($q = 1/2$)",       BLUE,   "^", False, "-"),
    ]:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 2]
        xs = [16.0 * r["gamma"] for r in rows]
        ys = [r[f"{field}_mean"] for r in rows]
        ses = [r[f"{field}_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(5.8e-3, 0.44)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Noise parameter $n g$")
    ax.set_ylabel("Mean TV distance")
    ax.legend(loc="lower left", fontsize=8.0, **leg_clean)

    # (c) Global nonfactorizing observables
    ax = axes[2]
    style_ax(ax, "c", "Global observables",
             r"$4\times 4$ Haar ($d = 8$, $w = 2$, 64 circuits)", log_y=True)
    ad2 = [r for r in e4c if r["channel"] == "amp_damping" and r["w"] == 2]
    dp2 = [r for r in e4c if r["channel"] == "depolarizing" and r["w"] == 2]
    ngs = [r["ng"] for r in ad2]
    ax.errorbar(ngs, [2.0 * r["tv_mean"] for r in ad2], yerr=[2.0 * r["tv_se"] for r in ad2],
                label=r"$2\,\mathrm{TV}$ bound (AD)", **eb_kwargs(SLATE, "o", hollow=False, ls="--"))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in ad2], yerr=[r["bias_pair_se"] for r in ad2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (AD)", **eb_kwargs(ORANGE, "s", hollow=True))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in ad2], yerr=[r["bias_mag_se"] for r in ad2],
                label=r"$|\Delta\langle f_{\rm maj}\rangle|$ (AD)", **eb_kwargs(PLUM, "D", hollow=False))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in dp2], yerr=[r["bias_mag_se"] for r in dp2],
                label=r"$|\Delta\langle f_{\rm maj}\rangle|$ (Depol.)", **eb_kwargs(BLUE, "^", hollow=False))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in dp2], yerr=[r["bias_pair_se"] for r in dp2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (Depol.)", **eb_kwargs(TEAL, "v", hollow=True))
    ax.set_ylim(5.0e-5, 1.45)
    ax.set_xlim(-0.4, 8.4)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean replacements $n\gamma$")
    ax.set_ylabel("Mean absolute bias and TV bound")
    ax.legend(loc="center left", bbox_to_anchor=(0.015, 0.64), fontsize=8.15, **leg_clean)

    _save_both(fig, fig_dir, "S8_channels.pdf", "fig_s11_applications.png")
    plt.close(fig)

    print("Saved three vector PDFs (S8_window.pdf, S8_losses.pdf, S8_channels.pdf) and 300-DPI PNGs in", fig_dir)


if __name__ == "__main__":
    main()
