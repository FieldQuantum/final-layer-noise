"""Redraw the Overleaf connected-circuit vector figures (and matching 300-DPI
PNG previews) from the saved JSON datasets in `numerics/results/`.

Styled to match main-text Fig. 3 and Fig. 4 (single-line panel headers, `#1F2328`
four-sided frames, inward major/minor ticks, subtle `#ECEFF3` grid, line+marker
legends) and sized (`figsize=(7.60, 2.62)`) for near-1:1 printing at `\\linewidth`
(`7.00 in`) in `SM.tex`.

Outputs in `numerics/figures/`:
  - Vector PDFs (for Overleaf SM.tex) : fig_window.pdf, fig_losses.pdf, fig_channels.pdf
  - Raster PNGs (300 DPI previews)    : fig_window.png, fig_losses.png, fig_channels.png
"""
import json
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

# Exact color palette sampled from main-text Fig. 3 & Fig. 4
BLUE   = "#086CC8"
ORANGE = "#E87010"
PLUM   = "#A44088"
TEAL   = "#00886C"
NAVY   = "#1E477A"
SLATE  = "#5C6672"
GOLD   = "#C48A10"

PANEL_FONT = {"family": "sans-serif", "weight": "bold", "size": 11.2, "color": "#111111"}


def style_sm_ax(ax, panel: str, title: str, log_y: bool = False, log_x: bool = False):
    """Apply main-text Fig. 3–4 single-line header and axis styling."""
    for sp in ("top", "right", "bottom", "left"):
        ax.spines[sp].set_visible(True)
        ax.spines[sp].set_color("#1F2328")
        ax.spines[sp].set_linewidth(0.86)
    ax.tick_params(
        axis="both", which="major", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=3.6, width=0.80, labelsize=8.7, pad=3.4, colors="#1A1A1A",
    )
    ax.tick_params(
        axis="both", which="minor", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=1.9, width=0.60, colors="#1A1A1A",
    )
    if log_y:
        ax.set_yscale("log")
    if log_x:
        ax.set_xscale("log")
    ax.minorticks_on()
    ax.grid(True, which="major", color="#ECEFF3", linewidth=0.56, linestyle="-", zorder=0)
    ax.set_axisbelow(True)

    ax.text(-0.060, 1.048, panel, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
    ax.text(0.515, 1.048, title, transform=ax.transAxes, ha="center", va="bottom",
            fontsize=9.55, fontweight="normal", color="#111111")


def eb_kwargs(color: str, marker: str, hollow: bool = False, ls: str = "-", ms: float = 4.1, lw: float = 1.25):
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
        capsize=2.0,
        capthick=0.82,
    )


def safe_log_ylo(ys: np.ndarray, ses: np.ndarray, y_floor: float) -> np.ndarray:
    """Prevent negative/zero lower error-bar endpoints from shooting off log axes."""
    ys = np.asarray(ys, dtype=float)
    ses = np.asarray(ses, dtype=float)
    min_pos = np.maximum(y_floor * 1.45, 0.32 * ys)
    return np.where(ys - ses > min_pos, ses, np.maximum(0.0, ys - min_pos))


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
    ls: str = "-",
    zero_thresh: float = 1e-12,
    zero_dx: float = 0.0,
    zero_label: str | None = None,
    zero_label_offset: tuple[float, float] = (-3.6, 0.5),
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
    kw = eb_kwargs(color, marker, hollow=hollow, ls=ls)
    for run in runs:
        r = np.array(run, dtype=int)
        ylo = safe_log_ylo(ys[r], ses[r], y_floor)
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
                    fontsize=7.0,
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
        "font.size": 8.8,
        "axes.labelsize": 9.7,
        "legend.fontsize": 7.6,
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
        handlelength=1.55,
        labelspacing=0.22,
        handletextpad=0.42,
    )

    # =========================================================================
    # 1. fig_window (1x3): Clifford bounds and Haar last-row errors
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(7.65, 2.66))
    fig.subplots_adjust(wspace=0.345, top=0.875, bottom=0.185, left=0.075, right=0.988)

    # (a) 32x32 Clifford d=8 window decay
    ax = axes[0]
    style_sm_ax(ax, "a", r"Clifford $32\times 32$ ($d = 8$)", log_y=True)
    d32 = e4a["L32_d8"]
    ws32 = np.array(d32["windows"], dtype=float)
    for k, col, mk, hol, ls, lbl in [
        (0,  BLUE,   "o", False, "-",  r"$k = 0$"),
        (1,  ORANGE, "s", True,  "-",  r"$k = 1$"),
        (2,  PLUM,   "D", False, "-",  r"$k = 2$"),
        (4,  TEAL,   "^", True,  "--", r"$k = 4$"),
        (8,  NAVY,   "v", False, "-",  r"$k = 8$"),
        (16, SLATE,  "P", True,  "-.", r"$k = 16$"),
    ]:
        ys = np.array(d32["by_k"][str(k)]["tv_ub_mean"])
        ses = np.array(d32["by_k"][str(k)]["tv_ub_se"])
        dx = 0.0 if k == 16 else 0.0
        z_lbl = f"0/{d32['n_circuits']}" if k == 16 else None
        plot_with_zero_markers(ax, ws32, ys, ses, col, mk, hol, lbl,
                               y_floor=2.45e-4, ls=ls, zero_thresh=1e-6, zero_dx=dx,
                               zero_label=z_lbl, zero_label_offset=(-3.2, 1.0))
    ax.set_ylim(1.75e-4, 1.8)
    ax.set_xlim(0.45, 12.85)
    ax.set_xticks([2, 4, 6, 8, 10, 12])
    ax.set_xlabel("Window width $w$ (rows)", labelpad=3.2)
    ax.set_ylabel(r"Mean TV bound $\Sigma_{i\in T}\,\delta_i$", labelpad=3.0)
    ax.legend(loc="lower left", ncol=2, columnspacing=0.65, fontsize=7.65, **leg_clean)

    # (b) Cross-size scaling L=16-64 (4,096q): constant k vs (ln n)/n
    ax = axes[1]
    style_sm_ax(ax, "b", r"Clifford scaling ($d = 10,\ w = 8$)", log_y=True, log_x=True)
    Ls = e5a["Ls"]
    ns_arr = np.array([L * L for L in Ls], dtype=float)
    w_idx = 1  # w=8
    y_floor_b = 2.8e-4
    for lbl, nice, col, mk, hol, ls in [
        ("gamma=0",      r"$\gamma = 0$",               BLUE,   "o", False, "-"),
        ("k=1",          r"Fixed $k = 1$",              ORANGE, "s", True,  "--"),
        ("k=4",          r"Fixed $k = 4$",              PLUM,   "D", False, "--"),
        ("bern_1logn",   r"$\gamma = (\ln n)/n$",       TEAL,   "^", True,  "-"),
        ("bern_1.5logn", r"$\gamma = 1.5(\ln n)/n$",    NAVY,   "v", False, "-"),
        ("fixed_1logn",  r"$k = \mathrm{round}(\ln n)$", SLATE, "P", True,  "-."),
    ]:
        ys_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["mean"][w_idx] for L in Ls])
        ses_raw = np.array([e5a["data"][f"L{L}"]["regimes"][lbl]["tv_ub"]["se"][w_idx] for L in Ls])
        pos = ys_raw > 0
        if np.any(pos):
            ylo = safe_log_ylo(ys_raw[pos], ses_raw[pos], y_floor_b)
            ax.errorbar(ns_arr[pos], ys_raw[pos], yerr=[ylo, ses_raw[pos]], label=nice,
                        **eb_kwargs(col, mk, hollow=hol, ls=ls))
    n_ref = np.array([320.0, 4096.0])
    ax.plot(n_ref, 0.44 * (n_ref ** -0.5), color=TEAL, ls=":", lw=1.05, alpha=0.85)
    ax.text(3100, 0.0115, r"$\propto n^{-1/2}$", ha="center", va="bottom", fontsize=7.6, color=TEAL)
    ax.set_xticks([256, 512, 1024, 2048, 4096])
    ax.set_xticklabels(["256", "512", "1,024", "2,048", "4,096"])
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_ylim(y_floor_b, 22.0)
    ax.set_xlim(215, 4900)
    ax.set_xlabel(r"System size $n = L^2$", labelpad=3.2)
    ax.set_ylabel(r"Mean TV bound $\Sigma_{i\in T}\,\delta_i$", labelpad=3.0)
    ax.legend(loc="upper center", bbox_to_anchor=(0.50, 1.00), ncol=2,
              fontsize=7.35, columnspacing=0.45, handlelength=1.35,
              frameon=False, labelspacing=0.18, handletextpad=0.34)

    # (c) Exact deep (d=8) & wide (d=6) Haar-random circuits unified k-decay
    ax = axes[2]
    style_sm_ax(ax, "c", "Connected Haar strips", log_y=True)
    for src, tag, w_ref, col, mk, hol, ls, lbl in [
        (e7a, "12x4_d8",    "6", BLUE,   "o", False, "-",  r"$12\times 4,\ d=8\ (w=6)$"),
        (e7a, "16x4_d8",    "6", ORANGE, "s", True,  "-",  r"$16\times 4,\ d=8\ (w=6)$"),
        (e6,  "24x8_d6_hi", "4", TEAL,   "^", False, "--", r"$24\times 8,\ d=6\ (w=4)$"),
        (e6,  "20x10_d6",   "4", PLUM,   "D", True,  "--", r"$20\times 10,\ d=6\ (w=4)$"),
    ]:
        ent = src[tag]
        ks = np.array(ent["k_list"])
        ys = np.array([ent["by_k"][str(k)]["mean"][w_ref] for k in ks])
        ses = np.array([ent["by_k"][str(k)]["se"][w_ref] for k in ks])
        ax.errorbar(ks, ys, yerr=ses, label=lbl,
                    **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(8.5e-3, 0.23)
    ax.set_xlim(-1.0, 25.4)
    ax.set_xticks([0, 4, 8, 12, 16, 20, 24])
    ax.set_xlabel("Missing outcomes $k = |S|$", labelpad=3.2)
    ax.set_ylabel(r"Last-row error $\bar{\delta}_{\rm last}$", labelpad=3.0)
    ax.legend(loc="upper right", fontsize=7.55, **leg_clean)

    _save_both(fig, fig_dir, "fig_window.pdf", "fig_window.png")
    plt.close(fig)

    # =========================================================================
    # 2. fig_losses (1x3): Direct test of proof mechanisms in exact Haar
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(7.65, 2.66))
    fig.subplots_adjust(wspace=0.355, top=0.875, bottom=0.185, left=0.078, right=0.988)

    # (a) Two-point conditional covariance on 6x4 d=8 Haar (128c)
    ax = axes[0]
    style_sm_ax(ax, "a", r"Covariance ($6\times 4,\ d = 8$)", log_y=True)
    Rs_h = [1, 2, 3, 4, 5]
    for k, col, mk, hol, ls in [
        (0, BLUE,   "o", False, "-"),
        (1, ORANGE, "s", True,  "-"),
        (2, PLUM,   "D", False, "-"),
        (4, TEAL,   "^", True,  "--"),
        (8, NAVY,   "v", False, "-"),
    ]:
        ys = [e7b_cov[f"R={R}|k={k}"]["mean"] for R in Rs_h]
        ses = [e7b_cov[f"R={R}|k={k}"]["se"] for R in Rs_h]
        ax.errorbar(Rs_h, ys, yerr=ses, label=f"$k = {k}$", **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.text(0.965, 0.94, "128 circuits", transform=ax.transAxes, ha="right", va="top",
            fontsize=7.6, color=SLATE)
    ax.set_ylim(3.4e-3, 0.098)
    ax.set_xlim(0.7, 5.3)
    ax.set_xticks(Rs_h)
    ax.set_xlabel("Endpoint separation (rows)", labelpad=3.2)
    ax.set_ylabel(r"Mean $|\mathrm{Cov}(x_i, x_j \mid z)|$", labelpad=3.0)
    ax.legend(loc="lower left", ncol=2, columnspacing=0.65, fontsize=7.65, **leg_clean)

    # (b) Isolated vs. block losses outside an intact window (192q Haar, none in B_i)
    ax = axes[1]
    h192 = e6["24x8_d6_hi"]
    mech, w_mech = _get_mechanism_block(h192)
    style_sm_ax(ax, "b", rf"Intact window ($w = {w_mech}$)", log_y=True)
    ms = sorted(int(x) for x in mech.keys())
    for fld, lbl, col, mk, hol, ls in [
        ("whole_2x2",   r"$m$ blocks of $2\times 2$ ($4m$)", BLUE,   "o", False, "-"),
        ("one_per_2x2", r"$1$ site per block ($m$)",         ORANGE, "s", True,  "-"),
        ("random_in_C", r"$m$ random sites in $Y$",          TEAL,   "^", False, "--"),
    ]:
        ys = [mech[str(m)][fld]["mean"] for m in ms]
        ses = [mech[str(m)][fld]["se"] for m in ms]
        ax.errorbar(ms, ys, yerr=ses, label=lbl,
                    **eb_kwargs(col, mk, hollow=hol, ls=ls, ms=5.0 if hol else 3.9))
    ax.text(0.965, 0.94, r"$24\times 8,\ d = 6$", transform=ax.transAxes, ha="right", va="top",
            fontsize=7.6, color=SLATE)
    ax.set_ylim(0.023, 0.132)
    ax.set_yticks([0.03, 0.04, 0.06, 0.10])
    ax.set_yticklabels(["0.03", "0.04", "0.06", "0.10"])
    ax.yaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_xlim(-0.45, max(ms) + 0.5)
    ax.set_xticks(ms)
    ax.set_xlabel(r"Squares or individual losses $m$ in $Y$", labelpad=3.2)
    ax.set_ylabel(r"Last-row error $\bar{\delta}_{\rm last}$", labelpad=3.0)
    ax.legend(loc="lower left", fontsize=7.55, **leg_clean)

    # (c) Single-qubit loss comparison (4x5 Haar, 512c)
    ax = axes[2]
    style_sm_ax(ax, "c", r"Single-site loss ($4\times 5,\ d = 6$)")
    labels_c = [
        "No loss\n" + r"$\|h_{\rm bit}\|_1$",
        "1 site\n" + r"$\|T_J h_{\rm bit}\|_1$",
        "2 sites\n" + r"$\|T_E h_{\rm bit}\|_1$",
        r"$2\times 2$" + "\n" + r"$\|T_V h_{\rm bit}\|_1$",
    ]
    means_c = [e7b_s1["E_norm_h"], e7b_s1["E_norm_single"], e7b_s1["E_norm_2_in_V"], e7b_s1["E_norm_TV_full_block"]]
    ses_c = [e7b_s1["E_norm_h_se"], e7b_s1["E_norm_single_se"],
             e7b_s1["E_norm_2_in_V_se"], e7b_s1["E_norm_TV_se"]]
    bars = ax.bar(
        range(4), means_c, yerr=ses_c,
        color=[SLATE, ORANGE, PLUM, BLUE], width=0.52, alpha=0.88,
        edgecolor="#1F2328", linewidth=0.78,
        error_kw=dict(elinewidth=0.88, capsize=2.5, capthick=0.88, ecolor="#1F2328"),
    )
    for i, (rect, m) in enumerate(zip(bars, means_c)):
        ratio = m / means_c[0]
        ax.text(rect.get_x() + rect.get_width() / 2, m + ses_c[i] + 0.005,
                f"{m:.3f}\n({100*ratio:.1f}%)", ha="center", va="bottom", fontsize=7.35, color="#1A1A1A")
    frac_pct = 100 * e7b_s1["fraction_of_block_cancellation_captured_by_1_site"]
    ax.annotate(
        f"1 loss gives {frac_pct:.1f}%\nof block reduction",
        xy=(1.22, means_c[1] + 0.022), xytext=(1.42, 0.236),
        fontsize=7.35, color="#8A3F00",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF8F1", edgecolor=ORANGE, lw=0.78),
        arrowprops=dict(arrowstyle="->", color=ORANGE, lw=0.88),
    )
    ax.set_xticks(range(4))
    ax.set_xticklabels(labels_c, fontsize=7.7)
    ax.tick_params(axis="x", which="both", top=False, bottom=True, pad=3.0)
    ax.xaxis.set_minor_locator(plt.NullLocator())
    ax.set_xlim(-0.56, 3.56)
    ax.set_ylim(0, 0.298)
    ax.set_yticks([0, 0.05, 0.10, 0.15, 0.20, 0.25])
    ax.set_ylabel(r"Shift norm $\mathbb{E}\|T_E h_{\rm bit}\|_1$", labelpad=3.0)

    _save_both(fig, fig_dir, "fig_losses.pdf", "fig_losses.png")
    plt.close(fig)

    # =========================================================================
    # 3. fig_channels (1x3): General readout channels & global observables
    # =========================================================================
    fig, axes = plt.subplots(1, 3, figsize=(7.65, 2.66))
    fig.subplots_adjust(wspace=0.345, top=0.875, bottom=0.185, left=0.078, right=0.988)

    # (a) Six-channel collapse onto n * gamma_eff
    ax = axes[0]
    n_ch = e7b_ch[0]["n_circuits"]
    style_sm_ax(ax, "a", r"Retained-site TV ($d = 8,\ w = 1$)", log_y=True)
    ch_styles = [
        ("depolarizing",         r"Depolarization ($q = 1/2$)",         BLUE,   "o", False),
        ("amp_damping",          r"Amplitude damping ($q = 1$)",        ORANGE, "s", True),
        ("gen_amp_damping_s08",  r"Generalized AD ($q = 0.8$)",         PLUM,   "D", False),
        ("tilted_ad_pi3",        r"Tilted AD ($\theta = \pi/3$)",       TEAL,   "^", True),
        ("pauli_x_p",            r"Bit flip ($\gamma_{\rm eff} = 2p$)", NAVY,   "v", False),
        ("z_dephasing",          r"Pure $Z$ dephasing",                 SLATE,  "X", False),
    ]
    for cname, lbl, col, mk, hol in ch_styles:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 1]
        xs = [r["n_gamma_eff"] for r in rows]
        ys = [r["tv_ret_mean"] for r in rows]
        ses = [r["tv_ret_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, lw=1.15))
    ax.text(0.965, 0.94, f"{n_ch} circuits", transform=ax.transAxes, ha="right", va="top",
            fontsize=7.6, color=SLATE)
    ax.set_ylim(0.022, 0.52)
    ax.set_xlim(-0.45, 8.45)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Effective replacements $n\gamma_{\rm eff}$", labelpad=3.2)
    ax.set_ylabel(r"Retained-site TV $D_{\rm ret}$", labelpad=3.0)
    ax.legend(loc="lower left", fontsize=7.3, handlelength=1.4, labelspacing=0.18,
              handletextpad=0.36, frameon=False)

    # (b) Output TV distances (w=2)
    ax = axes[1]
    style_sm_ax(ax, "b", r"Output TV ($d = 8,\ w = 2$)", log_y=True)
    for cname, field, lbl, col, mk, hol, ls in [
        ("z_dephasing",         "tv_out", r"Pure $Z$ dephasing",           TEAL,   "X", False, ":"),
        ("amp_damping",         "tv_ret", r"$D_{\rm ret}$ (AD)",           SLATE,  "o", False, "--"),
        ("amp_damping",         "tv_out", r"Amplitude damping ($q = 1$)",  ORANGE, "s", True,  "-"),
        ("gen_amp_damping_s08", "tv_out", r"Generalized AD ($q = 0.8$)",   PLUM,   "D", False, "-"),
        ("depolarizing",        "tv_out", r"Depolarization / bit flip",    BLUE,   "^", False, "-"),
    ]:
        rows = [r for r in e7b_ch if r["channel"] == cname and r["w"] == 2]
        xs = [16.0 * r["gamma"] for r in rows]
        ys = [r[f"{field}_mean"] for r in rows]
        ses = [r[f"{field}_se"] for r in rows]
        ax.errorbar(xs, ys, yerr=ses, label=lbl, **eb_kwargs(col, mk, hollow=hol, ls=ls))
    ax.set_ylim(2.9e-3, 0.48)
    ax.set_xlim(-0.45, 8.45)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Noise parameter $n g$", labelpad=3.2)
    ax.set_ylabel(r"Output TV $D_{\rm out}$", labelpad=3.0)
    ax.legend(loc="lower left", fontsize=7.35, handlelength=1.45, labelspacing=0.19,
              handletextpad=0.38, frameon=False)

    # (c) Global nonfactorizing observables
    ax = axes[2]
    style_sm_ax(ax, "c", r"Global observables ($d = 8,\ w = 2$)", log_y=True)
    ad2 = [r for r in e4c if r["channel"] == "amp_damping" and r["w"] == 2]
    dp2 = [r for r in e4c if r["channel"] == "depolarizing" and r["w"] == 2]
    ngs = [r["ng"] for r in ad2]
    ax.errorbar(ngs, [2.0 * r["tv_mean"] for r in ad2], yerr=[2.0 * r["tv_se"] for r in ad2],
                label=r"$2D_{\rm out}$ (AD)", **eb_kwargs(SLATE, "o", hollow=False, ls="--"))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in ad2], yerr=[r["bias_pair_se"] for r in ad2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (AD)", **eb_kwargs(ORANGE, "s", hollow=True))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in ad2], yerr=[r["bias_mag_se"] for r in ad2],
                label=r"$|\Delta\langle f_{\rm maj}\rangle|$ (AD)", **eb_kwargs(PLUM, "D", hollow=False))
    ax.errorbar(ngs, [r["bias_mag_mean"] for r in dp2], yerr=[r["bias_mag_se"] for r in dp2],
                label=r"$|\Delta\langle f_{\rm maj}\rangle|$ (Depol.)", **eb_kwargs(BLUE, "^", hollow=False))
    ax.errorbar(ngs, [r["bias_pair_mean"] for r in dp2], yerr=[r["bias_pair_se"] for r in dp2],
                label=r"$|\Delta\langle f_{\rm pair}\rangle|$ (Depol.)", **eb_kwargs(TEAL, "v", hollow=True))
    ax.text(0.965, 0.94, "64 circuits", transform=ax.transAxes, ha="right", va="top",
            fontsize=7.6, color=SLATE)
    ax.set_ylim(5.0e-5, 1.80)
    ax.set_xlim(-0.45, 8.45)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Mean replacements $n\gamma$", labelpad=3.2)
    ax.set_ylabel("Mean bias and TV bound", labelpad=3.0)
    ax.legend(loc="center left", bbox_to_anchor=(0.01, 0.60), fontsize=7.2,
              handlelength=1.45, labelspacing=0.15, handletextpad=0.38, frameon=False)

    _save_both(fig, fig_dir, "fig_channels.pdf", "fig_channels.png")
    plt.close(fig)

    print("Saved three vector PDFs (fig_window.pdf, fig_losses.pdf, fig_channels.pdf) and 300-DPI PNGs in", fig_dir)


if __name__ == "__main__":
    main()
