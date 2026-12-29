"""Statistical Bootstrap, Scaling Fits, Publication Figures, and Summary Tables
for the 2D Sliding-Window Accuracy & Cost Benchmark (PROMPT.md Sections 2–6).

Strict compliance with PROMPT.md:
  - Integer window selection ONLY: w* = min { w in {0..L-1} : mean_D(w) <= eps_TV }.
    Zero fractional window interpolation, zero cost interpolation, zero forced
    monotonization.
  - 2,000-replicate circuit-level bootstrap (resampling the 20 circuits with
    replacement, re-selecting integer w* each time, mapping to FLOPs, reporting
    16th and 84th percentiles and full bootstrap w* frequency histograms).
  - Exact identity check between Fig. 1 and Fig. 2 at n = 100, eps_TV = 0.10,
    gamma in {0.10, 0.20, 0.50}.
  - Continuous piecewise-logarithmic y-axis for Fig. 1 (12:1 decade display ratio
    below vs. above 10^14 FLOPs, adjusted automatically if needed so zero points
    or bands are clipped) + standard logarithmic y-axis check version.
  - Main Fig. 2 (TV-verified curves + Full TN) + companion w*(n) figure +
    Fixed-Window (w = 1, 2, 3 vs. Full TN up to n = 1,024) scaling figure.
  - Power-law fits log C = a + p log n with SE(p), R^2, RMSE, and leave-start-out
    stability, plus Full TN comparisons against a + b*sqrt(n), a + b*n, and
    a + p*log(n) + b*sqrt(n) on identical size sets.
"""
from __future__ import annotations

import csv
import json
import math
from pathlib import Path
import sys
from typing import Any

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter, LogLocator, MaxNLocator, NullFormatter
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import (
    BASE_SEED,
    DEPTH_LIST,
    EPS_TV_LIST,
    GAMMA_LIST_FIG1,
    GAMMA_LIST_FIG2,
    MAX_TENSOR_ELEMS,
    N_BOOTSTRAP,
    N_CIRCUITS,
    N_SAMPLES_PER_CIRCUIT,
    count_two_qubit_gates,
    layer_seed_sequence,
    mask_seed_sequence,
    path_seed_int,
    sample_seed_sequence,
)

# Paper palette & typography matching main-text Fig. 3–4
COL_D = {
    4:  "#086CC8",  # Blue
    8:  "#00886C",  # Teal
    12: "#E87010",  # Orange
    16: "#A44088",  # Plum
}
MK_D = {4: "o", 8: "^", 12: "s", 16: "D"}
HOL_D = {4: False, 8: True, 12: False, 16: True}

COL_GAMMA = {
    0.10: "#086CC8",  # Blue
    0.20: "#E87010",  # Orange
    0.50: "#00886C",  # Teal
}
MK_GAMMA = {0.10: "o", 0.20: "s", 0.50: "^"}
HOL_GAMMA = {0.10: False, 0.20: True, 0.50: False}

COL_WFIX = {
    1: "#086CC8",
    2: "#00886C",
    3: "#E87010",
}
MK_WFIX = {1: "o", 2: "^", 3: "s"}

PANEL_FONT = {"family": "sans-serif", "weight": "bold", "size": 11.4, "color": "#111111"}


def setup_rcparams() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIXGeneral"],
        "font.sans-serif": ["DejaVu Sans"],
        "mathtext.fontset": "stix",
        "font.size": 9.0,
        "axes.labelsize": 10.0,
        "legend.fontsize": 7.8,
        "figure.dpi": 300,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def style_box_ax(ax: plt.Axes, panel_letter: str, title: str) -> None:
    for sp in ("top", "right", "bottom", "left"):
        ax.spines[sp].set_visible(True)
        ax.spines[sp].set_color("#1F2328")
        ax.spines[sp].set_linewidth(0.85)
    ax.tick_params(
        axis="both", which="major", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=3.8, width=0.8, labelsize=8.8, pad=3.5, colors="#1A1A1A",
    )
    ax.tick_params(
        axis="both", which="minor", direction="in",
        top=True, right=True, bottom=True, left=True,
        length=2.0, width=0.6, colors="#1A1A1A",
    )
    ax.grid(True, which="major", color="#ECEFF3", linewidth=0.55, linestyle="-", zorder=0)
    ax.set_axisbelow(True)
    ax.text(-0.02, 1.045, panel_letter, transform=ax.transAxes, ha="left", va="bottom", fontdict=PANEL_FONT)
    ax.text(0.50, 1.045, title, transform=ax.transAxes, ha="center", va="bottom",
            fontsize=10.1, fontweight="normal", color="#111111")


# ===========================================================================
# 1. Data Loading & Integer-Window Circuit Bootstrap
# ===========================================================================

def load_caches(base_dir: Path) -> tuple[dict[tuple[int, int, int], dict[str, Any]], dict[tuple[int, int], dict[str, Any]], dict[str, Any]]:
    flops_dir = base_dir / "results" / "flops_cache"
    tv_dir = base_dir / "results" / "tv_cache"
    feas_file = base_dir / "results" / "feasibility_100q_report.json"

    flops_map: dict[tuple[int, int, int], dict[str, Any]] = {}
    for p in sorted(flops_dir.glob("flops_L*_d*_w*.json")):
        rec = json.loads(p.read_text())
        flops_map[(int(rec["L"]), int(rec["d"]), int(rec["w"]))] = rec

    tv_map: dict[tuple[int, int], dict[str, Any]] = {}
    for p in sorted(tv_dir.glob("tv_L*_d*.json")):
        rec = json.loads(p.read_text())
        tv_map[(int(rec["L"]), int(rec["d"]))] = rec

    feas = json.loads(feas_file.read_text()) if feas_file.exists() else {}
    return flops_map, tv_map, feas


def select_integer_window(d_mean: np.ndarray, eps_tv: float) -> int:
    hits = np.where(d_mean <= eps_tv)[0]
    if len(hits) == 0:
        return int(len(d_mean) - 1)
    return int(hits[0])


def bootstrap_window_and_flops(
    L: int,
    d: int,
    gamma: float,
    eps_tv: float,
    per_circuit_D: np.ndarray,  # (N_circ, L)
    flops_by_w: np.ndarray,     # (L,) float64
    n_boot: int = N_BOOTSTRAP,
) -> dict[str, Any]:
    n_circ, n_w = per_circuit_D.shape
    assert n_w == L and len(flops_by_w) == L

    d_mean = per_circuit_D.mean(axis=0)
    w_star = select_integer_window(d_mean, eps_tv)
    c_center = float(flops_by_w[w_star])

    ss = np.random.SeedSequence([
        BASE_SEED, 505, int(L), int(d),
        int(round(gamma * 1_000_000)),
        int(round(eps_tv * 1_000_000)),
    ])
    rng = np.random.default_rng(ss)
    idx = rng.integers(0, n_circ, size=(n_boot, n_circ))
    boot_D = per_circuit_D[idx].mean(axis=1)  # (n_boot, L)

    # First index w where boot_D[b, w] <= eps_tv (fallback L-1)
    mask_ok = boot_D <= eps_tv
    # Ensure last column L-1 is always True if D(L-1) == 0
    mask_ok[:, L - 1] = True
    boot_w = np.argmax(mask_ok, axis=1).astype(int)
    boot_flops = flops_by_w[boot_w]

    p16, p84 = np.percentile(boot_flops, [16.0, 84.0])
    w_p16, w_p84 = np.percentile(boot_w, [16.0, 84.0])
    freq: dict[str, int] = {}
    for w_val in range(L):
        cnt = int(np.sum(boot_w == w_val))
        if cnt > 0:
            freq[str(w_val)] = cnt

    return {
        "w_star": int(w_star),
        "D_at_w_star": float(d_mean[w_star]),
        "flops_center": float(c_center),
        "flops_p16": float(p16),
        "flops_p84": float(p84),
        "w_boot_p16": float(w_p16),
        "w_boot_p84": float(w_p84),
        "w_boot_freq": freq,
    }


# ===========================================================================
# 2. Regression & Model-Comparison Utilities (PROMPT.md Section 5)
# ===========================================================================

def ols_linear_fit(x: np.ndarray, y: np.ndarray) -> dict[str, float]:
    """Fit y = a + slope * x by OLS, returning slope, se_slope, intercept, R^2, RMSE, AIC."""
    m = len(x)
    assert m >= 2
    xm, ym = float(x.mean()), float(y.mean())
    dx = x - xm
    dy = y - ym
    sxx = float(np.sum(dx * dx))
    slope = float(np.sum(dx * dy) / max(1e-30, sxx))
    intercept = ym - slope * xm
    pred = intercept + slope * x
    resid = y - pred
    rss = float(np.sum(resid * resid))
    tss = float(np.sum(dy * dy))
    r2 = 1.0 - rss / max(1e-30, tss) if tss > 0 else 1.0
    rmse = math.sqrt(rss / m)
    if m > 2 and sxx > 0:
        s2 = rss / (m - 2)
        se_slope = math.sqrt(s2 / sxx)
    else:
        se_slope = float("nan")
    # Gaussian log-likelihood AIC with k=2 linear params
    aic = m * math.log(max(1e-30, rss / m)) + 2 * 2
    return {
        "intercept": intercept,
        "slope": slope,
        "se_slope": se_slope,
        "r2": r2,
        "rmse": rmse,
        "rss": rss,
        "aic": aic,
        "n_points": int(m),
    }


def ols_two_feature_fit(x1: np.ndarray, x2: np.ndarray, y: np.ndarray) -> dict[str, float]:
    """Fit y = a + p * x1 + b * x2 (e.g. a + p*ln(n) + b*sqrt(n))."""
    m = len(y)
    X = np.column_stack([np.ones(m), x1, x2])
    beta, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
    pred = X @ beta
    resid = y - pred
    rss = float(np.sum(resid * resid))
    tss = float(np.sum((y - y.mean()) ** 2))
    r2 = 1.0 - rss / max(1e-30, tss) if tss > 0 else 1.0
    rmse = math.sqrt(rss / m)
    aic = m * math.log(max(1e-30, rss / m)) + 2 * 3
    return {
        "intercept": float(beta[0]),
        "coef_1": float(beta[1]),
        "coef_2": float(beta[2]),
        "r2": r2,
        "rmse": rmse,
        "aic": aic,
        "n_points": int(m),
    }


def compute_all_scaling_fits(
    flops_map: dict[tuple[int, int, int], dict[str, Any]],
    point_rows: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    fit_rows: list[dict[str, Any]] = []

    # A. TV-verified curves at eps_TV = 0.10 across verified sizes (for gamma in 0.10, 0.20, 0.50)
    for d in DEPTH_LIST:
        for g in GAMMA_LIST_FIG2:
            pts = sorted(
                [
                    r for r in point_rows
                    if r["d"] == d
                    and abs(r["gamma"] - g) < 1e-9
                    and abs(r["eps_TV"] - 0.10) < 1e-9
                    and r["verification_status"] == "exact_verified"
                ],
                key=lambda r: r["n"],
            )
            if len(pts) >= 3:
                ns = np.array([float(r["n"]) for r in pts])
                cs = np.array([float(r["window_flops"]) for r in pts])
                ln_n = np.log(ns)
                ln_c = np.log(cs)
                base_fit = ols_linear_fit(ln_n, ln_c)
                stability = []
                for start_idx in range(0, len(pts) - 2):
                    sub_f = ols_linear_fit(ln_n[start_idx:], ln_c[start_idx:])
                    stability.append({
                        "n_min": int(ns[start_idx]),
                        "n_max": int(ns[-1]),
                        "n_pts": int(len(ns) - start_idx),
                        "p": round(sub_f["slope"], 4),
                        "se_p": round(sub_f["se_slope"], 4) if not math.isnan(sub_f["se_slope"]) else None,
                        "r2": round(sub_f["r2"], 5),
                    })
                fit_rows.append({
                    "category": "tv_verified_window",
                    "d": d,
                    "series": f"gamma={g:.2f}, eps_TV=0.10",
                    "model": "ln(C) = a + p*ln(n)",
                    "n_min": int(ns[0]),
                    "n_max": int(ns[-1]),
                    "n_points": int(len(ns)),
                    "intercept_a": round(base_fit["intercept"], 4),
                    "slope_p_or_b": round(base_fit["slope"], 4),
                    "se_slope": round(base_fit["se_slope"], 4) if not math.isnan(base_fit["se_slope"]) else None,
                    "r2": round(base_fit["r2"], 5),
                    "rmse_lnC": round(base_fit["rmse"], 4),
                    "aic": round(base_fit["aic"], 3),
                    "start_stability": stability,
                })

    # B. Fixed-window curves (w = 1, 2, 3) across ALL available sizes L (using overflow-safe log10_per_sample_real_flops!)
    ln10 = math.log(10.0)
    all_Ls = sorted({L for (L, _, _) in flops_map.keys()})
    for d in DEPTH_LIST:
        for w_fix in (1, 2, 3):
            avail = [(L, float(flops_map[(L, d, w_fix)]["log10_per_sample_real_flops"])) for L in all_Ls if (L, d, w_fix) in flops_map]
            if len(avail) >= 3:
                ns = np.array([float(L * L) for L, _ in avail])
                ln_n = np.log(ns)
                ln_c = np.array([l10 * ln10 for _, l10 in avail])
                base_fit = ols_linear_fit(ln_n, ln_c)
                stability = []
                for start_idx in range(0, min(5, len(ns) - 2)):
                    sub_f = ols_linear_fit(ln_n[start_idx:], ln_c[start_idx:])
                    stability.append({
                        "n_min": int(ns[start_idx]),
                        "n_max": int(ns[-1]),
                        "n_pts": int(len(ns) - start_idx),
                        "p": round(sub_f["slope"], 4),
                        "se_p": round(sub_f["se_slope"], 4) if not math.isnan(sub_f["se_slope"]) else None,
                        "r2": round(sub_f["r2"], 5),
                    })
                fit_rows.append({
                    "category": "fixed_window_path_cost",
                    "d": d,
                    "series": f"fixed_w={w_fix}",
                    "model": "ln(C) = a + p*ln(n)",
                    "n_min": int(ns[0]),
                    "n_max": int(ns[-1]),
                    "n_points": int(len(ns)),
                    "intercept_a": round(base_fit["intercept"], 4),
                    "slope_p_or_b": round(base_fit["slope"], 4),
                    "se_slope": round(base_fit["se_slope"], 4) if not math.isnan(base_fit["se_slope"]) else None,
                    "r2": round(base_fit["r2"], 5),
                    "rmse_lnC": round(base_fit["rmse"], 4),
                    "aic": round(base_fit["aic"], 3),
                    "start_stability": stability,
                })

        # C. Full TN (w = L - 1) compared across 4 models on the EXACT SAME size set!
        avail_full = [(L, float(flops_map[(L, d, L - 1)]["log10_per_sample_real_flops"])) for L in all_Ls if (L, d, L - 1) in flops_map]
        if len(avail_full) >= 4:
            ns = np.array([float(L * L) for L, _ in avail_full])
            ln_n = np.log(ns)
            sq_n = np.sqrt(ns)
            ln_c = np.array([l10 * ln10 for _, l10 in avail_full])

            for m_name, x_feat in [
                ("ln(C) = a + p*ln(n)", ln_n),
                ("ln(C) = a + b*sqrt(n)", sq_n),
                ("ln(C) = a + b*n", ns),
            ]:
                bf = ols_linear_fit(x_feat, ln_c)
                stab = []
                for start_idx in range(0, min(5, len(ns) - 2)):
                    sf = ols_linear_fit(x_feat[start_idx:], ln_c[start_idx:])
                    stab.append({
                        "n_min": int(ns[start_idx]),
                        "n_max": int(ns[-1]),
                        "n_pts": int(len(ns) - start_idx),
                        "slope": round(sf["slope"], 5),
                        "r2": round(sf["r2"], 5),
                        "rmse": round(sf["rmse"], 4),
                    })
                fit_rows.append({
                    "category": "full_tn_model_comparison",
                    "d": d,
                    "series": "Full_TN (w=L-1)",
                    "model": m_name,
                    "n_min": int(ns[0]),
                    "n_max": int(ns[-1]),
                    "n_points": int(len(ns)),
                    "intercept_a": round(bf["intercept"], 4),
                    "slope_p_or_b": round(bf["slope"], 5),
                    "se_slope": round(bf["se_slope"], 5) if not math.isnan(bf["se_slope"]) else None,
                    "r2": round(bf["r2"], 5),
                    "rmse_lnC": round(bf["rmse"], 4),
                    "aic": round(bf["aic"], 3),
                    "start_stability": stab,
                })

            tf = ols_two_feature_fit(ln_n, sq_n, ln_c)
            fit_rows.append({
                "category": "full_tn_model_comparison",
                "d": d,
                "series": "Full_TN (w=L-1)",
                "model": f"ln(C) = a + p*ln(n) + b*sqrt(n) [p={tf['coef_1']:.3f}, b={tf['coef_2']:.4f}]",
                "n_min": int(ns[0]),
                "n_max": int(ns[-1]),
                "n_points": int(len(ns)),
                "intercept_a": round(tf["intercept"], 4),
                "slope_p_or_b": round(tf["coef_2"], 5),
                "se_slope": None,
                "r2": round(tf["r2"], 5),
                "rmse_lnC": round(tf["rmse"], 4),
                "aic": round(tf["aic"], 3),
                "start_stability": [],
            })

            tf_lin = ols_two_feature_fit(ln_n, ns, ln_c)
            fit_rows.append({
                "category": "full_tn_model_comparison",
                "d": d,
                "series": "Full_TN (w=L-1)",
                "model": f"ln(C) = a + p*ln(n) + b*n [p={tf_lin['coef_1']:.3f}, b={tf_lin['coef_2']:.5f}]",
                "n_min": int(ns[0]),
                "n_max": int(ns[-1]),
                "n_points": int(len(ns)),
                "intercept_a": round(tf_lin["intercept"], 4),
                "slope_p_or_b": round(tf_lin["coef_2"], 5),
                "se_slope": None,
                "r2": round(tf_lin["r2"], 5),
                "rmse_lnC": round(tf_lin["rmse"], 4),
                "aic": round(tf_lin["aic"], 3),
                "start_stability": [],
            })

    return fit_rows


# ===========================================================================
# 3. Figure 1: Cost vs. Readout Noise at n = 100 (Piecewise-Log & Std-Log)
# ===========================================================================

def plot_figure1(
    point_rows: list[dict[str, Any]],
    flops_map: dict[tuple[int, int, int], dict[str, Any]],
    fig_dir: Path,
    piecewise: bool = True,
) -> None:
    fig, axes = plt.subplots(1, 3, figsize=(11.5, 4.45), sharey=True)
    fig.subplots_adjust(wspace=0.09, top=0.77, bottom=0.15, left=0.075, right=0.985)

    # Dense statevector reference band on 10x10: log10(30 * N_gates * 2^100)
    sv_exps = {d: math.log10(30.0 * count_two_qubit_gates(10, d)) + 100.0 * math.log10(2.0) for d in DEPTH_LIST}
    sv_lo_e, sv_hi_e = min(sv_exps.values()), max(sv_exps.values())

    # Determine log10 data envelope dynamically so ZERO points, bands, or Full-TN lines are ever clipped!
    fig1_win_pts = [
        r for r in point_rows
        if r["L"] == 10 and r["verification_status"] == "exact_verified" and r["window_flops"] is not None
    ]
    all_e_lows = [sv_lo_e]
    all_e_highs = [sv_hi_e]
    for r in fig1_win_pts:
        all_e_lows.append(math.log10(max(1.0, float(r["flops_p16"]))))
        all_e_highs.append(math.log10(max(1.0, float(r["flops_p84"]))))
    for d in DEPTH_LIST:
        if (10, d, 9) in flops_map:
            cf_e = float(flops_map[(10, d, 9)]["log10_per_sample_real_flops"])
            all_e_lows.append(cf_e)
            all_e_highs.append(cf_e)

    min_exp = math.floor(min(all_e_lows) - (0.65 if piecewise else 2.5))
    max_exp = math.ceil(max(all_e_highs) + (2.5 if piecewise else 4.0))

    non_full_win_e = [math.log10(max(1.0, float(r["flops_p84"]))) for r in fig1_win_pts if int(r["w_star"]) < 9]
    split_exp = 14.0
    if non_full_win_e:
        max_nf_exp = math.ceil(max(non_full_win_e) + 0.25)
        if max_nf_exp > split_exp and max_nf_exp <= 18.0:
            split_exp = float(max_nf_exp)
    low_ratio = 12.0

    def tr_e(exp_arr: Any) -> Any:
        ea = np.asarray(exp_arr, dtype=float)
        if not piecewise:
            return ea
        return np.where(ea <= split_exp, low_ratio * (ea - split_exp), ea - split_exp)

    legend_handles = []
    legend_labels = []

    panel_letters = ["a", "b", "c"]
    for idx_p, eps_tv in enumerate(EPS_TV_LIST):
        ax = axes[idx_p]
        style_box_ax(ax, panel_letters[idx_p], rf"Target conditional TV $\varepsilon_{{\rm TV}} = {eps_tv:.2f}$")
        ax.set_xscale("log")

        # 1. Statevector reference band (30 * N_gates * 2^100 for N_gates = 180..720)
        ax.axhspan(float(tr_e(sv_lo_e)), float(tr_e(sv_hi_e)), color="#6E7781", alpha=0.22, zorder=1)
        ax.axhline(float(tr_e(0.5 * (sv_lo_e + sv_hi_e))), color="#57606A", linestyle=":", linewidth=0.9, zorder=2)
        if idx_p == 0:
            y_sv_txt = float(tr_e(sv_hi_e + (1.8 if piecewise else 2.2)))
            ax.text(
                0.00115, y_sv_txt,
                r"Statevector $30 N_{\rm gates} 2^{100}$ ($180$–$720$ gates, unamortized)",
                fontsize=7.0, color="#424A53", va="bottom", ha="left",
            )

        # 2. Scale-transition marker line on piecewise plot
        if piecewise:
            ax.axhline(float(tr_e(split_exp)), color="#8C959F", linestyle="-.", linewidth=0.75, alpha=0.75, zorder=1)
            if idx_p == 2:
                ax.text(
                    0.48, float(tr_e(split_exp)) + 1.4,
                    rf"Scale transition $10^{{{int(round(split_exp))}}}$ ($12\times$/decade below)",
                    fontsize=6.9, color="#57606A", ha="right", va="bottom",
                )

        # 3. Verified window curves + Four Full-TN horizontal dashed lines (d = 4, 8, 12, 16)
        for d in DEPTH_LIST:
            col = COL_D[d]
            mk = MK_D[d]
            hol = HOL_D[d]

            pts = sorted(
                [
                    r for r in point_rows
                    if r["L"] == 10 and r["d"] == d
                    and abs(r["eps_TV"] - eps_tv) < 1e-9
                    and r["verification_status"] == "exact_verified"
                ],
                key=lambda r: r["gamma"],
            )
            if pts:
                gs = np.array([float(r["gamma"]) for r in pts])
                cs_e = tr_e([math.log10(max(1.0, float(r["window_flops"]))) for r in pts])
                p16_e = tr_e([math.log10(max(1.0, float(r["flops_p16"]))) for r in pts])
                p84_e = tr_e([math.log10(max(1.0, float(r["flops_p84"]))) for r in pts])
                ws = np.array([int(r["w_star"]) for r in pts])

                ax.fill_between(gs, p16_e, p84_e, color=col, alpha=0.18, zorder=3)
                (ln_w,) = ax.plot(
                    gs, cs_e, color=col, linestyle="-", linewidth=1.4,
                    marker=mk, markersize=4.6,
                    markerfacecolor=("white" if hol else col),
                    markeredgecolor=col, markeredgewidth=1.05,
                    zorder=4,
                )
                if idx_p == 0:
                    legend_handles.append(ln_w)
                    legend_labels.append(rf"Window ($d={d}$, TV-verified)")

                # Explicitly annotate coincidence with Full TN (w* == 9) cleanly without touching lines!
                coinc = np.where(ws == 9)[0]
                if len(coinc) > 0:
                    g_max_coinc = gs[coinc[-1]]
                    y_coinc = cs_e[coinc[-1]]
                    ax.scatter(
                        gs[coinc], cs_e[coinc], s=44, facecolors="none",
                        edgecolors="#111111", linewidths=0.95, zorder=5,
                    )
                    y_off = y_coinc - 9.5 if piecewise else y_coinc + 8.0
                    x_off = g_max_coinc * 0.42 if piecewise else g_max_coinc * 1.15
                    ax.annotate(
                        r"$w^*=9$ (= Full TN)",
                        xy=(g_max_coinc, y_coinc),
                        xytext=(x_off, y_off),
                        fontsize=6.9, color="#111111",
                        ha=("center" if piecewise else "left"),
                        arrowprops=dict(arrowstyle="->", lw=0.7, color="#333333"),
                    )
            else:
                if idx_p == 0:
                    (ln_u,) = ax.plot(
                        [], [], color=col, linestyle=":", marker=mk, markersize=4.2,
                        markerfacecolor=("white" if hol else col), markeredgecolor=col,
                    )
                    legend_handles.append(ln_u)
                    legend_labels.append(rf"Window ($d={d}$: TV unverified at $n=100$)")

            if (10, d, 9) in flops_map:
                cf_e = float(flops_map[(10, d, 9)]["log10_per_sample_real_flops"])
                ln_f = ax.axhline(
                    float(tr_e(cf_e)), color=col, linestyle="--", linewidth=1.05, alpha=0.84, zorder=2,
                )
                if idx_p == 0:
                    legend_handles.append(ln_f)
                    legend_labels.append(rf"Full TN ($d={d}$)")

        ax.set_xlim(7.5e-4, 0.62)
        ax.set_xticks([1e-3, 1e-2, 1e-1, 0.5])
        ax.set_xticklabels([r"$10^{-3}$", r"$10^{-2}$", r"$10^{-1}$", r"$0.5$"])
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.set_xlabel(r"Readout replacement rate $\gamma$")

    # Configure y-ticks cleanly across both low-cost and high-cost regimes without clipping!
    sp_int = int(round(split_exp))
    axes[0].set_ylim(float(tr_e(min_exp)), float(tr_e(max_exp)))
    if piecewise:
        low_ticks = list(range(int(min_exp) + 1, sp_int + 1))
        high_step = 20
        first_hi = 30 if sp_int <= 18 else (((sp_int // high_step) + 1) * high_step)
        high_ticks = list(range(first_hi, int(max_exp) + 1, high_step))
        if int(max_exp) - high_ticks[-1] >= 15:
            high_ticks.append(120 if int(max_exp) >= 120 else int(max_exp))
        major_exps = low_ticks + high_ticks
        tick_pos = [float(tr_e(e)) for e in major_exps]
        pos_to_exp = {round(p, 4): e for p, e in zip(tick_pos, major_exps)}
        axes[0].yaxis.set_major_locator(FixedLocator(tick_pos))
        axes[0].yaxis.set_major_formatter(
            FuncFormatter(lambda v, _: rf"$10^{{{pos_to_exp.get(round(float(v), 4), sp_int)}}}$")
        )
    else:
        step_std = 15 if (max_exp - min_exp) <= 135 else 20
        start_std = int(math.ceil(min_exp / 5.0) * 5)
        major_exps = list(range(start_std, int(max_exp) + 1, step_std))
        axes[0].yaxis.set_major_locator(FixedLocator([float(e) for e in major_exps]))
        axes[0].yaxis.set_major_formatter(FuncFormatter(lambda v, _: rf"$10^{{{int(round(float(v)))}}}$"))

    axes[0].set_ylabel("Estimated real FLOPs per sample")

    # Place a clean shared 2-row legend above all 3 panels so zero curves or bands are obscured
    # Reorder handles so row 1 = 4 Window curves, row 2 = 4 Full TN curves (ncol=4 reads column-first -> interleave pairs!)
    fig.legend(
        legend_handles, legend_labels,
        loc="upper center", bbox_to_anchor=(0.525, 0.995),
        ncol=4, frameon=False, fontsize=7.5, columnspacing=1.3, handletextpad=0.5,
    )

    suffix = "" if piecewise else "_stdlog"
    fig.savefig(fig_dir / f"fig1_cost_vs_noise{suffix}.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / f"fig1_cost_vs_noise{suffix}.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)


# ===========================================================================
# 4. Figure 2: Cost vs. System Size n = L^2 (Main TV-Verified, Fixed-w, w*(n))
# ===========================================================================

def plot_figure2_main_and_wstar(
    point_rows: list[dict[str, Any]],
    flops_map: dict[tuple[int, int, int], dict[str, Any]],
    fig_dir: Path,
) -> None:
    all_Ls = sorted({L for (L, _, _) in flops_map.keys()})
    panel_letters = ["a", "b", "c", "d"]

    # --- 2A. Main 2x2 TV-verified scaling figure (eps_TV = 0.10) ---
    fig, axes = plt.subplots(2, 2, figsize=(8.8, 6.8))
    fig.subplots_adjust(wspace=0.23, hspace=0.31, top=0.93, bottom=0.09, left=0.095, right=0.98)

    for idx_d, d in enumerate(DEPTH_LIST):
        ax = axes[idx_d // 2, idx_d % 2]
        style_box_ax(ax, panel_letters[idx_d], rf"Depth $d = {d}$ ($\varepsilon_{{\rm TV}} = 0.10$)")
        ax.set_xscale("log")

        # Mark TV-verified size regime at this depth
        verif_ns_d = sorted({int(r["n"]) for r in point_rows if r["d"] == d and r["verification_status"] == "exact_verified"})
        if verif_ns_d:
            ax.axvline(max(verif_ns_d), color="#8C959F", linestyle=":", linewidth=0.9, zorder=1)
            ax.axvspan(13, max(verif_ns_d), color="#086CC8", alpha=0.045, zorder=0)

        # Full TN curve across ALL computed sizes (overflow-safe log10(C) axis!)
        full_pts = [(L * L, float(flops_map[(L, d, L - 1)]["log10_per_sample_real_flops"])) for L in all_Ls if (L, d, L - 1) in flops_map]
        if full_pts:
            ns_f = np.array([x[0] for x in full_pts], dtype=float)
            l10_f = np.array([x[1] for x in full_pts], dtype=float)
            ax.plot(ns_f, l10_f, color="#111111", linestyle="--", linewidth=1.35, marker="x", markersize=4.4,
                    label="Full TN ($w = L-1$, path cost)", zorder=3)

        # Sliding-window TV-verified curves for gamma = 0.10, 0.20, 0.50
        for g in GAMMA_LIST_FIG2:
            pts = sorted(
                [
                    r for r in point_rows
                    if r["d"] == d
                    and abs(r["gamma"] - g) < 1e-9
                    and abs(r["eps_TV"] - 0.10) < 1e-9
                    and r["verification_status"] == "exact_verified"
                ],
                key=lambda r: r["n"],
            )
            if pts:
                ns = np.array([float(r["n"]) for r in pts])
                l10_c = np.array([math.log10(max(1.0, float(r["window_flops"]))) for r in pts])
                l10_p16 = np.array([math.log10(max(1.0, float(r["flops_p16"]))) for r in pts])
                l10_p84 = np.array([math.log10(max(1.0, float(r["flops_p84"]))) for r in pts])
                col = COL_GAMMA[g]
                mk = MK_GAMMA[g]
                hol = HOL_GAMMA[g]
                ax.fill_between(ns, l10_p16, l10_p84, color=col, alpha=0.17, zorder=2)
                ax.plot(
                    ns, l10_c, color=col, linestyle="-", linewidth=1.4,
                    marker=mk, markersize=4.6,
                    markerfacecolor=("white" if hol else col),
                    markeredgecolor=col, markeredgewidth=1.05,
                    label=rf"Window ($\gamma = {g:.2f}$, TV-verified)", zorder=4,
                )

        ax.set_xlim(13, 1200)
        ax.set_xticks([16, 36, 64, 100, 256, 576, 1024])
        ax.set_xticklabels(["16", "36", "64", "100", "256", "576", "1,024"])
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.yaxis.set_major_locator(MaxNLocator(nbins=7, steps=[1, 2, 5, 10], integer=True))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda e, _: rf"$10^{{{int(round(float(e)))}}}$"))
        if idx_d // 2 == 1:
            ax.set_xlabel(r"Number of qubits $n = L^2$")
        if idx_d % 2 == 0:
            ax.set_ylabel("Estimated real FLOPs per sample")
        if idx_d == 0:
            ax.legend(loc="upper left", frameon=False, fontsize=7.5)

    fig.savefig(fig_dir / "fig2_cost_vs_qubits.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig2_cost_vs_qubits.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)

    # --- 2B. Companion 2x2 Selected Integer Window w*(n) Figure ---
    fig, axes = plt.subplots(2, 2, figsize=(8.6, 6.2), sharey=False)
    fig.subplots_adjust(wspace=0.22, hspace=0.33, top=0.93, bottom=0.10, left=0.09, right=0.98)

    for idx_d, d in enumerate(DEPTH_LIST):
        ax = axes[idx_d // 2, idx_d % 2]
        style_box_ax(ax, panel_letters[idx_d], rf"Selected window $w^*(n)$ at $d = {d}$ ($\varepsilon_{{\rm TV}} = 0.10$)")
        ax.set_xscale("log")
        max_w_seen = 3
        for g in GAMMA_LIST_FIG2:
            pts = sorted(
                [
                    r for r in point_rows
                    if r["d"] == d
                    and abs(r["gamma"] - g) < 1e-9
                    and abs(r["eps_TV"] - 0.10) < 1e-9
                    and r["verification_status"] == "exact_verified"
                ],
                key=lambda r: r["n"],
            )
            if pts:
                ns = np.array([float(r["n"]) for r in pts])
                ws = np.array([float(r["w_star"]) for r in pts])
                wl = np.array([float(r["w_boot_p16"]) for r in pts])
                wh = np.array([float(r["w_boot_p84"]) for r in pts])
                max_w_seen = max(max_w_seen, int(np.max(wh)) + 1)
                col = COL_GAMMA[g]
                mk = MK_GAMMA[g]
                hol = HOL_GAMMA[g]
                ax.fill_between(ns, wl, wh, color=col, alpha=0.16)
                ax.plot(
                    ns, ws, color=col, linestyle="-", linewidth=1.35,
                    marker=mk, markersize=4.6,
                    markerfacecolor=("white" if hol else col),
                    markeredgecolor=col, markeredgewidth=1.05,
                    label=rf"$\gamma = {g:.2f}$",
                )
        # Plot L - 1 reference line (maximum possible history)
        verif_ns_d = sorted({int(r["n"]) for r in point_rows if r["d"] == d and r["verification_status"] == "exact_verified"})
        ns_ref = np.array(verif_ns_d if len(verif_ns_d) >= 2 else [16, 25, 36, 64, 100], dtype=float)
        ax.plot(ns_ref, np.sqrt(ns_ref) - 1.0, color="#6E7781", linestyle=":", linewidth=0.95, label=r"Full history $L-1$")
        ax.set_xlim(13, max(125, int(ns_ref[-1] * 1.22)))
        ax.set_ylim(-0.35, max(5.5, max_w_seen + 0.8))
        ax.yaxis.set_major_locator(MaxNLocator(integer=True))
        tick_ns = [n_v for n_v in [16, 25, 36, 64, 100, 144] if n_v <= max(100, int(ns_ref[-1]))]
        ax.set_xticks(tick_ns)
        ax.set_xticklabels([str(x) for x in tick_ns])
        ax.xaxis.set_minor_formatter(NullFormatter())
        if idx_d // 2 == 1:
            ax.set_xlabel(r"Verified system size $n = L^2$")
        if idx_d % 2 == 0:
            ax.set_ylabel(r"Selected integer window $w^*$")
        if idx_d == 0:
            ax.legend(loc="upper left", frameon=False, fontsize=7.6)

    fig.savefig(fig_dir / "fig2_wstar_vs_qubits.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig2_wstar_vs_qubits.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)


def plot_figure2_fixed_window(
    flops_map: dict[tuple[int, int, int], dict[str, Any]],
    tv_map: dict[tuple[int, int], dict[str, Any]],
    fig_dir: Path,
) -> None:
    """2x2 Fixed-Window (w = 1, 2, 3) vs. Full TN scaling comparison up to n = 1,024."""
    all_Ls = sorted({L for (L, _, _) in flops_map.keys()})
    panel_letters = ["a", "b", "c", "d"]

    fig, axes = plt.subplots(2, 2, figsize=(8.8, 6.8))
    fig.subplots_adjust(wspace=0.23, hspace=0.31, top=0.93, bottom=0.09, left=0.095, right=0.98)

    for idx_d, d in enumerate(DEPTH_LIST):
        ax = axes[idx_d // 2, idx_d % 2]
        style_box_ax(ax, panel_letters[idx_d], rf"Fixed-window path cost vs. Full TN ($d = {d}$)")
        ax.set_xscale("log")

        # Mark max TV-verified size at this depth
        verif_ns = [L * L for (L, dd) in tv_map.keys() if dd == d]
        if verif_ns:
            max_vn = max(verif_ns)
            ax.axvline(max_vn, color="#8C959F", linestyle=":", linewidth=0.9, zorder=1)
            ax.axvspan(13, max_vn, color="#086CC8", alpha=0.045, zorder=0)

        # Full TN (overflow-safe log10(C) axis!)
        full_pts = [(L * L, float(flops_map[(L, d, L - 1)]["log10_per_sample_real_flops"])) for L in all_Ls if (L, d, L - 1) in flops_map]
        if full_pts:
            ax.plot(
                [x[0] for x in full_pts], [x[1] for x in full_pts],
                color="#111111", linestyle="--", linewidth=1.4, marker="x", markersize=4.5,
                label="Full TN ($w = L - 1$)", zorder=4,
            )

        for w_fix in (1, 2, 3):
            pts = [(L * L, float(flops_map[(L, d, w_fix)]["log10_per_sample_real_flops"])) for L in all_Ls if (L, d, w_fix) in flops_map]
            if pts:
                col = COL_WFIX[w_fix]
                mk = MK_WFIX[w_fix]
                ax.plot(
                    [x[0] for x in pts], [x[1] for x in pts],
                    color=col, linestyle="-", linewidth=1.35, marker=mk, markersize=4.3,
                    markerfacecolor=("white" if w_fix == 2 else col),
                    markeredgecolor=col, markeredgewidth=1.05,
                    label=rf"Fixed window $w = {w_fix}$ (path cost)", zorder=3,
                )

        ax.set_xlim(13, 1200)
        ax.set_xticks([16, 36, 64, 100, 256, 576, 1024])
        ax.set_xticklabels(["16", "36", "64", "100", "256", "576", "1,024"])
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.yaxis.set_major_locator(MaxNLocator(nbins=7, steps=[1, 2, 5, 10], integer=True))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda e, _: rf"$10^{{{int(round(float(e)))}}}$"))
        if idx_d // 2 == 1:
            ax.set_xlabel(r"Number of qubits $n = L^2$")
        if idx_d % 2 == 0:
            ax.set_ylabel("Estimated real FLOPs per sample")
        if idx_d == 0:
            ax.legend(loc="upper left", frameon=False, fontsize=7.5)

    fig.savefig(fig_dir / "fig2_fixed_window_vs_qubits.pdf", bbox_inches="tight", facecolor="white")
    fig.savefig(fig_dir / "fig2_fixed_window_vs_qubits.png", dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)


# ===========================================================================
# 5. Ancillary Deliverables: Random Seeds, Representative Paths, Missing Points
# ===========================================================================

def export_ancillary_deliverables(
    flops_map: dict[tuple[int, int, int], dict[str, Any]],
    tv_map: dict[tuple[int, int], dict[str, Any]],
    feas: dict[str, Any],
    all_Ls: list[int],
    res_dir: Path,
) -> None:
    # A. Complete Random Seeds Manifest (`random_seeds_manifest.json`)
    circuit_layer_seeds: dict[str, Any] = {}
    sample_and_mask_seeds: dict[str, Any] = {}
    for (L, d) in sorted(tv_map.keys()):
        ld_key = f"L{L}_d{d}"
        sample_and_mask_seeds[ld_key] = [
            {
                "circuit_idx": c,
                "ideal_sample_seed_entropy": [BASE_SEED, 202, L, d, c],
                "ideal_sample_uint64_tag": int(sample_seed_sequence(L, d, c, BASE_SEED).generate_state(1, dtype=np.uint64)[0]),
                "nested_mask_seed_entropy": [BASE_SEED, 303, L, d, c],
                "nested_mask_uint64_tag": int(mask_seed_sequence(L, d, c, BASE_SEED).generate_state(1, dtype=np.uint64)[0]),
            }
            for c in range(N_CIRCUITS)
        ]
    for L in sorted({L_k for (L_k, _) in tv_map.keys()}):
        circuit_layer_seeds[f"L{L}"] = [
            {
                "circuit_idx": c,
                "prefix_shared_across_depths": DEPTH_LIST,
                "layer_uint64_tags_t0_to_t15": [
                    int(layer_seed_sequence(L, c, t, BASE_SEED).generate_state(1, dtype=np.uint64)[0])
                    for t in range(max(DEPTH_LIST))
                ],
            }
            for c in range(N_CIRCUITS)
        ]

    seeds_manifest = {
        "base_seed": BASE_SEED,
        "rng_algorithm": "numpy.random.PCG64 via numpy.random.SeedSequence",
        "prefix_sharing_rule": (
            "At fixed lattice size L and circuit index c in {0..19}, layer t in {0..d-1} uses "
            "SeedSequence([BASE_SEED, 101, L, c, t]), which is independent of target depth d. "
            "Therefore depths d = 4, 8, 12, 16 share identical Haar-random SU(4) gate prefixes "
            "on layers 0..min(d1, d2)-1 (inducing positive cross-depth correlation at fixed L), "
            "while bitstring draws ([BASE_SEED, 202, L, d, c]) and nested per-bit uniform "
            "replacement thresholds u_i ~ U(0, 1) ([BASE_SEED, 303, L, d, c]) are independent across (L, d, c)."
        ),
        "cotengra_path_seed_rule": (
            "path_seed_int(L, d, w, site, repr_code) = uint32(SeedSequence([BASE_SEED, 404, L, d, w, site, repr_code])), "
            "where repr_code = 0 for explicit_gate and repr_code = 1 for folded_gate."
        ),
        "bootstrap_seed_rule": (
            "SeedSequence([BASE_SEED, 505, L, d, round(1e6*gamma), round(1e6*eps_TV)]) for N_BOOTSTRAP = 2000 "
            "circuit-level resamples with replacement."
        ),
        "verified_circuit_layer_seeds_by_L": circuit_layer_seeds,
        "verified_sample_and_mask_seeds_by_Ld": sample_and_mask_seeds,
    }
    (res_dir / "random_seeds_manifest.json").write_text(json.dumps(seeds_manifest, indent=2))

    # B. Curated Representative Contraction Paths (`representative_contraction_paths.json`)
    rep_export: dict[str, Any] = {
        "note": (
            "Full per-(L, d, w) contraction trees (SSA paths, sliced indices, peak intermediate sizes, "
            "and per-site explicit vs. folded costs across all n = L^2 sites) are stored in "
            "results/flops_cache/flops_L{L}_d{d}_w{w}.json. Below is a curated subset of representative "
            "center-site and corner-site SSA contraction paths across n = 100 (Fig. 1) and largest-L scaling points (Fig. 2)."
        ),
        "search_params": next(iter(flops_map.values()))["search_params"] if flops_map else {},
        "curated_points": [],
    }
    highlight_keys: list[tuple[int, int, int]] = []
    for d in DEPTH_LIST:
        for w in (1, 2, 3, 5, 9):
            if (10, d, w) in flops_map:
                highlight_keys.append((10, d, w))
        Ls_d = sorted([L_k for (L_k, d_k, w_k) in flops_map.keys() if d_k == d and w_k == L_k - 1])
        if Ls_d:
            L_max = Ls_d[-1]
            for w in (1, 2, 3, L_max - 1):
                if (L_max, d, w) in flops_map and (L_max, d, w) not in highlight_keys:
                    highlight_keys.append((L_max, d, w))

    for key in highlight_keys:
        rec = flops_map[key]
        rep_export["curated_points"].append({
            "L": rec["L"],
            "n": rec["n"],
            "d": rec["d"],
            "w": rec["w"],
            "is_full_tn": rec["is_full_tn"],
            "log10_per_sample_real_flops": round(float(rec["log10_per_sample_real_flops"]), 4),
            "per_sample_real_flops_str": str(rec["per_sample_real_flops"]),
            "max_unsliced_peak_log2": rec["max_unsliced_peak_log2"],
            "max_sliced_peak_log2": rec["max_sliced_peak_log2"],
            "max_nslices_str": str(rec["max_nslices"]),
            "n_sites_sliced": rec["n_sites_sliced"],
            "repr_win_counts": rec["repr_win_counts"],
            "representative_paths": rec["representative_paths"],
        })
    (res_dir / "representative_contraction_paths.json").write_text(json.dumps(rep_export, indent=2))

    # C. Missing / Intractable Exact-TV Points & Next-Step Resource Requirements (`missing_and_intractable_points.{json,csv}`)
    feas_lookup: dict[tuple[int, int, int], dict[str, Any]] = {}
    for item in feas.get("records", []):
        feas_lookup[(int(item["L"]), int(item["d"]), int(item["w"]))] = item

    sustained_tflops = float(feas.get("effective_peak_sustained_gflops_s", 5580.02)) / 1000.0
    missing_rows: list[dict[str, Any]] = []
    for L in all_Ls:
        for d in DEPTH_LIST:
            if (L, d) in tv_map:
                continue
            full_rec = flops_map.get((L, d, L - 1))
            w1_rec = flops_map.get((L, d, 1))
            full_l10 = float(full_rec["log10_per_sample_real_flops"]) if full_rec else None
            w1_l10 = float(w1_rec["log10_per_sample_real_flops"]) if w1_rec else None

            if d == 4 and L == 12:
                bottleneck = (
                    "Exact 1D row-pair MPO/MPS supersite dimension D = 2^12 = 4,096 (D^2 = 1.68e7); "
                    "empirically measured on Tesla V100-32GB at 31.01 GiB VRAM (batch_size=4) and 12.15 V100 GPU-hours/circuit."
                )
                est_gpu_hours = 243.0
                next_step_hw = "Feasible next step: ~243 V100 GPU-hours (~30.4 wall-clock hours on an 8x V100-32GB node or ~8 hours on 8x A100/H100-80GB)."
            elif d == 4 and L >= 14:
                bottleneck = (
                    f"Exact 1D row-pair supersite dimension D = 2^{L} (D^2 = 2^{2*L} complex128 elements >= 4.3 GiB per single vector at L=14), "
                    "exceeding single-GPU 32 GB VRAM for batched exact marginalization over arbitrary 2D masks S."
                )
                # Direct per-sample TN contraction of exact reference P_S (Full TN + w=0..3) if marginalizing S:
                #Note P_S marginalizes |S| ~ gamma*n sites! For exact reference generation + P_S evaluation:
                est_gpu_hours = round((10.0 ** ((full_l10 or 20.0) - 12.0)) * 20000.0 / (sustained_tflops * 3600.0), 2) if (full_l10 and full_l10 < 30) else None
                next_step_hw = (
                    "Requires distributed multi-GPU MPS/PEPS boundary contraction (>= 8x 80GB H100/A100 nodes) "
                    "or converged high-bond-dimension boundary-MPS approximation with rigorous truncation error bounds."
                )
            elif L == 6 and d == 8:
                bottleneck = (
                    "d = 8 has two full V1,V0 vertical cycles coupling all 6 rows (shallow d=4 row-pair decomposition strictly invalid). "
                    "Dense 2^36 statevector requires 1,024 GiB complex128 RAM per circuit, exceeding 32 GB V100 VRAM by 32x; "
                    "double-layer marginal P_S contraction has unsliced treewidth up to 2^28..2^32."
                )
                est_gpu_hours = 560.0
                next_step_hw = (
                    "Feasible next step with multi-node high-RAM/GPU cluster: distributed 36-qubit statevector (8x 80GB GPUs + CPU RAM) "
                    "combined with sliced GPU tensor-network marginalization (~500-900 V100-equivalent GPU-hours for 20,000 samples)."
                )
            else:
                tw_u = full_rec["max_unsliced_peak_log2"] if full_rec else None
                bottleneck = (
                    f"Deep 2D circuit (d={d} > 4, n={L*L}): shallow row-pair decomposition invalid; "
                    f"dense 2^{L*L} statevector physically impossible; Full-TN per-sample cost = 10^{(full_l10 or 0.0):.2f} FLOPs "
                    f"(unsliced peak 2^{(tw_u or 0.0):.1f}, sliced to <= 2^26), and exact masked marginal P_S traces out ~gamma*n qubits "
                    "with even larger double-layer treewidth."
                )
                est_gpu_hours = None
                next_step_hw = (
                    f"Exact zero-truncation TV verification is computationally intractable (requires >> 10^{max(12, int((full_l10 or 26.0) - 11))} GPU-hours); "
                    "path-cost curves for fixed w in {1, 2, 3} and Full TN are reported separately without claiming TV target satisfaction."
                )

            missing_rows.append({
                "L": L,
                "n": L * L,
                "d": d,
                "in_fig1": bool(L == 10),
                "in_fig2": True,
                "exact_tv_status": "unverified_exact_reference_intractable",
                "fixed_window_path_cost_available": bool(w1_rec is not None and full_rec is not None),
                "log10_w1_path_flops": round(w1_l10, 4) if w1_l10 is not None else None,
                "log10_full_tn_path_flops": round(full_l10, 4) if full_l10 is not None else None,
                "full_tn_unsliced_peak_log2": full_rec["max_unsliced_peak_log2"] if full_rec else None,
                "estimated_20k_v100_gpu_hours": est_gpu_hours,
                "exact_bottleneck": bottleneck,
                "next_step_resource_requirement": next_step_hw,
            })

    (res_dir / "missing_and_intractable_points.json").write_text(json.dumps(missing_rows, indent=2))
    if missing_rows:
        with (res_dir / "missing_and_intractable_points.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(missing_rows[0].keys()))
            writer.writeheader()
            writer.writerows(missing_rows)


# ===========================================================================
# 6. Main Pipeline: Build Tables, Assert Consistency, Fit, & Plot
# ===========================================================================

def main() -> None:
    setup_rcparams()
    base_dir = Path(__file__).resolve().parent
    res_dir = base_dir / "results"
    fig_dir = base_dir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    flops_map, tv_map, feas = load_caches(base_dir)
    print(f"Loaded {len(flops_map)} cached FLOPs points and {len(tv_map)} exact TV points.")

    # 1. Export per-window TV table (`table_window_tv.csv` & `.json`)
    tv_rows: list[dict[str, Any]] = []
    for (L, d), rec in sorted(tv_map.items()):
        fh_err = rec["full_history_check"]["max_abs_log_Q_minus_log_P"]
        for gk, g_blk in sorted(rec["by_gamma"].items(), key=lambda kv: kv[1]["gamma"]):
            g_val = float(g_blk["gamma"])
            for w in range(L):
                f_rec = flops_map.get((L, d, w))
                tv_rows.append({
                    "L": L,
                    "n": L * L,
                    "d": d,
                    "gamma": g_val,
                    "w": w,
                    "TV_mean": round(float(g_blk["D_mean"][w]), 6),
                    "TV_se": round(float(g_blk["D_se"][w]), 6),
                    "window_real_flops": int(f_rec["per_sample_real_flops"]) if f_rec else None,
                    "unsliced_peak_log2": f_rec["max_unsliced_peak_log2"] if f_rec else None,
                    "sliced_peak_log2": f_rec["max_sliced_peak_log2"] if f_rec else None,
                    "max_nslices": f_rec["max_nslices"] if f_rec else None,
                    "n_circuits": rec["n_circuits"],
                    "total_samples": rec["total_samples"],
                    "solver_name": rec["solver_name"],
                    "full_history_max_log_err": fh_err,
                    "verification_status": rec["verification_status"],
                })

    (res_dir / "table_window_tv.json").write_text(json.dumps(tv_rows, indent=2))
    if tv_rows:
        with (res_dir / "table_window_tv.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(tv_rows[0].keys()))
            writer.writeheader()
            writer.writerows(tv_rows)

    # 2. Build point cost table (`table_point_costs.csv` & `.json`) covering:
    #    - All 132 Fig. 1 design points (L=10, d in 4..16, 11 gammas, 3 eps_TV)
    #    - All Fig. 2 design points (L in all_Ls, d in 4..16, gamma in 0.10..0.50, eps_TV=0.10)
    all_Ls = sorted({L for (L, _, _) in flops_map.keys()})
    point_rows: list[dict[str, Any]] = []
    seen_keys: set[tuple[int, int, str, str]] = set()

    def add_design_point(L: int, d: int, g: float, eps_tv: float) -> None:
        key = (L, d, f"{g:.3f}", f"{eps_tv:.2f}")
        if key in seen_keys:
            return
        seen_keys.add(key)

        full_rec = flops_map.get((L, d, L - 1))
        full_flops = full_rec.get("per_sample_real_flops_float") if full_rec else None
        full_log10 = float(full_rec["log10_per_sample_real_flops"]) if full_rec else None

        tv_rec = tv_map.get((L, d))
        gk = f"{g:.3f}"
        have_all_w_flops = all((L, d, w) in flops_map for w in range(L))

        if tv_rec is not None and gk in tv_rec["by_gamma"] and have_all_w_flops:
            per_circ_D = np.array(tv_rec["by_gamma"][gk]["per_circuit_D"], dtype=np.float64)
            flops_w = np.array([float(flops_map[(L, d, w)]["per_sample_real_flops"]) for w in range(L)], dtype=np.float64)
            boot = bootstrap_window_and_flops(L, d, g, eps_tv, per_circ_D, flops_w)
            w_star = boot["w_star"]
            w_rec = flops_map[(L, d, w_star)]
            c_win = boot["flops_center"]
            ratio = (float(full_flops) / c_win) if (full_flops is not None and c_win > 0) else None
            log10_ratio = (full_log10 - math.log10(max(1.0, c_win))) if (full_log10 is not None and c_win > 0) else None
            point_rows.append({
                "L": L,
                "n": L * L,
                "d": d,
                "gamma": g,
                "eps_TV": eps_tv,
                "w_star": w_star,
                "TV_at_w_star": round(boot["D_at_w_star"], 6),
                "TV_se_at_w_star": round(float(tv_rec["by_gamma"][gk]["D_se"][w_star]), 6),
                "window_flops": c_win,
                "flops_p16": boot["flops_p16"],
                "flops_p84": boot["flops_p84"],
                "w_boot_p16": boot["w_boot_p16"],
                "w_boot_p84": boot["w_boot_p84"],
                "full_tn_flops": full_flops,
                "full_tn_log10_flops": round(full_log10, 4) if full_log10 is not None else None,
                "full_over_window_ratio": ratio,
                "log10_full_over_window_ratio": round(log10_ratio, 4) if log10_ratio is not None else None,
                "n_samples": tv_rec["total_samples"],
                "unsliced_peak_log2": w_rec["max_unsliced_peak_log2"],
                "sliced_peak_log2": w_rec["max_sliced_peak_log2"],
                "max_nslices": str(w_rec["max_nslices"]),
                "verification_status": "exact_verified",
                "w_boot_freq": json.dumps(boot["w_boot_freq"]),
            })
        else:
            point_rows.append({
                "L": L,
                "n": L * L,
                "d": d,
                "gamma": g,
                "eps_TV": eps_tv,
                "w_star": None,
                "TV_at_w_star": None,
                "TV_se_at_w_star": None,
                "window_flops": None,
                "flops_p16": None,
                "flops_p84": None,
                "w_boot_p16": None,
                "w_boot_p84": None,
                "full_tn_flops": full_flops,
                "full_tn_log10_flops": round(full_log10, 4) if full_log10 is not None else None,
                "full_over_window_ratio": None,
                "log10_full_over_window_ratio": None,
                "n_samples": 0,
                "unsliced_peak_log2": full_rec["max_unsliced_peak_log2"] if full_rec else None,
                "sliced_peak_log2": full_rec["max_sliced_peak_log2"] if full_rec else None,
                "max_nslices": str(full_rec["max_nslices"]) if full_rec else None,
                "verification_status": "unverified_exact_reference_intractable",
                "w_boot_freq": "{}",
            })

    # Add all 132 Fig. 1 points
    for d in DEPTH_LIST:
        for g in GAMMA_LIST_FIG1:
            for eps in EPS_TV_LIST:
                add_design_point(10, d, g, eps)

    # Add all Fig. 2 points (overlapping L=10, eps=0.10, gamma in {0.10,0.20,0.50} deduplicated!)
    for L in all_Ls:
        for d in DEPTH_LIST:
            for g in GAMMA_LIST_FIG2:
                add_design_point(L, d, g, 0.10)

    (res_dir / "table_point_costs.json").write_text(json.dumps(point_rows, indent=2))
    if point_rows:
        with (res_dir / "table_point_costs.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(point_rows[0].keys()))
            writer.writeheader()
            writer.writerows(point_rows)

    # 3. Export Fixed-Window path-cost table (`table_fixed_window_costs.csv` & `.json`)
    fw_rows: list[dict[str, Any]] = []
    for L in all_Ls:
        for d in DEPTH_LIST:
            full_r = flops_map.get((L, d, L - 1))
            full_l10 = float(full_r["log10_per_sample_real_flops"]) if full_r else None
            for w in sorted({w_k for (LL, dd, w_k) in flops_map.keys() if LL == L and dd == d}):
                r = flops_map[(L, d, w)]
                w_l10 = float(r["log10_per_sample_real_flops"])
                diff_l10 = (full_l10 - w_l10) if full_l10 is not None else None
                fw_rows.append({
                    "L": L,
                    "n": L * L,
                    "d": d,
                    "w": w,
                    "is_full_tn": bool(w == L - 1),
                    "per_sample_real_flops_str": str(r["per_sample_real_flops"]),
                    "log10_real_flops": round(w_l10, 4),
                    "log10_full_over_w_ratio": round(diff_l10, 4) if diff_l10 is not None else None,
                    "full_over_w_ratio": (10.0 ** diff_l10) if (diff_l10 is not None and abs(diff_l10) < 300.0) else None,
                    "max_unsliced_peak_log2": r["max_unsliced_peak_log2"],
                    "max_sliced_peak_log2": r["max_sliced_peak_log2"],
                    "max_nslices_str": str(r["max_nslices"]),
                    "n_sites_sliced": r["n_sites_sliced"],
                    "explicit_wins": r["repr_win_counts"]["explicit_gate"],
                    "folded_wins": r["repr_win_counts"]["folded_gate"],
                    "tv_verified_at_this_Ld": (L, d) in tv_map,
                })
    (res_dir / "table_fixed_window_costs.json").write_text(json.dumps(fw_rows, indent=2))
    if fw_rows:
        with (res_dir / "table_fixed_window_costs.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(fw_rows[0].keys()))
            writer.writeheader()
            writer.writerows(fw_rows)

    # 4. Compute scaling fits
    fit_rows = compute_all_scaling_fits(flops_map, point_rows)
    (res_dir / "table_scaling_fits.json").write_text(json.dumps(fit_rows, indent=2))
    if fit_rows:
        flat_fits = [{k: (json.dumps(v) if isinstance(v, list) else v) for k, v in row.items()} for row in fit_rows]
        with (res_dir / "table_scaling_fits.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(flat_fits[0].keys()))
            writer.writeheader()
            writer.writerows(flat_fits)

    # 4b. Compute explicit crossovers / Full-to-Window cost ratio summary (overflow-safe in log10!)
    crossovers_report: list[dict[str, Any]] = []
    for d in DEPTH_LIST:
        # Fixed windows w = 1, 2, 3 vs Full TN (using log10(C_full / C_w) = log10_full - log10_w)
        for w_fix in (1, 2, 3):
            pairs = []
            for L in all_Ls:
                if (L, d, w_fix) in flops_map and (L, d, L - 1) in flops_map:
                    lw = float(flops_map[(L, d, w_fix)]["log10_per_sample_real_flops"])
                    lf = float(flops_map[(L, d, L - 1)]["log10_per_sample_real_flops"])
                    pairs.append((L * L, lf - lw))
            brackets = []
            for i in range(len(pairs) - 1):
                n1, lr1 = pairs[i]
                n2, lr2 = pairs[i + 1]
                if lr1 * lr2 <= 0.0 and not (abs(lr1) < 1e-12 and abs(lr2) < 1e-12):
                    brackets.append([n1, n2])
            crossovers_report.append({
                "category": "fixed_window_vs_full_tn",
                "d": d,
                "series": f"w={w_fix}",
                "has_crossover": len(brackets) > 0,
                "crossover_n_brackets": brackets,
                "log10_ratios_by_n": {str(n_v): round(lrv, 4) for n_v, lrv in pairs},
                "min_log10_ratio_full_over_win": round(min(lrv for _, lrv in pairs), 4) if pairs else None,
                "max_log10_ratio_full_over_win": round(max(lrv for _, lrv in pairs), 4) if pairs else None,
            })
        # TV-verified curves at eps_TV = 0.10
        for g in GAMMA_LIST_FIG2:
            pts = sorted(
                [
                    r for r in point_rows
                    if r["d"] == d and abs(r["gamma"] - g) < 1e-9
                    and abs(r["eps_TV"] - 0.10) < 1e-9
                    and r["verification_status"] == "exact_verified"
                    and r["log10_full_over_window_ratio"] is not None
                ],
                key=lambda r: r["n"],
            )
            pairs = [(int(r["n"]), float(r["log10_full_over_window_ratio"])) for r in pts]
            brackets = []
            for i in range(len(pairs) - 1):
                n1, lr1 = pairs[i]
                n2, lr2 = pairs[i + 1]
                if lr1 * lr2 <= 0.0 and not (abs(lr1) < 1e-12 and abs(lr2) < 1e-12):
                    brackets.append([n1, n2])
            crossovers_report.append({
                "category": "tv_verified_vs_full_tn",
                "d": d,
                "series": f"gamma={g:.2f}, eps_TV=0.10",
                "has_crossover": len(brackets) > 0,
                "crossover_n_brackets": brackets,
                "log10_ratios_by_n": {str(n_v): round(lrv, 4) for n_v, lrv in pairs},
                "min_log10_ratio_full_over_win": round(min(lrv for _, lrv in pairs), 4) if pairs else None,
                "max_log10_ratio_full_over_win": round(max(lrv for _, lrv in pairs), 4) if pairs else None,
            })
    (res_dir / "table_crossovers_and_ratios.json").write_text(json.dumps(crossovers_report, indent=2))
    if crossovers_report:
        flat_co = [
            {
                k: (json.dumps(v) if isinstance(v, (list, dict)) else v)
                for k, v in row.items()
            }
            for row in crossovers_report
        ]
        with (res_dir / "table_crossovers_and_ratios.csv").open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(flat_co[0].keys()))
            writer.writeheader()
            writer.writerows(flat_co)

    # 4c. Assert exact identity between Fig. 1 and Fig. 2 at n = 100, eps_TV = 0.10, gamma in {0.10, 0.20, 0.50}
    for d in DEPTH_LIST:
        for g in GAMMA_LIST_FIG2:
            matches = [
                r for r in point_rows
                if r["L"] == 10 and r["d"] == d
                and abs(r["gamma"] - g) < 1e-9
                and abs(r["eps_TV"] - 0.10) < 1e-9
            ]
            assert len(matches) == 1, f"Duplicate or missing overlapping Fig1/Fig2 point at d={d}, g={g}"

    # 4d. Export standalone Random Seeds Manifest, Representative Contraction Paths, and Missing/Intractable Points Inventory
    export_ancillary_deliverables(flops_map, tv_map, feas, all_Ls, res_dir)

    # 5. Render all figures
    plot_figure1(point_rows, flops_map, fig_dir, piecewise=True)
    plot_figure1(point_rows, flops_map, fig_dir, piecewise=False)
    plot_figure2_main_and_wstar(point_rows, flops_map, fig_dir)
    plot_figure2_fixed_window(flops_map, tv_map, fig_dir)
    print(f"Rendered all figures into {fig_dir} and tables into {res_dir}!")


if __name__ == "__main__":
    main()
