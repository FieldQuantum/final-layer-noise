"""Check the fixed numerical inputs used by S10. No circuit experiments are run."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import runpy
from statistics import fmean
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESULTS = ROOT / "numerics" / "results"
REV = "af5aa4067b8bfbf5a12fdc90b8c0da9ac92f3e54"


def load(name):
    return json.loads((RESULTS / (name + ".json")).read_text(encoding="utf-8"))


def provenance(git):
    manifest = json.loads((HERE / "reference.json").read_text(encoding="utf-8"))
    assert manifest["revision"] == REV
    assert len(manifest["files"]) == 20
    for path, item in manifest["files"].items():
        payload = (ROOT / path).read_bytes()
        assert hashlib.sha256(payload).hexdigest() == item["sha256"], path
        if git:
            original = subprocess.check_output(["git", "show", REV + ":" + item["source"]], cwd=ROOT)
            assert original == payload, path
    print("15 JSON summaries and 5 figure PDFs match", REV, "(Git)" if git else "(manifest)")


def line(xs, ys):
    """Ordinary least squares with the centered formula proved in EmpiricalFit."""
    mx, my = fmean(xs), fmean(ys)
    slope = math.fsum((x - mx) * (y - my) for x, y in zip(xs, ys)) / math.fsum(
        (x - mx)**2 for x in xs)
    intercept = my - slope * mx
    rss = math.fsum((y - intercept - slope * x)**2 for x, y in zip(xs, ys))
    return slope, intercept, 1 - rss / math.fsum((y - my)**2 for y in ys)


def runtime():
    rows = load("exp8a_runtime_v100")["records"]
    width = runpy.run_path(str(HERE / "cuts_check.py"))["width"]
    assert len(rows) == len({(r["row_regime"], r["depth"], r["w"], r["L"]) for r in rows}) == 90
    skipped = []
    for r in rows:
        side, depth, w = r["L"], r["depth"], r["w"]
        assert r["n"] == side**2
        assert r["col_sweep_cut_bits"] == width(side, depth, w, r["target_row"])
        t = r["site_gpu_time_ms"]
        if t is None:
            assert r["est_full_sample_sec"] is None and r["contraction_width_log2"] > 27
            skipped.append((r["row_regime"], depth, w, side))
        else:
            assert t > 0 and r["contraction_width_log2"] <= 27
            assert math.isclose(r["est_full_sample_sec"], t * side**2 / 1000, rel_tol=1e-13)
    assert skipped == [("interior_bulk", 6, 2, side) for side in (12, 16, 20)]
    print("90 benchmark geometries, 87 recorded times, 3 above the timing width cap")
    forecasts = []
    for w, slope, minutes, peak in [(1, 3.26, 6.0, 17), (2, 3.99, 7.3, 18), (3, 4.80, 8.9, 20)]:
        bulk = [r for r in rows if (r["row_regime"], r["depth"], r["w"]) == ("interior_bulk", 4, w)]
        fit = [r for r in bulk if r["L"] >= 10]
        assert [r["L"] for r in fit] == [10, 12, 16, 20, 24, 28, 32, 40, 48]
        assert max(r["contraction_width_log2"] for r in bulk) == peak
        a, b, r2 = line([r["L"] for r in fit], [r["site_gpu_time_ms"] for r in fit])
        assert round(a, 2) == slope and r2 > .9995
        assert round(fit[-1]["est_full_sample_sec"] / 60, 1) == minutes
        prediction = (b + a * math.sqrt(5000)) * 5000 / 60000
        forecasts.append(round(prediction, 1))
        print(f"d=4 w={w}  slope={a:.6f}  R²={r2:.7f}  5000-site estimate={prediction:.2f} min")
    assert forecasts == [19.3, 23.4, 28.4]
    last, = [r for r in rows if (r["row_regime"], r["depth"], r["w"], r["L"]) == ("last_row", 4, 1, 48)]
    assert round(last["est_full_sample_sec"] / 60, 1) == 4.7


def crossing(xs, ys, target, *, log_axis=False):
    """First bracketing pair. The logical rate plot also takes logs of the abscissa."""
    if ys[0] <= target:
        return xs[0]
    if ys[-1] > target:
        return None
    i = next(i for i, y in enumerate(ys) if y <= target)
    x0, x1, y0, y1 = xs[i - 1], xs[i], ys[i - 1], ys[i]
    assert x0 < x1 and 0 < y1 <= target < y0
    if log_axis and x0 == 0:
        return x1 * (target - y0) / (y1 - y0)
    frac = math.log(target / y0) / math.log(y1 / y0)
    assert 0 <= frac <= 1
    return x0 * (x1 / x0)**frac if log_axis else x0 + frac * (x1 - x0)


def windows():
    narrow = load("exp6_haar_192_200q")["24x8_d6_hi"]
    wide = load("exp8b_haar192_wide_windows")
    small = load("exp3a_haar_large")["16x6_d4"]
    assert narrow["k_list"] == wide["k_list"] and wide["windows"] == list(range(12, 23, 2))
    for k in wide["k_list"]:
        for field in ("mean", "se"):
            assert abs(narrow["by_k"][str(k)][field]["12"] - wide["by_k"][str(k)][field]["12"]) < 1e-12
    points = {}
    for first, extra, goals in [(narrow, wide, (.05, .03, .02)), (small, small, (.03,))]:
        n = first["n"]
        ws = sorted(set(first["windows"]) | set(extra["windows"]))
        for k in first["k_list"]:
            if not k:
                continue
            cells = [(first if w in first["windows"] else extra)["by_k"][str(k)] for w in ws]
            assert all(row["n_circuits"] == (64 if n == 192 else 32) for row in cells)
            for goal in goals:
                def estimate(sign):
                    vals = [max(1e-12, row["mean"][str(w)] + sign * row["se"][str(w)])
                            for row, w in zip(cells, ws)]
                    return crossing(ws, vals, goal)
                low, mid, high = map(estimate, (-1, 0, 1))
                if None in (low, mid, high):
                    continue
                assert low <= mid <= high

                def cost(width):
                    bits = 20 + 8 * width if first["depth"] == 6 else 16 + 4 * width
                    return 16 * n * 2**bits
                points[n, goal, k] = (mid, cost(mid), cost(low), cost(high))
    for k, decade in ((4, 22), (8, 17)):
        w, flops, lo, hi = points[192, .05, k]
        assert round(math.log10(flops)) == decade
        print(f"Fig. 4a  k={k}  γ={k}/192  w*={w:.8f}  FLOPs={flops:.7g}  ±SE range [{lo:.6g}, {hi:.6g}]")
    assert len(points) == 26
    print(f"Fig. 4a  {len(points)} points bracketed including both error bars")


def distance(target, factor, gate):
    return next(d for d in range(3, 75, 2)
                if (d if gate else 1) * .03 / factor**((d + 1) // 2) <= target)


def qec():
    j = load("exp8c_qec_midcircuit_clifford")
    assert j["Ls"] == [16, 20, 24, 28, 32, 40, 48, 64]
    assert (j["depth"], j["w"]) == (10, 8)
    for gate in (True, False):
        label = "data" if gate else "readout_only_data"
        p = "p_gate_L" if gate else "p_ro_flip_L"
        c = "c_scaled" if gate else "c_ro_gamma"
        targets = {}
        for side in j["Ls"]:
            n = side**2
            row = j[label][f"L{side}"]
            assert (row["n_L"], row["depth"], row["w"]) == (n, 10, 8)
            pts = row["curves"]
            assert [pt[c] for pt in pts] == j["c_tots" if gate else "c_ros"]
            for pt in pts:
                rate = pt[c] / ((10 if gate else 2) * n)
                assert pt[p] == rate == pt["p_ro_flip_L"]
                if gate:
                    assert row["n_gates"] == 5 * side * (side - 1)
                    assert pt["expected_gate_faults"] == rate * row["n_gates"]
                else:
                    assert pt["gamma_ro_L"] == 2 * rate
                cnt = pt["n_circuits"]
                assert cnt == ((2048 if side <= 32 else 1024 if side <= 48 else 512)
                               if gate else (2048 if side <= 48 else 1024))
                units = 2 * cnt * pt["tv_ub_mean"]
                assert units.is_integer() and units >= pt["n_nonzero"]
                assert (units == 0) == (pt["n_nonzero"] == 0)
            star = crossing([t[p] for t in pts], [t["tv_ub_mean"] for t in pts], .1, log_axis=True)
            assert math.isclose(star, row[p + "_star_tv010"], rel_tol=1e-13)
            targets[n] = star
        scaled = fmean(n * pstar for n, pstar in targets.items())
        assert round(scaled, 3 if gate else 2) == (.255 if gate else 1.45)
        print(f"Fig. 4b–c  {p}  8 crossings  mean n·p*={scaled:.9f}  4096-site p*={targets[4096]:.9g}")
        if gate:
            assert f"{targets[4096]:.1e}" == "6.0e-05"
        for factor, expected in ([(2.14, 25), (10, 7)] if gate else [(10, 3)]):
            ds = [distance(pt, factor, gate) for pt in targets.values()]
            assert ds[-1] == distance(scaled / 4096, factor, gate) == expected
            print(f"  Λ={factor}  odd distances={ds}  physical qubits at n=4096={2 * ds[-1]**2 * 4096:,}")


def curves():
    c = load("exp4a_clifford_highstat")["L32_d8"]
    j = c["windows"].index(12)
    table = {int(k): v["tv_ub_mean"][j] for k, v in c["by_k"].items()}
    assert (round(table[0], 3), round(table[4], 4)) == (.372, .0342)
    assert 2 * c["n_circuits"] * table[8] == 1 and table[16] == 0
    s = load("exp5a_scaling_ultra")
    vals = lambda key: [round(s["data"][f"L{L}"]["regimes"][key]["tv_ub"]["mean"][1], 4)
                        for L in s["Ls"]]
    assert (min(vals("k=4")), max(vals("k=4"))) == (.0269, .0327)
    assert (vals("bern_1logn")[0], vals("bern_1logn")[-1]) == (.0271, .0059)
    strips = load("exp6_haar_192_200q")
    slopes = []
    for dataset, w in [(load("exp7a_haar_deep_d8"), "6"), (strips, "4")]:
        for data in dataset.values():
            xs = data["k_list"]
            ys = [math.log(data["by_k"][str(k)]["mean"][w]) for k in xs]
            assert all(a > b for a, b in zip(ys, ys[1:]))
            slopes.append(-line(xs, ys)[0])
    assert [round(a, 2) for a in slopes] == [.28, .25, .08, .08]
    mech = strips["24x8_d6_hi"]["mechanism_w3"]
    assert round(mech["0"]["one_per_2x2"]["mean"], 4) == .1004
    for name, mu, se in [("one_per_2x2", .0640, .0009), ("random_in_C", .0646, .0009),
                         ("whole_2x2", .0433, .0007)]:
        assert [round(mech["8"][name][k], 4) for k in ("mean", "se")] == [mu, se]
    cov = load("exp7b_haar_cov_128c")
    assert [round(cov[f"R=5|k={k}"]["mean"], 4) for k in [0, 8]] == [.0570, .0071]
    one = load("exp7b_single_site_512c")
    a, b, d = (one[f"E_norm_{k}"] for k in ("h", "single", "TV_full_block"))
    assert round(100 * (a - b) / (a - d), 1) == 34.9
    print("S10  Clifford summaries, loss protocols and strip slopes", [round(v, 6) for v in slopes])
    for source, w, var in [("exp7b_channels_256c", 2, "tv_out_mean"),
                           ("exp7b_kraus_verify_3x4", 1, "tv_out_kraus_mean")]:
        tv = {(v["channel"], v["gamma"]): v[var] for v in load(source) if v["w"] == w}
        for g in {g for _, g in tv}:
            u, v, z = [tv[key, g] for key in ("depolarizing", "gen_amp_damping_s08", "amp_damping")]
            if g:
                assert u < v < z
            else:
                assert max(u, v, z) - min(u, v, z) < 1e-12
    bias, = [r for r in load("exp4c_exact_cor2")
             if (r["ng"], r["w"], r["channel"]) == (8, 2, "amp_damping")]
    assert round(2 * bias["tv_mean"], 4) == .0292
    assert [round(bias[k], 5) for k in ("bias_pair_mean", "bias_mag_mean")] == [.00066, .00024]
    print("S10  Matched readout ordering and pair/majority biases")


def lean_data():
    """Compare archive entries with the exact rational inputs checked by Lean."""
    from fractions import Fraction
    checks = ["import Paper.EmpiricalTable", "import Paper.EmpiricalParity", "import Paper.EmpiricalQEC",
              "open Paper.Empirical"]

    def check(expr, value):
        q = Fraction(value)
        checks.append(f"example : ({expr} : ℚ) = {q.numerator} / {q.denominator} := by decide +kernel")

    for r in load("exp3b_col_sweep_cuts"):
        d, w, side = (int(r[k]) for k in ("depth", "w", "L"))
        if (d, w) == (8, 2):  # This setting is absent from the printed table.
            continue
        s = f".d{d}w{w}"
        check(f"↑(Cuts.bulkCount {side} {s})", r["bulk_cut_bits"])
        check(f"↑(Cuts.count {side} {side - 1} {s})", r["last_row_cut_bits"])
    rates = json.loads((RESULTS / "exp8c_qec_midcircuit_clifford.json").read_text(), parse_float=Fraction)
    for side in rates["Ls"]:
        row = f"(QEC.table .l{int(side)})"
        p = rates["data"][f"L{side}"]["p_gate_L_star_tv010"]
        q = rates["readout_only_data"][f"L{side}"]["p_ro_flip_L_star_tv010"]
        check(f"↑{row}.side", side)
        check(f"{row}.gate", p)
        check(f"{row}.readout", q)
        check(f"↑{row}.d214", distance(p, Fraction(214, 100), True))
        check(f"↑{row}.d10", distance(p, Fraction(10), True))
    assert len(checks) == 4 + 72 + 40
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                   cwd=ROOT / "lean", input="\n".join(checks) + "\n", text=True, check=True)
    print("112 integer and rational comparisons with Lean passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", action="store_true", help="compare bytes with the pinned local Git objects")
    parser.add_argument("--lean", action="store_true", help="check exact Lean inputs after building the library")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Assertions must remain enabled")
    provenance(args.git)
    runtime()
    windows()
    qec()
    curves()
    if args.lean:
        lean_data()


if __name__ == "__main__":
    main()
