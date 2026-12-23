"""Exact column-sweep tensor-network cut-width generator (CPU / pure Python, no GPU required).

Computes the exact light-cone-pruned double-layer column-sweep cut width (measured in
binary tensor legs crossing between adjacent columns, i.e., log2(bond dimension chi),
with 4 binary legs per crossing two-qubit gate: ket-in, ket-out, bra-in, bra-out)
for BOTH:
  - worst-case interior bulk rows (max over all interior target rows r in [w, L-2],
    preferring windows [r-w, r] centered near (L-1)/2, where the backward light cone
    expands both upward and downward up to w + 1 + 2d rows),
  - bottom boundary row (r = L - 1, where the light cone is clipped on the bottom edge).

Verifies SM Eq. (S5): cut width is strictly independent of lattice side L once L exceeds
the strip height, so column-by-column contraction scales polynomially in n = L^2.
"""
from __future__ import annotations

import json
import os
from pathlib import Path


def four_matching_layers(ny: int, nx: int, depth: int) -> list[list[tuple[int, int]]]:
    layers: list[list[tuple[int, int]]] = []
    for layer in range(depth):
        pairs: list[tuple[int, int]] = []
        mode = layer % 4
        if mode < 2:
            parity = mode
            for r in range(ny):
                for c in range(parity, nx - 1, 2):
                    u = r * nx + c
                    pairs.append((u, u + 1))
        else:
            parity = mode - 2
            for r in range(parity, ny - 1, 2):
                for c in range(nx):
                    u = r * nx + c
                    pairs.append((u, u + nx))
        layers.append(pairs)
    return layers


def compute_column_sweep_cut(
    L: int,
    depth: int,
    w: int,
    target_row: int,
    target_col: int,
) -> dict[str, int]:
    layers = four_matching_layers(L, L, depth)
    target = target_row * L + target_col
    start_row = max(0, target_row - w)
    measured = set(range(start_row * L, target + 1))

    active_cone = set(measured)
    kept_gates: list[list[tuple[int, int]]] = [[] for _ in range(depth)]
    for l in range(depth - 1, -1, -1):
        new_cone = set(active_cone)
        for u, v in layers[l]:
            if u in active_cone or v in active_cone:
                kept_gates[l].append((u, v))
                new_cone.add(u)
                new_cone.add(v)
        active_cone = new_cone

    n_tensors = (
        2 * len(active_cone)
        + 2 * sum(len(lg) for lg in kept_gates)
        + 2 * len(measured)
        + (len(active_cone) - len(measured))
    )
    active_rows = len({q // L for q in active_cone})

    ket_wire = {q: f"k_{q}_0" for q in active_cone}
    bra_wire = {q: f"b_{q}_0" for q in active_cone}
    ket_step = {q: 0 for q in active_cone}
    bra_step = {q: 0 for q in active_cone}

    t_cols: list[int] = []
    t_inds: list[list[str]] = []
    for q in sorted(active_cone):
        col = q % L
        t_cols.append(col); t_inds.append([ket_wire[q]])
        t_cols.append(col); t_inds.append([bra_wire[q]])
    for l in range(depth):
        for u, v in kept_gates[l]:
            col = min(u % L, v % L)
            ket_step[u] += 1; ket_step[v] += 1
            ku, kv = f"k_{u}_{ket_step[u]}", f"k_{v}_{ket_step[v]}"
            t_cols.append(col); t_inds.append([ku, kv, ket_wire[u], ket_wire[v]])
            ket_wire[u], ket_wire[v] = ku, kv

            bra_step[u] += 1; bra_step[v] += 1
            bu, bv = f"b_{u}_{bra_step[u]}", f"b_{v}_{bra_step[v]}"
            t_cols.append(col); t_inds.append([bu, bv, bra_wire[u], bra_wire[v]])
            bra_wire[u], bra_wire[v] = bu, bv
    for q in sorted(active_cone):
        col = q % L
        if q in measured:
            t_cols.append(col); t_inds.append([ket_wire[q]])
            t_cols.append(col); t_inds.append([bra_wire[q]])
        else:
            t_cols.append(col); t_inds.append([ket_wire[q], bra_wire[q]])

    ind_cols: dict[str, set[int]] = {}
    for col, inds in zip(t_cols, t_inds):
        for ind in inds:
            ind_cols.setdefault(ind, set()).add(col)

    max_cut = 0
    for c in range(L - 1):
        cut = sum(1 for cols in ind_cols.values() if min(cols) <= c and max(cols) > c)
        if cut > max_cut:
            max_cut = cut

    return {
        "col_sweep_cut_bits": max_cut,
        "active_rows": active_rows,
        "n_tensors": n_tensors,
    }


def main() -> None:
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    Ls = [6, 8, 10, 12, 16, 20]
    specs = [
        (4, 1), (4, 2), (4, 3),
        (6, 1), (6, 2),
        (8, 1), (8, 2),
    ]
    records: list[dict] = []
    for depth, w in specs:
        for L in Ls:
            # 1. Bottom boundary row (r = L - 1, light cone clipped on bottom edge)
            last_stats = compute_column_sweep_cut(L, depth, w, L - 1, L // 2)
            # 2. Worst-case interior bulk row across all interior rows r in [w, L-2],
            #    tie-breaking toward windows [r-w, r] centered near (L-1)/2.
            cand_rows = list(range(w, L - 1)) or [min(w, L - 1)]
            center_r = 0.5 * (L - 1 + w)
            bulk_best = None
            bulk_row = cand_rows[0]
            for r_c in cand_rows:
                st = compute_column_sweep_cut(L, depth, w, r_c, L // 2)
                if bulk_best is None or (
                    st["col_sweep_cut_bits"],
                    st["active_rows"],
                    st["n_tensors"],
                    -abs(r_c - center_r),
                ) > (
                    bulk_best["col_sweep_cut_bits"],
                    bulk_best["active_rows"],
                    bulk_best["n_tensors"],
                    -abs(bulk_row - center_r),
                ):
                    bulk_best = st
                    bulk_row = r_c
            assert bulk_best is not None
            records.append({
                "depth": depth,
                "w": w,
                "L": L,
                "n": L * L,
                "col_sweep_cut": last_stats["col_sweep_cut_bits"],
                "last_row_cut_bits": last_stats["col_sweep_cut_bits"],
                "last_row_active_rows": last_stats["active_rows"],
                "n_tensors": last_stats["n_tensors"],
                "bulk_row": bulk_row,
                "bulk_cut_bits": bulk_best["col_sweep_cut_bits"],
                "bulk_active_rows": bulk_best["active_rows"],
                "bulk_n_tensors": bulk_best["n_tensors"],
            })

    out_path = out_dir / "exp3b_col_sweep_cuts.json"
    with out_path.open("w") as f:
        json.dump(records, f, indent=2)
    print(f"Wrote {len(records)} exact column-sweep cut records (boundary & interior bulk) to {out_path}")
    for depth, w in specs:
        pts = [r for r in records if r["depth"] == depth and r["w"] == w]
        b_cuts = [r["bulk_cut_bits"] for r in pts]
        l_cuts = [r["last_row_cut_bits"] for r in pts]
        print(f"  d={depth} w={w}: last_row_cut_bits={l_cuts} | bulk_cut_bits={b_cuts}")


if __name__ == "__main__":
    main()
