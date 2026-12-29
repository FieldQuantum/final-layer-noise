# Shorter proof of local suppression and joint defects

[SM PDF](SM.pdf) · [SM source](SM.tex) · [Depth note](depth/depth-bound.pdf) · [Depth source](depth/depth-bound.tex) · [Finite checks](depth/check_depth_550_600.py)

Packaged on 2026-12-24 at 18:13:09 (UTC+08:00). The starting point is the [standalone supplement](https://github.com/FieldQuantum/final-layer-noise/blob/aeab2251526fd643ceae8fd2e54e5da53652898a/paper/SM.tex) at [aeab2251](https://github.com/FieldQuantum/final-layer-noise/tree/aeab2251526fd643ceae8fd2e54e5da53652898a/paper/). References to Methods follow [the combined manuscript](https://github.com/FieldQuantum/final-layer-noise/blob/aeab2251526fd643ceae8fd2e54e5da53652898a/paper/combined/main_12_21.tex). The date is the source package time. Git records the separate commit time.

The qualitative proof closes in S4. For the new arguments, start on pp. 13–16 and compare Figs. S5 and S6 with the estimates. S9 on p. 31 gives the optional quantitative route.

## Lean handoff

The [Lean baseline](https://github.com/FieldQuantum/final-layer-noise/tree/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper) proves an existential depth threshold. Both replacement arguments below and the explicit thresholds await formalization. The links pin the declarations as they stood at f0589672.

| Target in the draft | Mathematical obligation | Closest existing declarations |
| --- | --- | --- |
| [S2.3 and S2.4](SM.tex#L606) | Charge a disagreement to the first update changing either endpoint. One changed site has at most four incident edges. Separately, each edge lies in at most four enlarged cells. Mixed cells and the intersecting row and column give at least $k/8$ disagreeing edges and $k/32$ unequal updates per period. | [Witness boxes](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/LocalGeometry.lean#L1254) · [StrictBoxes](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/FixedInterfaces.lean#L400) · [Sweep cost](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/FixedInterfaces.lean#L484) |
| [S3, one copy](SM.tex#L739) | Use an occupied block with an empty side neighbor. Grow the clipped pair to its first acceptable radius. Earlier tests depend only on the pattern inside the stopping rectangle. Prove the exact disjoint partition on Walsh characters before bounding its norm. | [Current defect definition](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/CoarseGrid.lean#L592) · [Cell tests](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/LocalEstimateConcrete.lean#L1696) |
| [S3, two copies](SM.tex#L788) | Assign a double hit to the first copy only. A largest residue class modulo five gives at least $\lvert W\rvert/25$ separated centers. Apply the one-copy estimate with the remaining averages acting last. | [Assignment](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/FixedInterfaces.lean#L794) · [Joint estimate](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/FixedInterfaces.lean#L809) · [Two-point bound](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/LocalEstimateConcrete.lean#L2390) |

The existing `StrictBoxes.apart` field requires disjoint boxes. The new incidence bound allows overlaps. Likewise, `defectBlocks` currently tests dense and sparse blocks. The new indicator uses only occupation and an empty side neighbor. A useful first milestone is a local joint estimate for this indicator, followed by the two-point bound and the [retained sampler theorem](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/MainTheorems.lean#L1538). The [independent contract checks](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/audit/Contracts.lean) specify the public statements.

## Explicit depth

The note uses a separate shell test and grid scale. Sections 2–9 give the 600-layer argument. Sections 10–11 average over four matchings for 550 layers. The geometric and operator steps include a common support witness, moving-boundary counts and a weighted potential. The Python script checks the finite inequalities. The Lean [feasibility threshold](https://github.com/FieldQuantum/final-layer-noise/blob/f0589672d15417ab7527ff26c956c3abef5d3bd3/lean/Paper/CoarseGrid.lean#L1429) is existential.

## Reproduction

From this directory, with pdfLaTeX, BibTeX, latexmk and Python 3.9 or later, run

```sh
latexmk -pdf SM.tex
cd depth
latexmk -pdf depth-bound.tex
python3 check_depth_550_600.py --refine
```

The optional `--stress` flag runs small circuit-cut checks using NumPy.
