# Sampling with a constant expected loss count

Assembled on 24 December 2026 at 21:44:17 Beijing time (UTC+08:00).

[Supplement PDF](SM.pdf) · [Source](SM.tex) · [Previous optimization](../2026-12-24_201108/) · [Working paper](../../paper/)

At fixed sufficiently large depth, Theorem S1 bounds the mean retained-string TV error by
$$C_d\left(n e^{-c_d w}+e^{-c_d n\gamma}\right).$$
Here $\gamma$ is the independent probability of replacing an outcome. For depolarization the flip probability is $\gamma/2$. The expectation averages TV over the circuit and mask. At fixed accuracy the sufficient mean number of replacements is independent of system size. Section S6 treats a uniformly random mask of prescribed size.

## Reading the proof

| Step | Key calculation |
| --- | --- |
| [S2A](SM.tex#L337) | Insert the exact band law given a fixed window. Use block order in the first comparison and physical order in the second. Eq. (S6b) restores the Born weights by summing over the old history. |
| [S3A](SM.tex#L556) | A changed site receives at most four charges. An unequal edge lies in at most four enlarged cells. |
| [S3B](SM.tex#L1173) | The first passing radius partitions Walsh supports. The first copy has priority on double hits. The [density criterion](SM.tex#L1239) supplies the version used in Methods. |
| [S4A](SM.tex#L1637) | Reserve one block per complete past row. Shell and geometric sums control the two terms in Eq. (S16). |
| [S4B](SM.tex#L1907) | Cap the total count at the window width before iterating the one-site comparison. Eq. (S22) has a common decaying factor. |
| [S4C](SM.tex#L1965) | Conditional on loss flags, selected representatives are uniform. The sum over both distances to the corner in Eq. (S22c) is bounded independently of the lattice size. |
| [S6](SM.tex#L2111) | Conditioning on exactly $k$ losses costs at most $4k+2$ using the mode and Markov's inequality. |

The material was integrated with the standalone Overleaf supplement. The original equation numbers are retained. The more conservative single-target estimates in Methods follow from the parallel derivation in S4B and S4C.

## Lean handoff

[BandNoiseAudit.lean](BandNoiseAudit.lean) contains 33 finite-probability and scalar results checked using Lean 4.19.0 with the repository's [Finite](../../lean/FinalLayer/Finite.lean) and [Masks](../../lean/FinalLayer/Masks.lean) modules. Start with `band_comparison`, `iterate_tree`, `one_target`, `sum_target_bounds` and `precision`. The circuit-specific instantiation, geometric hypotheses and fixed-count corollary still require formal proof.

## Build

Run `latexmk -pdf SM.tex` from this directory. The supplementary figures and references are included. The manuscript also supports inclusion from the main text. The separate build uses the printed Methods numbers when the main auxiliary file is absent.
