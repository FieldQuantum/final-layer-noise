# A shorter proof of the retained-outcome bound

[SM PDF](SM.pdf) · [LaTeX source](SM.tex) · [Previous draft](../2026-12-24_181309/) · [Methods](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/paper/combined/main_12_21.tex) · [Depth note](depth/depth-bound.pdf)

Packaged on 2026-12-24 at 20:11:08 (UTC+08:00) from [0202adb3](https://github.com/FieldQuantum/final-layer-noise/commit/0202adb379d1f66456a84975cd574bb4b1dc2711). Start with the [proof outline](SM.tex#L123) on p. 2. The draft runs to 28 pages, down from 31. All 73 LaTeX cross-reference labels keep their previous numbers.

## Reading guide

| Pages | Change | Point to check |
| --- | --- | --- |
| [3–4](SM.tex#L192) | A single binary table gives (S7) and the determinant bound (S10). | The mean bit shift is half the spin shift. The Born probability enters before taking the uniform Walsh average. |
| [8–12](SM.tex#L457) | Factor the untouched sites into $O_J$ in (S14). Bound each forward coefficient by a reduced purity. Charge initial disagreements to the first change of either endpoint in both time directions. | Dropping a swap set that misses a required neighborhood costs zero. The factor $2^{\lvert J\rvert}$ comes from the operator norm. |
| [12–15](SM.tex#L597) | Use the previous draft's overlapping witness rectangles and first successful radius. | In the two-copy decomposition a double hit belongs to the first copy only. See the [earlier handoff](../2026-12-24_181309/#lean-handoff). |
| [15–18](SM.tex#L771) | Parity on elementary squares identifies the connected boundary facing the path. Apply inclusion–exclusion once to the union of the two events. | When a small component occurs in a nonzero coefficient, every prescribed block is covered and $m\le 3\lvert W\rvert$. See [Fig. S7](figures-SM/SM-block-figures.tex#L97). |
| [18–22](SM.tex#L878) | The equality case for affine slices gives the single-site gap. Cap the number of selected rows before induction. Average once over the entire sweep. | Condition on the window mask and the flags. The selected representatives stay uniform. See [Fig. S8](figures-SM/SM-block-figures.tex#L204). |

Theorem S1 states the $n^3$ bound in (S2) to match Methods (17). The [last paragraph of S4C](SM.tex#L1093) gives the stronger $n^2$ prefactor with adjusted depth-dependent rates. At physical distance $r$ there are at most $8r$ reveals. Summing the decaying term over these shells removes one factor of $n$ in (S16). The second term still pays for up to $n$ reveals. The window and loss scales in (S3) apply to both estimates.

## Lean handoff

The [concrete retained-outcome theorem](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/Paper/MainTheorems.lean#L1538) proves the baseline with an existential depth threshold. The new derivations and the $n^2$ refinement await formalization. The [contracts](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/audit/Contracts.lean) and [proof guide](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/Paper/README.md) describe the existing statements.

**Suggested first target, (S22).** The scalar induction is a specialization of [FinalLayer.iterate](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Decay.lean#L19). In its [Comparison](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Decay.lean#L15) structure set

$$
(m,A,u,v,a,b)=(w,2B_d n^2,0,\xi,1-\eta,\eta/r),\qquad
\xi=\exp[-\min(\lambda_d,\beta)],\quad \xi<r<1.
$$

For $s\le w$, both exponentials in (S16) are at most $\xi^s$. This proves the base case. Equation (S21) supplies the recurrence after averaging over the remaining representatives. The output is $2B_dn^2\xi^s(1-\eta+\eta\xi/r)^j$. For the concrete proof, generalize over the locations of the $s$ fully omitted blocks at the induction step, since the second branch adds the block just inspected. The total $j+s$ stays within the cap.

| Draft | Reusable declarations | Remaining obligation |
| --- | --- | --- |
| [(S14)](SM.tex#L457) and [midpoint mass](SM.tex#L542) | [hit_from_coeff](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/PauliComparison.lean#L39), [coefficient_cap](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Collision.lean#L82) | Carry the indicator for the identity or Z on each untouched site. Allow an entangled input to separated rectangles. |
| [S3C](SM.tex#L811) and [S3D](SM.tex#L833) | [rim_link](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Boundary.lean#L26), [small_rim](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Separation.lean#L68), [mob_change](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Mobius.lean#L63) | Apply the boundary results to the exposed-block indicator. Use a single Boolean union and split its contributing families according to the presence of a small component. |
| [S4A](SM.tex#L981) and [S4C](SM.tex#L1055) | [single-site comparison](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/Paper/SingleSiteConcrete.lean#L856), [representative flags](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/Paper/SingleSiteConcrete.lean#L1496), [binomial law](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/Paper/SingleSiteConcrete.lean#L1615) | For the shorter equality proof, change one axis at a time while avoiding two zeros. For the sweep, add the deterministic future count before applying the cap to the random past count. |
| [Sharper bound](SM.tex#L1093) | [whole_of_pairs](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/FinalLayer/Revelation.lean#L172), [strict_regional_whole](https://github.com/FieldQuantum/final-layer-noise/blob/0202adb379d1f66456a84975cd574bb4b1dc2711/lean/Paper/FixedInterfaces.lean#L905) | Sum over physical distance shells, adjust the decay rate and propagate the new prefactor through (S22) and the hybrid estimate. |

## Checks and reproduction

Clean builds of both PDFs reproduced the extracted text on every page. Finite checks included 4,095 nonzero binary tables, 24,576 five-site Pauli coefficient comparisons with an untouched site, 1,508 connected cuts on a four-by-four grid, 96,768 Boolean coefficients on a three-by-three grid, 1,677 instances of (S22) and 15,435 capped binomial averages. These checks concern finite examples. The general claims rely on the arguments in the draft.

[S9](SM.tex#L1342) uses a separate local estimate. The [depth note](depth/depth-bound.tex) gives the 600- and 550-layer arguments. The [depth script](depth/check_depth_550_600.py) checks the finite inequalities in that note. From this directory run the following with pdfLaTeX, BibTeX, latexmk and Python 3.9 or later.

~~~sh
latexmk -pdf SM.tex
cd depth
latexmk -pdf depth-bound.tex
python3 check_depth_550_600.py --refine
~~~

Add the `--stress` flag for the optional circuit-cut checks with NumPy.
