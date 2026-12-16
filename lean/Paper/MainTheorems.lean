import Paper.LocalEstimateConcrete
import Paper.Sampler
import Paper.ChannelsConcrete
import Paper.SingleSiteConcrete

/-!
# End-to-End Concrete Verification of Theorems 1 & 2 and SM Section VI

This module assembles the complete, vacuity-free, concrete verification of the paper
*Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise*
directly on the actual depth-`d` 2D Haar-random quantum circuit (`Paper.Circuit.circuitBorn L d U`),
actual sequential row sampler (`Paper.Sampler.rowSampler`), and actual CPTP qubit channels
(`Paper.ChannelsConcrete.QubitChannel`):

1. **Exact `condCovOn` ↔ `pairMean` Bridge (`pairMean_eq_integral_condCovOn`) &
   Concrete `StrictRegionalHistory` (`meanResidual_strictRegionalHistory`):**
   Connects the revelation-history conditional covariance of `Paper.Sampler.revelation_history`
   with exact factor `1` to `FinalLayer.pairMean` on `circuitFlipMeasure`, feeding
   `Paper.LocalEstimateConcrete.concrete_two_point_estimate` (Proposition 1 / SM Eq. S4) directly
   into `Paper.FixedInterfaces.StrictRegionalHistory`.
2. **Upper/Lower-Half `StrictRegionalSite` (`step_error_strictRegionalSite`):**
   - Upper half (`(blockOf L d i₀).1 < N / 2`): `h = N / 8` unread future coarse-block rows below `i₀`.
   - Lower half (`N / 2 ≤ (blockOf L d i₀).1`): splits the Bernoulli(`γ`) mask into
     `S = S_rest ∪ S_old` on `(univ \ oldOf w i₀) ⊔ oldOf w i₀`, proves `blockSites L d (r, c) ⊆ oldOf w i₀`
     for all `r < N / 8` (under `w ≤ L / 4`, `N ≥ 8`), invokes `SingleSiteConcrete.lower_half_mask_coupling`,
     and averages `SingleData` and `StrictRegionalHistory` via `.mix` + `trials` linearity.
3. **Concrete Theorem 1 (`concrete_theorem1_retained`, Main Text Theorem 1 / SM Sec. VI.A):**
   Proves for all `d ≥ d₀`, `L ≥ 1`, `w ≤ L / 4`, `γ ∈ [0, 1]`, both the retained-output TV bound,
   the depolarizing noisy-output contraction `depolOutErr ≤ retainedErr`, and the logarithmic-window
   `ε / 2` sampling guarantee (`w, n γ ≥ K_d log(n / ε)`).
4. **Concrete Theorem 2 (`concrete_theorem2_channel`, Main Text Theorem 2 / SM Sec. VII.A):**
   Combines `ChannelsConcrete.noisyCircuit_tv_reduction`, `ChannelsConcrete.nonunital_gammaEff_pos`,
   and `concrete_theorem1_retained` for ANY concrete CPTP `QubitChannel`.
5. **Concrete SM Section VI.B (`concrete_second_moment_bound`) & SM Section VI.C
   (`finite_precision_clipping_tv`, `backward_cone_strip_height`):**
   - Martingale-increment orthogonality bound `∑_j E[c_j^2] ≤ E[(M_m - M_0)^2] ≤ 2 Δ_i` and
     the full circuit second-moment bound `S ≤ C'_d n^3 (exp(-c_d w) + exp(-c_d n γ))`.
   - Finite-precision probability clipping TV bound `p(b) TV(p(·|b), p̂(·|b)) ≤ 2 ξ` and `≤ ε / 16`
     total budget at `ξ = ε 2^{-n} / (32 n)`.
   - Backward light-cone strip height `≤ w + 2 d + 1` for window contraction.
-/

set_option autoImplicit false
namespace Paper.MainTheorems
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.LightCone Paper.Sampler
open Paper.ChannelsConcrete Paper.SingleSiteConcrete Paper.FixedInterfaces
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

/-! ## 1. Exact `condCovOn` ↔ `pairMean` Bridge and Concrete `StrictRegionalHistory` -/

/-- Convenience helper: `Paper.Sampler.marginalDist (circuitBorn L d U)` agrees pointwise with
`Paper.CircuitDisintegration.marginalDist L d M_sites U`. -/
theorem sampler_eq_cd_marginalDist {L d : ℕ} (M_sites : Finset (Site L))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (y : {x : Site L // x ∈ M_sites} → Bool) :
    Paper.Sampler.marginalDist (circuitBorn L d U) M_sites y =
      Paper.CircuitDisintegration.marginalDist L d M_sites U y := by
  unfold Paper.Sampler.marginalDist marginalOn Paper.CircuitDisintegration.marginalDist
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact agreeOn_pad_iff Subset.rfl y x

/-- Exact pointwise algebraic identity on any probability distribution `p : (V → Bool) → ℝ` (`p ≥ 0`):
for `i ≠ j`, `i ∉ A`, `j ∉ A`, and `M = insert i (insert j A)`, averaging
`cellEntries q z i_sub j_sub mass * |cellEntries q z i_sub j_sub spinCov|` uniformly over
`z : ↥M → Bool` equals `∑ x : V → Bool, p x * |condCovOn p A i j x|` with exact factor `1`! -/
theorem avg_cellEntries_eq_sum_condCovOn {V : Type} [DecidableEq V] [Fintype V]
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A : Finset V) {i j : V} (hij : i ≠ j) (hiA : i ∉ A) (hjA : j ∉ A) :
    let M : Finset V := insert i (insert j A)
    let i_sub : {x : V // x ∈ M} := ⟨i, mem_insert_self _ _⟩
    let j_sub : {x : V // x ∈ M} := ⟨j, mem_insert_of_mem (mem_insert_self _ _)⟩
    let q : ({x : V // x ∈ M} → Bool) → ℝ := Paper.Sampler.marginalDist p M
    ((2 : ℝ) ^ Fintype.card {x : V // x ∈ M})⁻¹ *
      (∑ z : {x : V // x ∈ M} → Bool,
        cellEntries (fun _ : Unit => q) (fun _ => z) i_sub j_sub mass () *
          |cellEntries (fun _ : Unit => q) (fun _ => z) i_sub j_sub spinCov ()|) =
      ∑ x : V → Bool, p x * |condCovOn p A i j x| := by
  intro M i_sub j_sub q
  have hi_ne_j : i_sub ≠ j_sub := fun h => hij (congrArg Subtype.val h)
  -- Helper: four cell masses `(a, b, c, d)` for a fixed assignment `zA : ↥A → Bool`.
  let mkZ (zA : {x : V // x ∈ A} → Bool) (bi bj : Bool) : {x : V // x ∈ M} → Bool :=
    fun v =>
      if h1 : v.1 = i then bi
      else if h2 : v.1 = j then bj
      else zA ⟨v.1, by
        have hv := v.2
        simp only [M, mem_insert] at hv
        rcases hv with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h⟩
  let eqvZ : (({x : V // x ∈ A} → Bool) × Bool × Bool) ≃ ({x : V // x ∈ M} → Bool) := {
    toFun := fun t => mkZ t.1 t.2.1 t.2.2
    invFun := fun z => (fun v => z ⟨v.1, mem_insert_of_mem (mem_insert_of_mem v.2)⟩, z i_sub, z j_sub)
    left_inv := fun ⟨zA, bi, bj⟩ => by
      refine Prod.ext (funext fun v => ?_) (Prod.ext ?_ ?_)
      · have hvi : v.1 ≠ i := fun h => hiA (h ▸ v.2)
        have hvj : v.1 ≠ j := fun h => hjA (h ▸ v.2)
        simp [mkZ, hvi, hvj]
      · simp [mkZ, i_sub]
      · simp [mkZ, j_sub, hij.symm]
    right_inv := fun z => funext fun v => by
      by_cases h1 : v.1 = i
      · have hveq : v = i_sub := Subtype.ext h1
        subst hveq; simp [mkZ, i_sub]
      · by_cases h2 : v.1 = j
        · have hveq : v = j_sub := Subtype.ext h2
          subst hveq; simp [mkZ, j_sub, hij.symm]
        · simp [mkZ, h1, h2]
  }
  have hinv_j : ∀ zA bi bj, invertBit (mkZ zA bi bj) j_sub = mkZ zA bi (!bj) := fun zA bi bj => by
    funext v
    by_cases h1 : v.1 = i
    · have hvn : v ≠ j_sub := fun h => hij (h1.symm.trans (congrArg Subtype.val h))
      simp [invertBit, mkZ, h1, hvn]
    · by_cases h2 : v.1 = j
      · have hveq : v = j_sub := Subtype.ext h2
        subst hveq; simp [invertBit, mkZ, j_sub, hij.symm]
      · have hvn : v ≠ j_sub := fun h => h2 (congrArg Subtype.val h)
        simp [invertBit, mkZ, h1, h2, hvn]
  have hinv_i : ∀ zA bi bj, invertBit (mkZ zA bi bj) i_sub = mkZ zA (!bi) bj := fun zA bi bj => by
    funext v
    by_cases h1 : v.1 = i
    · have hveq : v = i_sub := Subtype.ext h1
      subst hveq; simp [invertBit, mkZ, i_sub]
    · have hvn : v ≠ i_sub := fun h => h1 (congrArg Subtype.val h)
      by_cases h2 : v.1 = j
      · simp [invertBit, mkZ, h1, h2, hvn, hij.symm]
      · simp [invertBit, mkZ, h1, h2, hvn]
  -- Evaluate the LHS term for `z = mkZ zA bi bj` using `weighted_cov`!
  have hterm_eq : ∀ zA bi bj,
      cellEntries (fun _ : Unit => q) (fun _ => mkZ zA bi bj) i_sub j_sub mass () *
        |cellEntries (fun _ : Unit => q) (fun _ => mkZ zA bi bj) i_sub j_sub spinCov ()| =
      (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} *
        (|det4 (q (mkZ zA false false)) (q (mkZ zA false true))
               (q (mkZ zA true false)) (q (mkZ zA true true))| /
         mass (q (mkZ zA false false)) (q (mkZ zA false true))
              (q (mkZ zA true false)) (q (mkZ zA true true))) := by
    intro zA bi bj
    unfold cellEntries
    rw [weighted_cov]
    dsimp only
    rw [hinv_j, hinv_i, hinv_j]
    set c : ℝ := (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} / 4
    have hc_pos : 0 < c := by positivity
    have hscale : ∀ a b e f : ℝ,
        4 * |det4 (c * a) (c * b) (c * e) (c * f)| / mass (c * a) (c * b) (c * e) (c * f) =
        4 * c * (|det4 a b e f| / mass a b e f) := fun a b e f => by
      have hd : det4 (c * a) (c * b) (c * e) (c * f) = c ^ 2 * det4 a b e f := by unfold det4; ring
      have hm : mass (c * a) (c * b) (c * e) (c * f) = c * mass a b e f := by unfold mass; ring
      rw [hd, hm, abs_mul, abs_of_pos (pow_pos hc_pos 2)]
      by_cases hm0 : mass a b e f = 0
      · simp [hm0]
      · field_simp [hc_pos.ne', hm0]; ring
    have hentry : ∀ y, entry q y = c * q y := fun y => by unfold entry; dsimp only [c]; ring
    simp_rw [hentry]
    rw [hscale]
    have h4c : 4 * c = (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} := by dsimp only [c]; ring
    rw [h4c]
    congr 1
    cases bi <;> cases bj
    · simp only [Bool.not_false, Bool.not_true]
    · simp only [Bool.not_false, Bool.not_true]
      have h1 : mass (q (mkZ zA false true)) (q (mkZ zA false false)) (q (mkZ zA true true)) (q (mkZ zA true false)) =
          mass (q (mkZ zA false false)) (q (mkZ zA false true)) (q (mkZ zA true false)) (q (mkZ zA true true)) := by
        unfold mass; ring
      have h2 : det4 (q (mkZ zA false true)) (q (mkZ zA false false)) (q (mkZ zA true true)) (q (mkZ zA true false)) =
          -det4 (q (mkZ zA false false)) (q (mkZ zA false true)) (q (mkZ zA true false)) (q (mkZ zA true true)) := by
        unfold det4; ring
      rw [h1, h2, abs_neg]
    · simp only [Bool.not_false, Bool.not_true]
      have h1 : mass (q (mkZ zA true false)) (q (mkZ zA true true)) (q (mkZ zA false false)) (q (mkZ zA false true)) =
          mass (q (mkZ zA false false)) (q (mkZ zA false true)) (q (mkZ zA true false)) (q (mkZ zA true true)) := by
        unfold mass; ring
      have h2 : det4 (q (mkZ zA true false)) (q (mkZ zA true true)) (q (mkZ zA false false)) (q (mkZ zA false true)) =
          -det4 (q (mkZ zA false false)) (q (mkZ zA false true)) (q (mkZ zA true false)) (q (mkZ zA true true)) := by
        unfold det4; ring
      rw [h1, h2, abs_neg]
    · simp only [Bool.not_false, Bool.not_true]
      have h1 : mass (q (mkZ zA true true)) (q (mkZ zA true false)) (q (mkZ zA false true)) (q (mkZ zA false false)) =
          mass (q (mkZ zA false false)) (q (mkZ zA false true)) (q (mkZ zA true false)) (q (mkZ zA true true)) := by
        unfold mass; ring
      have h2 : det4 (q (mkZ zA true true)) (q (mkZ zA true false)) (q (mkZ zA false true)) (q (mkZ zA false false)) =
          det4 (q (mkZ zA false false)) (q (mkZ zA false true)) (q (mkZ zA true false)) (q (mkZ zA true true)) := by
        unfold det4; ring
      rw [h1, h2]
  -- Simplify LHS via `eqvZ`!
  have hlhs :
      ((2 : ℝ) ^ Fintype.card {x : V // x ∈ M})⁻¹ *
        (∑ z : {x : V // x ∈ M} → Bool,
          cellEntries (fun _ : Unit => q) (fun _ => z) i_sub j_sub mass () *
            |cellEntries (fun _ : Unit => q) (fun _ => z) i_sub j_sub spinCov ()|) =
      ∑ zA : {x : V // x ∈ A} → Bool,
        4 * |det4 (q (mkZ zA false false)) (q (mkZ zA false true))
                  (q (mkZ zA true false)) (q (mkZ zA true true))| /
            mass (q (mkZ zA false false)) (q (mkZ zA false true))
                 (q (mkZ zA true false)) (q (mkZ zA true true)) := by
    rw [← Equiv.sum_comp eqvZ, Fintype.sum_prod_type]
    have hpow_ne : (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} ≠ 0 := by positivity
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro zA _
    rw [Fintype.sum_prod_type]
    simp only [eqvZ, Equiv.coe_fn_mk, hterm_eq, Fintype.sum_bool]
    set X := |det4 (q (mkZ zA false false)) (q (mkZ zA false true))
                   (q (mkZ zA true false)) (q (mkZ zA true true))| /
             mass (q (mkZ zA false false)) (q (mkZ zA false true))
                  (q (mkZ zA true false)) (q (mkZ zA true true))
    have hsum4x :
        ((2 : ℝ) ^ Fintype.card {x : V // x ∈ M} * X + (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} * X) +
        ((2 : ℝ) ^ Fintype.card {x : V // x ∈ M} * X + (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} * X) =
        (2 : ℝ) ^ Fintype.card {x : V // x ∈ M} * (4 * X) := by ring
    rw [hsum4x, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
    dsimp only [X]; ring
  rw [hlhs]
  -- Now group RHS by `restrict A x : {x : V // x ∈ A} → Bool` and evaluate each fiber!
  rw [← Finset.sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict A) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro zA _
  let x0 : V → Bool := pad A zA
  have hfib_eq : univ.filter (fun x : V → Bool => Paper.Sampler.restrict A x = zA) =
      univ.filter (agreeOn A x0) := by
    ext x; simp only [mem_filter, mem_univ, true_and, funext_iff, Paper.Sampler.restrict, agreeOn, x0, pad]
    constructor
    · intro h v hv; simpa [hv] using h ⟨v, hv⟩
    · intro h v; simpa [v.2] using h v.1 v.2
  rw [hfib_eq]
  -- Partition `univ.filter (agreeOn A x0)` into the 4 cells `(x i, x j) ∈ Bool × Bool`!
  have hcell_eq : ∀ bi bj : Bool,
      (∑ x ∈ univ.filter (fun x : V → Bool => agreeOn A x0 x ∧ x i = bi ∧ x j = bj), p x) =
      q (mkZ zA bi bj) := fun bi bj => by
    unfold q Paper.Sampler.marginalDist marginalOn
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, agreeOn, x0, pad, M, mem_insert]
    constructor
    · rintro ⟨hA, hbi, hbj⟩ v (rfl | rfl | hvA)
      · simp [mkZ, hbi]
      · simp [mkZ, hij.symm, hbj]
      · have hvi : v ≠ i := fun h => hiA (h ▸ hvA)
        have hvj : v ≠ j := fun h => hjA (h ▸ hvA)
        have := hA v hvA
        simpa [mkZ, hvA, hvi, hvj] using this
    · intro hM
      refine ⟨fun v hv => ?_, ?_, ?_⟩
      · have hvi : v ≠ i := fun h => hiA (h ▸ hv)
        have hvj : v ≠ j := fun h => hjA (h ▸ hv)
        have := hM v (Or.inr (Or.inr hv))
        simpa [mkZ, hv, hvi, hvj] using this
      · simpa [mkZ] using hM i (Or.inl rfl)
      · simpa [mkZ, hij.symm] using hM j (Or.inr (Or.inl rfl))
  set a := q (mkZ zA false false)
  set b := q (mkZ zA false true)
  set c := q (mkZ zA true false)
  set e := q (mkZ zA true true)
  have hsum4 : ∀ f : Bool → Bool → ℝ,
      (∑ x ∈ univ.filter (agreeOn A x0), p x * f (x i) (x j)) =
      a * f false false + b * f false true + c * f true false + e * f true true := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := (univ : Finset (Bool × Bool))) (g := fun x : V → Bool => (x i, x j)) (fun _ _ => mem_univ _)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hbr : ∀ bi bj,
        (∑ x ∈ (univ.filter (agreeOn A x0)).filter (fun x => (x i, x j) = (bi, bj)), p x * f (x i) (x j)) =
        q (mkZ zA bi bj) * f bi bj := fun bi bj => by
      have hfilt : (univ.filter (agreeOn A x0)).filter (fun x => (x i, x j) = (bi, bj)) =
          univ.filter (fun x : V → Bool => agreeOn A x0 x ∧ x i = bi ∧ x j = bj) := by
        ext x; simp [and_assoc]
      rw [hfilt, ← hcell_eq bi bj, Finset.sum_mul]
      exact sum_congr rfl fun x hx => by
        have h := (mem_filter.mp hx).2; rw [h.2.1, h.2.2]
    rw [hbr false false, hbr false true, hbr true false, hbr true true]
    dsimp only [a, b, c, e]; ring
  have hm_eq : marginalOn p A x0 = mass a b c e := by
    have h1 := hsum4 (fun _ _ => 1)
    simp only [mul_one] at h1
    unfold marginalOn mass; exact h1
  have hconst : ∀ x ∈ univ.filter (agreeOn A x0),
      p x * |condCovOn p A i j x| = p x * |condCovOn p A i j x0| := fun x hx => by
    rw [← condCovOn_congr (mem_filter.mp hx).2]
  rw [sum_congr rfl hconst, ← Finset.sum_mul]
  change _ = marginalOn p A x0 * |condCovOn p A i j x0|
  rw [hm_eq]
  by_cases hm0 : mass a b c e = 0
  · rw [hm0, zero_mul, div_zero]
  · have hm_pos : 0 < mass a b c e := lt_of_le_of_ne (by
      rw [← hm_eq]; exact marginalOn_nonneg hp A x0) (Ne.symm hm0)
    -- Compute `condSpinOn p A i x0 = (a + b - c - e) / mass a b c e` and `condCovOn = 4 * det4 / mass^2`!
    have hifalse : (∑ y ∈ univ.filter (fun y => agreeOn A x0 y ∧ y i = false), p y) = a + b := by
      have h1 := hsum4 (fun bi _ => if bi = false then 1 else 0)
      have hfilt : (univ.filter (agreeOn A x0)).filter (fun x => x i = false) =
          univ.filter (fun y => agreeOn A x0 y ∧ y i = false) := by ext x; simp
      rw [← hfilt, Finset.sum_filter]
      have hrew : (∑ x ∈ univ.filter (agreeOn A x0), if x i = false then p x else 0) =
          ∑ x ∈ univ.filter (agreeOn A x0), p x * (if x i = false then 1 else 0) :=
        sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hrew, h1]; simp
    have hspin : condSpinOn p A i x0 = (a + b - c - e) / mass a b c e := by
      unfold condSpinOn condFalseOn
      dsimp only
      rw [hm_eq, if_neg hm0, hifalse]
      unfold mass at hm0 ⊢; field_simp [hm0]; ring
    have hcov : condCovOn p A i j x0 = 4 * det4 a b c e / (mass a b c e) ^ 2 := by
      unfold condCovOn
      dsimp only
      rw [hm_eq, if_neg hm0, hspin]
      have hnum := hsum4 (fun bi bj => (signBit bi - (a + b - c - e) / mass a b c e) * signBit bj)
      rw [hnum]
      simp only [signBit]
      unfold det4 mass at *
      field_simp [hm0]; ring
    rw [hcov, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (pow_pos hm_pos 2)]
    field_simp [hm_pos.ne']
    ring

/-- **Exact Integral Identity `pairMean = ∫ U, ∑ x, p_U(x) |condCovOn p_U A i₀ j₀ x|`:**
Connects `LocalEstimateConcrete.concrete_two_point_estimate` with exact factor `1` to
the revelation-history conditional covariance integral of `Paper.Sampler.revelation_history`! -/
theorem pairMean_eq_integral_condCovOn {L d : ℕ}
    (A : Finset (Site L)) {i₀ j₀ : Site L} (hij : i₀ ≠ j₀) (hiA : i₀ ∉ A) (hjA : j₀ ∉ A) :
    let M : Finset (Site L) := insert i₀ (insert j₀ A)
    let i_sub : {x : Site L // x ∈ M} := ⟨i₀, mem_insert_self _ _⟩
    let j_sub : {x : Site L // x ∈ M} := ⟨j₀, mem_insert_of_mem (mem_insert_self _ _)⟩
    pairMean (circuitFlipMeasure L d M)
      (fun u => Paper.CircuitDisintegration.marginalDist L d M u.1) Prod.snd i_sub j_sub =
    ∫ U, (∑ x : Site L → Bool, circuitBorn L d U x * |condCovOn (circuitBorn L d U) A i₀ j₀ x|)
      ∂circuitHaar (Fin (circuitEdges L d).length) := by
  intro M i_sub j_sub
  set μU := circuitHaar (Fin (circuitEdges L d).length)
  set μz := unifBool {x : Site L // x ∈ M}
  -- Integrability on the product space via `cellEntries ... mass` domination!
  have hmeas_q : ∀ y : {x : Site L // x ∈ M} → Bool,
      Measurable (fun U => Paper.CircuitDisintegration.marginalDist L d M U y) := fun y =>
    Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
  have hmeas_entry : ∀ y : {x : Site L // x ∈ M} → Bool,
      Measurable (fun U => entry (Paper.CircuitDisintegration.marginalDist L d M U) y) := fun y =>
    ((measurable_const.mul (hmeas_q y)).div measurable_const)
  have hmeas_prod : Measurable (fun u : (Fin (circuitEdges L d).length → Gate EdgeSpace) ×
        ({x : Site L // x ∈ M} → Bool) =>
      cellEntries (fun v => Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub mass u *
      |cellEntries (fun v => Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub spinCov u|) := by
    refine measurable_prod_finite_right fun z => ?_
    unfold cellEntries mass spinCov
    dsimp only
    have ha := hmeas_entry z
    have hb := hmeas_entry (invertBit z j_sub)
    have hc := hmeas_entry (invertBit z i_sub)
    have hd := hmeas_entry (invertBit (invertBit z i_sub) j_sub)
    have hms := ((ha.add hb).add hc).add hd
    exact hms.mul (continuous_abs.measurable.comp ((((ha.sub hb).sub hc).add hd).div hms |>.sub
      ((((ha.add hb).sub hc).sub hd).div hms |>.mul ((((ha.sub hb).add hc).sub hd).div hms))))
  have hint_prod : Integrable (fun u : (Fin (circuitEdges L d).length → Gate EdgeSpace) ×
        ({x : Site L // x ∈ M} → Bool) =>
      cellEntries (fun v => Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub mass u *
      |cellEntries (fun v => Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub spinCov u|)
      (circuitFlipMeasure L d M) := by
    have ⟨hmi, _⟩ := circuitFlip_cellEntries_mass_eq_one L d M i_sub j_sub
    refine Integrable.mono' hmi hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have he : ∀ y, 0 ≤ entry (Paper.CircuitDisintegration.marginalDist L d M u.1) y := fun y =>
      div_nonneg (mul_nonneg (by positivity) (marginalDist_nonneg L d M u.1 y)) (by norm_num)
    have hnn : 0 ≤ cellEntries (fun v => Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub mass u *
        |cellEntries (fun v => Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub spinCov u| := by
      refine mul_nonneg ?_ (abs_nonneg _)
      unfold cellEntries mass; exact add_nonneg (add_nonneg (add_nonneg (he _) (he _)) (he _)) (he _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact weighted_le (he _) (he _) (he _) (he _)
  unfold pairMean circuitFlipMeasure at hint_prod ⊢
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [integral_unifBool, one_div]
  have heq_f : (fun z : {x : Site L // x ∈ M} → Bool =>
      cellEntries (fun v : (Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M} → Bool) =>
          Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub mass (U, z) *
        |cellEntries (fun v : (Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M} → Bool) =>
          Paper.CircuitDisintegration.marginalDist L d M v.1) Prod.snd i_sub j_sub spinCov (U, z)|) =
      fun z : {x : Site L // x ∈ M} → Bool =>
        cellEntries (fun _ : Unit => Paper.Sampler.marginalDist (circuitBorn L d U) M) (fun _ => z) i_sub j_sub mass () *
          |cellEntries (fun _ : Unit => Paper.Sampler.marginalDist (circuitBorn L d U) M) (fun _ => z) i_sub j_sub spinCov ()| := by
    funext z
    have hq : Paper.CircuitDisintegration.marginalDist L d M U = Paper.Sampler.marginalDist (circuitBorn L d U) M :=
      funext fun y => (sampler_eq_cd_marginalDist M U y).symm
    unfold cellEntries; dsimp only; rw [hq]
  rw [heq_f]
  exact avg_cellEntries_eq_sum_condCovOn (circuitBorn_nonneg L d U) A hij hiA hjA

/-- Helper: `0` trivially satisfies `StrictRegionalHistory n N w s L_param 0` (empty mixture). -/
theorem strictRegionalHistory_zero (n N w s : ℕ) (L_param : ℝ) :
    StrictRegionalHistory n N w s L_param 0 := by
  have h := StrictRegionalHistory.mix (n := n) (N := N) (w := w) (s := s) (L := L_param)
    (K := Empty) (fun e => Empty.elim e) (fun e => Empty.elim e)
    (fun e => Empty.elim e) (by simp) (fun e => Empty.elim e) (y := 0) (by simp)
  exact h

/-- Integrability of `∑ x, circuitBorn L d U x * |condCovOn (circuitBorn L d U) A i₀ j₀ x|`
under `circuitHaar`. -/
theorem integrable_condCovOn {L d : ℕ} (A : Finset (Site L)) (i₀ j₀ : Site L) :
    Integrable (fun U => ∑ x : Site L → Bool, circuitBorn L d U x * |condCovOn (circuitBorn L d U) A i₀ j₀ x|)
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  have hm_meas : ∀ (r : Site L → Bool), Measurable (fun U => marginalOn (circuitBorn L d U) A r) := fun r =>
    Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
  have hcs_meas : ∀ (r : Site L → Bool), Measurable (fun U => condSpinOn (circuitBorn L d U) A i₀ r) := fun r => by
    unfold condSpinOn condFalseOn
    have hnum : Measurable fun U =>
        ∑ y ∈ univ.filter (fun z => agreeOn A r z ∧ z i₀ = false), circuitBorn L d U y :=
      Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable
    have hden := hm_meas r
    exact (measurable_const.mul (Measurable.ite (measurableSet_eq_fun hden measurable_const)
      measurable_const (hnum.div hden))).sub measurable_const
  have hcov_meas : ∀ (x : Site L → Bool), Measurable (fun U => condCovOn (circuitBorn L d U) A i₀ j₀ x) := fun x => by
    unfold condCovOn
    have hden := hm_meas x
    have hnum : Measurable fun U =>
        ∑ y ∈ univ.filter (agreeOn A x),
          circuitBorn L d U y * ((signBit (y i₀) - condSpinOn (circuitBorn L d U) A i₀ x) * signBit (y j₀)) :=
      Finset.measurable_sum _ fun y _ =>
        (continuous_circuitBorn L d y).measurable.mul
          (((measurable_const.sub (hcs_meas x)).mul measurable_const))
    exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const (hnum.div hden)
  have hstat : Statistic (fun U => ∑ x : Site L → Bool,
      circuitBorn L d U x * |condCovOn (circuitBorn L d U) A i₀ j₀ x|) := by
    refine ⟨Finset.measurable_sum _ fun x _ =>
        (continuous_circuitBorn L d x).measurable.mul (continuous_abs.measurable.comp (hcov_meas x)), 2, fun U => ?_⟩
    have hnn : 0 ≤ ∑ x : Site L → Bool, circuitBorn L d U x * |condCovOn (circuitBorn L d U) A i₀ j₀ x| :=
      sum_nonneg fun x _ => mul_nonneg (circuitBorn_nonneg L d U x) (abs_nonneg _)
    rw [abs_of_nonneg hnn]
    calc ∑ x : Site L → Bool, circuitBorn L d U x * |condCovOn (circuitBorn L d U) A i₀ j₀ x|
        ≤ ∑ x : Site L → Bool, circuitBorn L d U x * 2 := sum_le_sum fun x _ => by
          refine mul_le_mul_of_nonneg_left ?_ (circuitBorn_nonneg L d U x)
          unfold condCovOn; dsimp only
          split_ifs with hm0
          · norm_num
          · have hm_pos : 0 < marginalOn (circuitBorn L d U) A x :=
              lt_of_le_of_ne (marginalOn_nonneg (circuitBorn_nonneg L d U) A x) (Ne.symm hm0)
            rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
            have hcs : |condSpinOn (circuitBorn L d U) A i₀ x| ≤ 1 := by
              have ⟨h0, h1⟩ := condFalseOn_bounds (circuitBorn_nonneg L d U) A i₀ x
              unfold condSpinOn; rw [abs_le]; constructor <;> linarith
            calc |∑ y ∈ univ.filter (agreeOn A x),
                    circuitBorn L d U y * ((signBit (y i₀) - condSpinOn (circuitBorn L d U) A i₀ x) * signBit (y j₀))|
                ≤ ∑ y ∈ univ.filter (agreeOn A x),
                    |circuitBorn L d U y * ((signBit (y i₀) - condSpinOn (circuitBorn L d U) A i₀ x) * signBit (y j₀))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ y ∈ univ.filter (agreeOn A x), 2 * circuitBorn L d U y := sum_le_sum fun y _ => by
                  rw [abs_mul, abs_mul, abs_of_nonneg (circuitBorn_nonneg L d U y)]
                  have hs1 : |signBit (y i₀)| = 1 := by cases y i₀ <;> simp [signBit]
                  have hs2 : |signBit (y j₀)| = 1 := by cases y j₀ <;> simp [signBit]
                  have hsub : |signBit (y i₀) - condSpinOn (circuitBorn L d U) A i₀ x| ≤ 2 :=
                    (abs_sub _ _).trans (by linarith)
                  rw [hs2, mul_one]; nlinarith [circuitBorn_nonneg L d U y]
              _ = 2 * marginalOn (circuitBorn L d U) A x := by rw [← Finset.mul_sum]; rfl
      _ = 2 := by rw [← Finset.sum_mul, circuitBorn_sum L d U, one_mul]
  exact stat_int hstat

/-- **Concrete `StrictRegionalHistory` for `meanResidual L d B C i₀`:**
Given a depth `d` for which concrete Proposition 1 (`StrictPairRecords`) holds, any target `i₀`,
window `B`, disjoint older set `C ⊆ oldOf w i₀`, and any set `P ⊆ grid N` of unread distinct-row
coarse blocks disjoint from `blockOf L d '' (insert i₀ (B ∪ C))`, we have
`StrictRegionalHistory (L * L) (N_of_Ld L d) w P.card (40 * d * K_of_d d) (meanResidual L d B C i₀)`. -/
theorem meanResidual_strictRegionalHistory {L d w : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hprop1 : ∀ (R : ℕ) (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) (P : Labels),
      P ⊆ grid (N_of_Ld L d) →
      (∀ x : {x : Site L // x ∈ M_sites}, blockOf L d x.1 ∉ P) →
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) →
      spanAtLeast (blockOf L d i₀.1) (blockOf L d j₀.1) R →
      StrictPairRecords (N_of_Ld L d) R P.card
        (pairMean (circuitFlipMeasure L d M_sites)
          (fun u => Paper.CircuitDisintegration.marginalDist L d M_sites u.1) Prod.snd i₀ j₀))
    {B C : Finset (Site L)} {i₀ : Site L}
    (hBC : Disjoint B C) (hiB : i₀ ∉ B) (hiC : i₀ ∉ C) (hCold : C ⊆ oldOf w i₀)
    {P : Labels} (hP : P ⊆ grid (N_of_Ld L d))
    (hPun : ∀ x ∈ insert i₀ (B ∪ C), blockOf L d x ∉ P)
    (hProw : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) :
    StrictRegionalHistory (L * L) (N_of_Ld L d) w P.card (40 * (d : ℝ) * (K_of_d d : ℝ))
      (meanResidual L d B C i₀) := by
  let seq : List (Site L) := C.toList
  have hseq_nodup : seq.Nodup := Finset.nodup_toList C
  have hseq_len : seq.length ≤ L * L := by
    have h1 : seq.length = C.card := Finset.length_toList C
    have h2 : C.card ≤ Fintype.card (Site L) := card_le_univ C
    have h3 : Fintype.card (Site L) = L * L := by simp [Site]
    omega
  let Fset (k : ℕ) : Finset (Site L) := B ∪ (seq.take k).toFinset
  let F (k : ℕ) (x : Site L → Bool) : Site L → Option Bool := maskView (Fset k) x
  let X (_U : Fin (circuitEdges L d).length → Gate EdgeSpace) (x : Site L → Bool) : ℝ := signBit (x i₀)
  let M (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (k : ℕ) (x : Site L → Bool) : ℝ :=
    condSpinOn (circuitBorn L d U) (Fset k) i₀ x
  let Y (_U : Fin (circuitEdges L d).length → Gate EdgeSpace) (k : ℕ) (x : Site L → Bool) : ℝ :=
    if h : k < seq.length then signBit (x (seq.get ⟨k, h⟩)) else 1
  let Cov (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (k : ℕ) (x : Site L → Bool) : ℝ :=
    if h : k < seq.length then condCovOn (circuitBorn L d U) (Fset k) i₀ (seq.get ⟨k, h⟩) x else 0
  let R (k : ℕ) : ℕ :=
    if h : k < seq.length then natDist (blockOf L d i₀).1 (blockOf L d (seq.get ⟨k, h⟩)).1 else 0
  have hF0 : Fset 0 = B := by simp [Fset]
  have hFm : Fset seq.length = B ∪ C := by
    dsimp only [Fset]
    rw [List.take_length]
    ext v; simp [seq]
  have hmean_eq : meanResidual L d B C i₀ =
      ∫ U, (∑ x : Site L → Bool, circuitBorn L d U x * |M U seq.length x - M U 0 x|)
        ∂circuitHaar (Fin (circuitEdges L d).length) := by
    unfold meanResidual
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) hBC i₀]
    simp only [M, hF0, hFm]
  rw [hmean_eq]
  have hint_m : Integrable (fun U => ∑ x : Site L → Bool, circuitBorn L d U x * |M U seq.length x - M U 0 x|)
      (circuitHaar (Fin (circuitEdges L d).length)) := by
    have heq : (fun U => ∑ x : Site L → Bool, circuitBorn L d U x * |M U seq.length x - M U 0 x|) =
        fun U => residualNorm (residualTable (circuitBorn L d U) B C i₀) := by
      funext U
      rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) hBC i₀]
      simp only [M, hF0, hFm]
    rw [heq]; exact integrable_residualNorm B C i₀
  refine StrictRegionalHistory.history (circuitHaar (Fin (circuitEdges L d).length))
    (fun U => circuitBorn L d U) X F M Y Cov seq.length R hseq_len ?_
    (fun U => revelation_history (circuitBorn_nonneg L d U) B i₀ seq)
    hint_m ?_ ?_
  · -- `hr : ∀ k < seq.length, w / (40 d K) - 1 ≤ R k`
    intro k hk
    dsimp only [R]; rw [dif_pos hk]
    have hjk_C : seq.get ⟨k, hk⟩ ∈ C := Finset.mem_toList.mp (List.get_mem _ _)
    have hgap := oldOf_row_gap (hCold hjk_C)
    have hrow : w + 1 ≤ natDist i₀.1.1 (seq.get ⟨k, hk⟩).1.1 := by
      unfold natDist; omega
    exact (row_dist_to_block_dist hd hN hrow).2
  · -- `hcov : ∀ k < seq.length, Integrable ...`
    intro k hk
    have heq : (fun U => ∑ x : Site L → Bool, circuitBorn L d U x * |Cov U k x|) =
        fun U => ∑ x : Site L → Bool, circuitBorn L d U x *
          |condCovOn (circuitBorn L d U) (Fset k) i₀ (seq.get ⟨k, hk⟩) x| := by
      funext U; apply sum_congr rfl; intro x _; simp only [Cov, dif_pos hk]
    rw [heq]; exact integrable_condCovOn (Fset k) i₀ (seq.get ⟨k, hk⟩)
  · -- `pair : ∀ k < seq.length, StrictPairRecords N (R k) P.card ...`
    intro k hk
    let j_k : Site L := seq.get ⟨k, hk⟩
    have hjk_C : j_k ∈ C := Finset.mem_toList.mp (List.get_mem _ _)
    have hij : i₀ ≠ j_k := fun h => hiC (h ▸ hjk_C)
    have htake_sub : (seq.take k).toFinset ⊆ C := fun v hv =>
      Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hiF : i₀ ∉ Fset k := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact hiB h1
      · exact hiC (htake_sub h2)
    have hjF : j_k ∉ Fset k := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hBC h1 hjk_C
      · have hmem_take : j_k ∈ seq.take k := List.mem_toFinset.mp h2
        obtain ⟨⟨idx, hidx⟩, hget⟩ := List.get_of_mem hmem_take
        have hidx_k : idx < k := by
          have := List.length_take_le k seq; omega
        have hget_seq : seq[idx]'(by omega) = seq[k]'hk := by
          have h1 : (seq.take k)[idx]'hidx = seq[idx]'(by omega) := List.getElem_take
          simpa [List.get_eq_getElem, j_k] using h1.symm.trans hget
        have heq_idx := (List.Nodup.getElem_inj_iff hseq_nodup).mp hget_seq
        omega
    let M_k : Finset (Site L) := insert i₀ (insert j_k (Fset k))
    let i_sub : {x : Site L // x ∈ M_k} := ⟨i₀, mem_insert_self _ _⟩
    let j_sub : {x : Site L // x ∈ M_k} := ⟨j_k, mem_insert_of_mem (mem_insert_self _ _)⟩
    have hMk_sub : M_k ⊆ insert i₀ (B ∪ C) := fun v hv => by
      simp only [M_k, Fset, mem_insert, mem_union] at hv ⊢
      rcases hv with rfl | rfl | hB | htk
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hjk_C)
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (htake_sub htk))
    have hcov_eq : (∫ U, (∑ x : Site L → Bool, circuitBorn L d U x * |Cov U k x|)
          ∂circuitHaar (Fin (circuitEdges L d).length)) =
        pairMean (circuitFlipMeasure L d M_k)
          (fun u => Paper.CircuitDisintegration.marginalDist L d M_k u.1) Prod.snd i_sub j_sub := by
      rw [pairMean_eq_integral_condCovOn (Fset k) hij hiF hjF]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => sum_congr rfl fun x _ => ?_)
      simp only [Cov, dif_pos hk, j_k]
    rw [hcov_eq]
    have hgap := oldOf_row_gap (hCold hjk_C)
    have hrow : w + 1 ≤ natDist i₀.1.1 j_k.1.1 := by unfold natDist; omega
    have hspan : spanAtLeast (blockOf L d i_sub.1) (blockOf L d j_sub.1) (R k) := by
      dsimp only [R, i_sub, j_sub]; rw [dif_pos hk]
      exact (row_dist_to_block_dist hd hN hrow).1
    exact hprop1 (R k) M_k i_sub j_sub P hP (fun x => hPun x.1 (hMk_sub x.2)) hProw hspan

/-! ## 2. Mask Splitting, `trials` Linearity, and Concrete `StrictRegionalSite` -/

/-- Linearity of `FinalLayer.trials p h` in a finite weighted sum of functions. -/
theorem trials_weighted_sum {α : Type*} (s : Finset α) (wt : α → ℝ)
    (p : ℝ) : ∀ (h : ℕ) (f : α → ℕ → ℝ),
    trials p h (fun k => ∑ a ∈ s, wt a * f a k) =
      ∑ a ∈ s, wt a * trials p h (f a) := by
  intro h
  induction h with
  | zero => intro f; simp [trials]
  | succ h ih =>
    intro f
    simp only [trials]
    rw [ih (fun a k => f a k), ih (fun a k => f a (k + 1)), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring

/-- Factoring the full i.i.d. Bernoulli(`γ`) mask weight over a partition `univ = Rest ⊔ Y`. -/
theorem maskWeight_split {V : Type} [DecidableEq V] [Fintype V]
    (Y : Finset V) (γ : ℝ) (f : Finset V → ℝ) :
    let Rest : Finset V := univ \ Y
    (∑ S : Finset V, maskWeight γ S * f S) =
      ∑ S_rest ∈ Rest.powerset, maskWeightOn Rest γ S_rest *
        ∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * f (S_rest ∪ S_old) := by
  intro Rest
  have hdj : Disjoint Rest Y := disjoint_sdiff_self_left
  have hun : Rest ∪ Y = univ := by ext v; simp [Rest]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun S _ => (S ∩ Rest, S ∩ Y)) ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro S₁ _ S₂ _ heq
    have h1 : S₁ ∩ Rest = S₂ ∩ Rest := congrArg Prod.fst heq
    have h2 : S₁ ∩ Y = S₂ ∩ Y := congrArg Prod.snd heq
    ext v
    by_cases hv : v ∈ Y
    · have := Finset.ext_iff.mp h2 v; simpa [hv] using this
    · have hvR : v ∈ Rest := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      have := Finset.ext_iff.mp h1 v; simpa [hvR] using this
  · rintro ⟨Sr, So⟩ hmem
    have ⟨hSr, hSo⟩ := mem_product.mp hmem
    have hSr' : Sr ⊆ Rest := mem_powerset.mp hSr
    have hSo' : So ⊆ Y := mem_powerset.mp hSo
    refine ⟨Sr ∪ So, mem_univ _, Prod.ext ?_ ?_⟩
    · ext v; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h2, hR⟩
        · exact h1
        · exact absurd (hSo' h2) (mem_sdiff.mp hR).2
      · intro h1; exact ⟨Or.inl h1, hSr' h1⟩
    · ext v; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h2, hY⟩
        · exact absurd hY (mem_sdiff.mp (hSr' h1)).2
        · exact h2
      · intro h2; exact ⟨Or.inr h2, hSo' h2⟩
  · intro S _
    have hS_eq : (S ∩ Rest) ∪ (S ∩ Y) = S := by
      rw [← Finset.inter_union_distrib_left, hun, inter_univ]
    have hdisj_S : Disjoint (S ∩ Rest) (S ∩ Y) := hdj.mono inter_subset_right inter_subset_right
    have hcard_S : S.card = (S ∩ Rest).card + (S ∩ Y).card := by
      conv_lhs => rw [← hS_eq]
      exact Finset.card_union_of_disjoint hdisj_S
    have hsdiff_eq : univ \ S = (Rest \ (S ∩ Rest)) ∪ (Y \ (S ∩ Y)) := by
      ext v; simp [Rest]; tauto
    have hdisj_c : Disjoint (Rest \ (S ∩ Rest)) (Y \ (S ∩ Y)) := hdj.mono sdiff_subset sdiff_subset
    have hcard_c : (univ \ S).card = (Rest \ (S ∩ Rest)).card + (Y \ (S ∩ Y)).card := by
      rw [hsdiff_eq, Finset.card_union_of_disjoint hdisj_c]
    have hmw : maskWeight γ S = maskWeightOn Rest γ (S ∩ Rest) * maskWeightOn Y γ (S ∩ Y) := by
      unfold maskWeight maskWeightOn
      rw [if_pos inter_subset_right, if_pos inter_subset_right, hcard_S, hcard_c,
        Finset.card_sdiff inter_subset_right, Finset.card_sdiff inter_subset_right, pow_add, pow_add]
      ring
    rw [hS_eq, hmw, mul_assoc]

/-- Sum of `maskWeightOn A γ S` over `S ∈ A.powerset` equals `1`. -/
theorem maskWeightOn_sum_one {V : Type} [DecidableEq V] (A : Finset V) (γ : ℝ) :
    ∑ S ∈ A.powerset, maskWeightOn A γ S = 1 := by
  have h := maskWeightOn_pushforward_pattern (Y := A) (h := 0) (N := 0) γ
    (fun rc => Fin.elim0 rc.1) (fun rc => Fin.elim0 rc.1)
    (fun rc₁ => Fin.elim0 rc₁.1) (fun rc => Fin.elim0 rc.1)
  have hfilt : A.powerset.filter (fun S => ∀ rc : Fin 0 × Fin 0,
      decide (Fin.elim0 rc.1 ∈ S) = Fin.elim0 rc.1) = A.powerset := by
    ext S; simp
  have hpw : patternWeight (h := 0) (N := 0) γ (fun rc => Fin.elim0 rc.1) = 1 := by
    simp [patternWeight]
  simpa [hfilt, hpw] using h

theorem maskWeightOn_nonneg {V : Type} [DecidableEq V] {A S : Finset V} {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : 0 ≤ maskWeightOn A γ S := by
  unfold maskWeightOn
  split_ifs
  · exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

/-- **Lower-Half Geometry (`w ≤ L / 4`, `N ≥ 8`):**
When `(blockOf L d i₀).1 ≥ N / 2`, every coarse block `(r, c)` in the top `h = N / 8` block rows
lies strictly inside `oldOf w i₀` (`∀ x ∈ blockSites L d (r, c), x.1.1 + w < i₀.1.1`)! -/
theorem lower_half_blocks_in_oldOf {L d w : ℕ} (hd : 16 ≤ d) (hN8 : 8 ≤ N_of_Ld L d)
    (hw : w ≤ L / 4) {i₀ : Site L} (hlow : N_of_Ld L d / 2 ≤ (blockOf L d i₀).1)
    {r c : ℕ} (hr : r < N_of_Ld L d / 8) (_hc : c < N_of_Ld L d) :
    blockSites L d (r, c) ⊆ oldOf w i₀ := by
  set N := N_of_Ld L d
  set K := K_of_d d
  set M := N * K
  have hN : 1 ≤ N := by omega
  have hK : 1 ≤ K := K_of_d_pos (by omega)
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega : 1 ≤ d) hN
  have hq : 0 < L / M := by omega
  intro x hx
  have hbx : blockOf L d x = (r, c) := (mem_filter.mp hx).2
  have hx_row_lt : x.1.1 < axisStart L M ((r + 1) * K) := by
    have hsp := axisIndex_spec hM hq x.1.2
    have hdiv : axisIndex L M x.1.1 / K = r := congrArg Prod.fst hbx
    have hcell_lt : axisIndex L M x.1.1 + 1 ≤ (r + 1) * K := by
      have h1 := Nat.div_add_mod (axisIndex L M x.1.1) K
      have h2 := Nat.mod_lt (axisIndex L M x.1.1) hK
      have hmul : (r + 1) * K = r * K + K := by ring
      have hcm : K * (axisIndex L M x.1.1 / K) = r * K := by rw [hdiv, mul_comm]
      omega
    exact lt_of_lt_of_le hsp.2 (axisStart_mono hcell_lt)
  have hi_row_ge : axisStart L M ((blockOf L d i₀).1 * K) ≤ i₀.1.1 := by
    have hsp := axisIndex_spec hM hq i₀.1.2
    have hcell_ge : (blockOf L d i₀).1 * K ≤ axisIndex L M i₀.1.1 := by
      have h1 := Nat.div_add_mod (axisIndex L M i₀.1.1) K
      change K * (blockOf L d i₀).1 + _ = _ at h1
      have hcm : K * (blockOf L d i₀).1 = (blockOf L d i₀).1 * K := mul_comm _ _
      omega
    exact le_trans (axisStart_mono hcell_ge) hsp.1
  have hgap_bl : 16 * ((blockOf L d i₀).1 - (r + 1)) ≥ 5 * N := by omega
  have hgap_cell : (blockOf L d i₀).1 * K - (r + 1) * K = ((blockOf L d i₀).1 - (r + 1)) * K := by
    rw [Nat.sub_mul]
  have hle_bl : (r + 1) * K ≤ (blockOf L d i₀).1 * K := Nat.mul_le_mul_right K (by omega)
  have haxis_gap := axisStart_gap_ge (L := L) (M := M) hle_bl
  rw [hgap_cell] at haxis_gap
  have hL_div := Nat.div_add_mod L M
  have hL_mod := Nat.mod_lt L hM
  have h16_ineq : 4 * L < 16 * (((blockOf L d i₀).1 - (r + 1)) * K * (L / M)) := by
    have h5M : 5 * (M * (L / M)) ≤ 16 * (((blockOf L d i₀).1 - (r + 1)) * K * (L / M)) := by
      calc 5 * (M * (L / M))
          = (5 * N) * (K * (L / M)) := by dsimp only [M]; ring
        _ ≤ (16 * ((blockOf L d i₀).1 - (r + 1))) * (K * (L / M)) := Nat.mul_le_mul_right _ hgap_bl
        _ = 16 * (((blockOf L d i₀).1 - (r + 1)) * K * (L / M)) := by ring
    have h4M : 4 * M ≤ M * (L / M) := by
      have : 4 ≤ L / M := by omega
      calc 4 * M = M * 4 := mul_comm _ _
        _ ≤ M * (L / M) := Nat.mul_le_mul_left M this
    omega
  have hrow_strict : x.1.1 + w < i₀.1.1 := by omega
  -- `x.1.1 + w < i₀.1.1` implies `x ∈ pastOf i₀` and `x ∉ windowOf w i₀`, hence `x ∈ oldOf w i₀`!
  have hx_past : x ∈ pastOf i₀ := by
    simp only [pastOf, mem_filter, mem_univ, true_and, rowMajor, Equiv.coe_fn_symm_mk, Fin.lt_def]
    have hx_col : x.2.1 < L := x.2.2
    have h1 : (x.1.1 + 1) * L ≤ i₀.1.1 * L := Nat.mul_le_mul_right L (by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega
  refine mem_sdiff.mpr ⟨hx_past, fun hwin => ?_⟩
  have hle := (mem_filter.mp hwin).2
  omega

/-- Monotonicity of `blockOf L d` in the physical row coordinate. -/
theorem blockOf_row_mono {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {x y : Site L} (hxy : x.1.1 ≤ y.1.1) :
    (blockOf L d x).1 ≤ (blockOf L d y).1 := by
  set M := N_of_Ld L d * K_of_d d
  have hM : 0 < M := Nat.mul_pos hN (K_of_d_pos hd)
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hq : 0 < L / M := by omega
  have hcell : axisIndex L M x.1.1 ≤ axisIndex L M y.1.1 := by
    by_contra hlt
    have hx := axisIndex_spec hM hq x.1.2
    have hy := axisIndex_spec hM hq y.1.2
    have hmono := axisStart_mono (L := L) (M := M) (show axisIndex L M y.1.1 + 1 ≤ axisIndex L M x.1.1 by omega)
    omega
  exact Nat.div_le_div_right hcell

/-- Integrability of `deltaSite (circuitBorn L d U) T w i` under `circuitHaar`. -/
theorem integrable_deltaSite {L d : ℕ} (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Integrable (fun U => deltaSite (circuitBorn L d U) T w i)
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  by_cases hi : i ∈ T
  · have heq : (fun U => deltaSite (circuitBorn L d U) T w i) =
        fun U => residualNorm (residualTable (circuitBorn L d U) (retainedWindow T w i) (retainedOld T w i) i) := by
      funext U
      have hdisj : Disjoint (retainedWindow T w i) (retainedOld T w i) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [retainedWindow, retainedOld, oldOf, mem_inter, mem_sdiff] at h1 h2
        exact h2.2.2 h1.2
      have hun : retainedWindow T w i ∪ retainedOld T w i = T ∩ pastOf i := by
        ext v; simp only [retainedWindow, retainedOld, oldOf, mem_union, mem_inter, mem_sdiff]
        have hsub := windowOf_subset_pastOf w i
        constructor
        · rintro (⟨hT, hw⟩ | ⟨hT, hp, _⟩)
          · exact ⟨hT, hsub hw⟩
          · exact ⟨hT, hp⟩
        · rintro ⟨hT, hp⟩; by_cases hw : v ∈ windowOf w i <;> [exact Or.inl ⟨hT, hw⟩; exact Or.inr ⟨hT, hp, hw⟩]
      rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) hdisj i, hun]
      unfold deltaSite; rw [if_pos hi]
    rw [heq]; exact integrable_residualNorm (retainedWindow T w i) (retainedOld T w i) i
  · have heq : (fun U => deltaSite (circuitBorn L d U) T w i) = fun _ => 0 := by
      funext U; unfold deltaSite; rw [if_neg hi]
    rw [heq]; exact integrable_const 0

/-- Measurability of `rowSampler (circuitBorn L d U) T w z` for any fixed `T, w, z`. -/
theorem measurable_rowSampler {L d : ℕ} (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) :
    Measurable (fun U => rowSampler (circuitBorn L d U) T w z) := by
  unfold rowSampler
  refine Finset.measurable_prod T fun s _ => ?_
  unfold condBitOn bit condFalseOn
  have hm_meas : Measurable fun U => marginalOn (circuitBorn L d U) (retainedWindow T w s) (pad T z) :=
    Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
  have hnum : Measurable fun U =>
      ∑ y ∈ univ.filter (fun y => agreeOn (retainedWindow T w s) (pad T z) y ∧ y s = false), circuitBorn L d U y :=
    Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
  have hcf : Measurable fun U =>
      if marginalOn (circuitBorn L d U) (retainedWindow T w s) (pad T z) = 0 then (1 / 2 : ℝ)
      else (∑ y ∈ univ.filter (fun y => agreeOn (retainedWindow T w s) (pad T z) y ∧ y s = false), circuitBorn L d U y) /
        marginalOn (circuitBorn L d U) (retainedWindow T w s) (pad T z) :=
    Measurable.ite (measurableSet_eq_fun hm_meas measurable_const) measurable_const (hnum.div hm_meas)
  cases pad T z s
  · simpa using hcf
  · simpa using measurable_const.sub hcf

/-- Measurability of `rowSampler (bornProb (applyAllSingles (fun _ => V) (circuitState L d U))) T w z`. -/
theorem measurable_rowSampler_rotated {L d : ℕ} (V : Gate Qubit) (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) :
    Measurable (fun U =>
      rowSampler (bornProb (applyAllSingles (fun _ => V) (circuitState L d U))) T w z) := by
  have hborn_m : ∀ x : Site L → Bool,
      Measurable (fun U => bornProb (applyAllSingles (fun _ => V) (circuitState L d U)) x) := fun x => by
    unfold bornProb
    have hst : ∀ a : Config (Site L),
        Measurable (fun U => applyAllSingles (fun _ => V) (circuitState L d U) a) := fun a => by
      have hfold : ∀ (vs : List (Site L)) (ψ : (Fin (circuitEdges L d).length → Gate EdgeSpace) → State (Site L)),
          (∀ c, Measurable (fun U => ψ U c)) →
          ∀ c, Measurable (fun U => vs.foldl (fun s v => applySingle v V s) (ψ U) c) := by
        intro vs
        induction vs with
        | nil => intro ψ hψ c; exact hψ c
        | cons v vs ih =>
          intro ψ hψ c
          refine ih (fun U => applySingle v V (ψ U)) (fun c' => ?_) c
          unfold applySingle
          exact Finset.measurable_sum _ fun q _ => measurable_const.mul (hψ _)
      exact hfold (univ : Finset (Site L)).toList (fun U => circuitState L d U)
        (fun c => (continuous_circuitState L d c).measurable) a
    exact (hst _).norm.pow_const 2
  unfold rowSampler
  refine Finset.measurable_prod T fun s _ => ?_
  unfold condBitOn bit condFalseOn
  have hm_meas : Measurable fun U =>
      marginalOn (bornProb (applyAllSingles (fun _ => V) (circuitState L d U))) (retainedWindow T w s) (pad T z) :=
    Finset.measurable_sum _ fun x _ => hborn_m x
  have hnum : Measurable fun U =>
      ∑ y ∈ univ.filter (fun y => agreeOn (retainedWindow T w s) (pad T z) y ∧ y s = false),
        bornProb (applyAllSingles (fun _ => V) (circuitState L d U)) y :=
    Finset.measurable_sum _ fun x _ => hborn_m x
  have hcf : Measurable fun U =>
      if marginalOn (bornProb (applyAllSingles (fun _ => V) (circuitState L d U))) (retainedWindow T w s) (pad T z) = 0
      then (1 / 2 : ℝ)
      else (∑ y ∈ univ.filter (fun y => agreeOn (retainedWindow T w s) (pad T z) y ∧ y s = false),
            bornProb (applyAllSingles (fun _ => V) (circuitState L d U)) y) /
        marginalOn (bornProb (applyAllSingles (fun _ => V) (circuitState L d U))) (retainedWindow T w s) (pad T z) :=
    Measurable.ite (measurableSet_eq_fun hm_meas measurable_const) measurable_const (hnum.div hm_meas)
  cases pad T z s
  · simpa using hcf
  · simpa using measurable_const.sub hcf

/-- Universal symmetry of `tv`. -/
private theorem tv_comm {α : Type*} [Fintype α] (p q : α → ℝ) : tv p q = tv q p := by
  unfold tv; congr 1; exact sum_congr rfl fun x _ => abs_sub_comm _ _

/-- Universal bound: `tv p q ≤ 1` for any two probability distributions (`≥ 0`, sum `1`). -/
theorem tv_le_one_of_prob {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsp : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (hsq : ∑ x, q x = 1) :
    tv p q ≤ 1 := by
  unfold tv
  have hle : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := sum_le_sum fun x _ => by
    calc |p x - q x| ≤ |p x| + |q x| := abs_sub (p x) (q x)
      _ = p x + q x := by rw [abs_of_nonneg (hp x), abs_of_nonneg (hq x)]
  rw [Finset.sum_add_distrib, hsp, hsq] at hle
  linarith

/-- Nonnegativity and normalization of `Sampler.marginalDist` and `rowSampler`. -/
theorem rowSampler_nonneg {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) :
    0 ≤ rowSampler p T w z :=
  prod_nonneg fun _ _ => condBitOn_nonneg hp _ _ _ _

theorem rowSampler_sum_one {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    ∑ z : ↥T → Bool, rowSampler p T w z = 1 := by
  have hsum_hyb : ∀ t ≤ L * L, ∑ z : ↥T → Bool, hybridDist p T w t z = 1 := by
    intro t ht
    -- At `t = L * L`, `hybridDist = marginalDist` which sums to `1`; each `PrefixChange` preserves sum!
    have hstep : ∀ k < L * L,
        (∑ z : ↥T → Bool, hybridDist p T w k z) = ∑ z : ↥T → Bool, hybridDist p T w (k + 1) z := by
      intro k hk
      rcases hybridDist_prefixChange hp hsum T w k hk with ⟨heq, _⟩ | ⟨m, μ, a, b, K, _, hK, hp1, hp2, _⟩
      · rw [heq]
      · rw [hp1, hp2]
        simp only [push]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply sum_congr rfl; intro idx _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        have h1 : ∀ c : ℝ, ∑ bitv : Bool, ∑ z : ↥T → Bool, μ idx * (bit c bitv * K idx bitv z) = μ idx := fun c => by
          have hinner : ∀ bitv : Bool,
              (∑ z : ↥T → Bool, μ idx * (bit c bitv * K idx bitv z)) = μ idx * bit c bitv := fun bitv => by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum, (hK idx).2 bitv, mul_one]
          simp_rw [hinner, ← Finset.mul_sum]
          have : ∑ bitv : Bool, bit c bitv = 1 := by simp [bit]
          rw [this, mul_one]
        rw [h1 (a idx), h1 (b idx)]
    have hfull : ∑ z : ↥T → Bool, hybridDist p T w (L * L) z = 1 := by
      rw [hybridDist_full hp hsum]
      unfold Paper.Sampler.marginalDist marginalOn
      rw [← hsum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict T) (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro z _
      apply sum_congr _ (fun _ _ => rfl)
      ext x; simp only [mem_filter, mem_univ, true_and, agreeOn_pad_iff Subset.rfl, funext_iff, Paper.Sampler.restrict]
    -- Backward induction from `L * L` down to `t`:
    generalize hrem : L * L - t = rem
    induction rem generalizing t with
    | zero =>
      have ht_eq : t = L * L := by omega
      rw [ht_eq]; exact hfull
    | succ rem ih =>
      have ht_lt : t < L * L := by omega
      rw [hstep t ht_lt]
      exact ih (t + 1) (by omega) (by omega)
  rw [← hybridDist_zero]
  exact hsum_hyb 0 (Nat.zero_le _)

theorem sampler_marginalDist_nonneg {V : Type} [DecidableEq V] [Fintype V]
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (T : Finset V) (z : ↥T → Bool) :
    0 ≤ Paper.Sampler.marginalDist p T z :=
  marginalOn_nonneg hp T (pad T z)

theorem sampler_marginalDist_sum_one {V : Type} [DecidableEq V] [Fintype V]
    {p : (V → Bool) → ℝ} (hsum : ∑ x, p x = 1) (T : Finset V) :
    ∑ z : ↥T → Bool, Paper.Sampler.marginalDist p T z = 1 := by
  unfold Paper.Sampler.marginalDist marginalOn
  rw [← hsum, ← Finset.sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict T) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro z _
  apply sum_congr _ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_univ, true_and, agreeOn_pad_iff Subset.rfl, funext_iff, Paper.Sampler.restrict]

/-- Integrability of `tv (Sampler.marginalDist (circuitBorn L d U) T) (rowSampler (circuitBorn L d U) T w)`. -/
theorem integrable_tv_retained {L d : ℕ} (T : Finset (Site L)) (w : ℕ) :
    Integrable (fun U =>
      tv (Paper.Sampler.marginalDist (circuitBorn L d U) T)
         (rowSampler (circuitBorn L d U) T w))
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  have hmeas : Measurable (fun U =>
      tv (Paper.Sampler.marginalDist (circuitBorn L d U) T)
         (rowSampler (circuitBorn L d U) T w)) := by
    unfold tv
    refine (Finset.measurable_sum _ fun z _ => ?_).div measurable_const
    have hm1 : Measurable fun U => Paper.Sampler.marginalDist (circuitBorn L d U) T z :=
      Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
    exact continuous_abs.measurable.comp (hm1.sub (measurable_rowSampler T w z))
  refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ tv (Paper.Sampler.marginalDist (circuitBorn L d U) T) (rowSampler (circuitBorn L d U) T w) := by
    unfold tv; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact tv_le_one_of_prob
    (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U) T)
    (sampler_marginalDist_sum_one (circuitBorn_sum L d U) T)
    (rowSampler_nonneg (circuitBorn_nonneg L d U) T w)
    (rowSampler_sum_one (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) T w)

/-- Integrability of `tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)`. -/
theorem integrable_tv_channel {L d : ℕ} (N : QubitChannel) (w : ℕ) :
    Integrable (fun U => tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U))
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  have ⟨hlo, hle, hhi⟩ := lam_bounds N
  have hrb := rate_bounds hlo hle hhi
  have hmeas_nb : ∀ x : Site L → Bool, Measurable (fun U => noisyBorn N (circuitState L d U) x) := fun x => by
    unfold noisyBorn
    exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        ((Complex.continuous_conj.measurable.comp (continuous_circuitState L d a).measurable).mul
          measurable_const).mul (continuous_circuitState L d b).measurable)
  have hmeas_cs : ∀ x : Site L → Bool, Measurable (fun U => channelSamplerLaw (d := d) N w U x) := fun x => by
    unfold channelSamplerLaw push
    refine Finset.measurable_sum (univ : Finset (Finset (Site L))) fun S _ =>
      measurable_const.mul (Finset.measurable_sum (univ : Finset (↥(univ \ S) → Bool)) fun z _ =>
        (measurable_rowSampler_rotated (eigenUnitary N) (univ \ S) w z).mul measurable_const)
  have hmeas : Measurable (fun U => tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)) := by
    unfold tv
    exact (Finset.measurable_sum _ fun x _ => continuous_abs.measurable.comp ((hmeas_nb x).sub (hmeas_cs x))).div measurable_const
  refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U) := by
    unfold tv; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hγ0 : 0 ≤ gammaEff N := hrb.1
  have hγ1 : gammaEff N ≤ 1 := hrb.2.1
  have hb0 : 0 ≤ fillBias N := hrb.2.2.1
  have hb1 : fillBias N ≤ 1 := hrb.2.2.2.1
  have hrot_norm : normSqState (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U)) = 1 := by
    have hfold : ∀ (vs : List (Site L)) (ψ : State (Site L)),
        normSqState (vs.foldl (fun s v => applySingle v (eigenUnitary N) s) ψ) = normSqState ψ := by
      intro vs
      induction vs with
      | nil => intro ψ; rfl
      | cons v vs ih => intro ψ; exact (ih _).trans (applySingle_normSq v (eigenUnitary N) ψ)
    exact (hfold (univ : Finset (Site L)).toList (circuitState L d U)).trans (circuitState_normSq L d U)
  have hborn_sum : ∑ y : Site L → Bool, bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U)) y = 1 :=
    bornProb_sum _ hrot_norm
  have hnb_nn : ∀ x, 0 ≤ noisyBorn N (circuitState L d U) x := fun x => by
    rw [noisyBorn_eq_mask_mixture]
    refine sum_nonneg fun S _ => mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
    · unfold retained
      exact sum_nonneg fun y _ => mul_nonneg (bornProb_nonneg _ y)
        (prod_nonneg fun _ _ => by split_ifs <;> norm_num)
    · exact prod_nonneg fun v _ => by cases x v <;> simp [bit] <;> linarith
  have hnb_sum : ∑ x : Site L → Bool, noisyBorn N (circuitState L d U) x = 1 := by
    simp_rw [noisyBorn_eq_readout_push]
    rw [Finset.sum_comm]
    have hinner : ∀ y : Site L → Bool,
        (∑ x : Site L → Bool, bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U)) y *
          ∏ v : Site L, readout (lamHi N) (lamLo N) (y v) (x v)) =
        bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U)) y := fun y => by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : ∀ v : Site L, ∑ b : Bool, readout (lamHi N) (lamLo N) (y v) b = 1 := fun v => by
        cases y v <;> simp [readout, bit]
      simp_rw [h1, Finset.prod_const_one, mul_one]
    simp_rw [hinner]; exact hborn_sum
  have hcs_nn : ∀ x, 0 ≤ channelSamplerLaw N w U x := fun x => by
    unfold channelSamplerLaw push
    refine sum_nonneg fun S _ => mul_nonneg (mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _))
      (sum_nonneg fun z _ => mul_nonneg (rowSampler_nonneg (bornProb_nonneg _) _ w z)
        ((fillKernel_stochastic hb0 hb1 S).1 z x))
  have hcs_sum : ∑ x : Site L → Bool, channelSamplerLaw N w U x = 1 := by
    unfold channelSamplerLaw push
    rw [Finset.sum_comm]
    have hinner : ∀ S : Finset (Site L),
        (∑ x : Site L → Bool, maskWeight (gammaEff N) S *
          ∑ z : ↥(univ \ S) → Bool,
            rowSampler (bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))) (univ \ S) w z *
              fillKernel (fillBias N) S z x) =
        maskWeight (gammaEff N) S := fun S => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∀ z, ∑ x : Site L → Bool,
          rowSampler (bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))) (univ \ S) w z *
            fillKernel (fillBias N) S z x =
          rowSampler (bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))) (univ \ S) w z := fun z => by
        rw [← Finset.mul_sum, (fillKernel_stochastic hb0 hb1 S).2 z, mul_one]
      simp_rw [h2]
      rw [rowSampler_sum_one (bornProb_nonneg _) hborn_sum (univ \ S) w, mul_one]
    simp_rw [hinner]
    rw [← Finset.powerset_univ]; exact mask_normalized (gammaEff N)
  exact tv_le_one_of_prob hnb_nn hnb_sum hcs_nn hcs_sum

/-- **Concrete `StrictRegionalSite` for EVERY Site `i₀ : Site L` (Upper + Lower Halves):**
Given `d ≥ 16`, `8 ≤ N_of_Ld L d`, `w ≤ L / 4`, `γ ∈ [0, 1]`, and concrete Proposition 1 at depth `d`,
the mask-and-circuit-averaged local error `Δ(i₀)` satisfies `StrictRegionalSite` with
`L_param = 40 d K_d`, `M = blockCap d = (40 d K_d)^2`, and `h = N / 8`! -/
theorem step_error_strictRegionalSite {L d w : ℕ} {γ : ℝ}
    (hd : 16 ≤ d) (hN8 : 8 ≤ N_of_Ld L d) (hw : w ≤ L / 4) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hprop1 : ∀ (R : ℕ) (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) (P : Labels),
      P ⊆ grid (N_of_Ld L d) →
      (∀ x : {x : Site L // x ∈ M_sites}, blockOf L d x.1 ∉ P) →
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) →
      spanAtLeast (blockOf L d i₀.1) (blockOf L d j₀.1) R →
      StrictPairRecords (N_of_Ld L d) R P.card
        (pairMean (circuitFlipMeasure L d M_sites)
          (fun u => Paper.CircuitDisintegration.marginalDist L d M_sites u.1) Prod.snd i₀ j₀))
    (i₀ : Site L) :
    StrictRegionalSite (40 * (d : ℝ) * (K_of_d d : ℝ)) γ (blockCap d)
      (L * L) (N_of_Ld L d) w (N_of_Ld L d / 8)
      (∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i₀)
        ∂circuitHaar (Fin (circuitEdges L d).length)) := by
  set N := N_of_Ld L d
  set h := N / 8
  set L_param : ℝ := 40 * (d : ℝ) * (K_of_d d : ℝ)
  have hN : 1 ≤ N := by omega
  have hL2 : 2 ≤ L := by
    have hK := K_of_d_pos (by omega : 1 ≤ d)
    have hdiv_le : N * (20 * d * K_of_d d) ≤ L := Nat.div_mul_le_self L (20 * d * K_of_d d)
    have hmul : 20 * d * K_of_d d ≥ 320 := by nlinarith
    have h8 : 8 * (20 * d * K_of_d d) ≤ N * (20 * d * K_of_d d) := Nat.mul_le_mul_right _ hN8
    omega
  -- Pull `∑ S` outside `∫ U` using `integral_finset_sum`!
  have hpull :
      (∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i₀)
        ∂circuitHaar (Fin (circuitEdges L d).length)) =
      ∑ S : Finset (Site L), maskWeight γ S *
        (∫ U, deltaSite (circuitBorn L d U) (univ \ S) w i₀
          ∂circuitHaar (Fin (circuitEdges L d).length)) := by
    rw [integral_finset_sum _ fun S _ => (integrable_deltaSite (univ \ S) w i₀).const_mul _]
    exact sum_congr rfl fun S _ => integral_const_mul _ _
  rw [hpull]
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S := fun S =>
    mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
  have hmw_sum : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← Finset.powerset_univ]; exact mask_normalized γ
  -- Split by whether `i₀` lies in the upper half `(blockOf L d i₀).1 < N / 2` or lower half `N / 2 ≤ (blockOf L d i₀).1`!
  by_cases hupper : (blockOf L d i₀).1 < N / 2
  · -- **CASE 1 (Upper half):** `h = N / 8` unread future block rows `N / 2 ≤ r < N / 2 + h` strictly below `i₀`!
    left
    let P : Labels := (Ico (N / 2) (N / 2 + h)).image fun r => (r, 0)
    have hP_card : P.card = h := by
      rw [card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab), Nat.card_Ico]; omega
    have hP_grid : P ⊆ grid N := fun p hp => by
      rcases mem_image.mp hp with ⟨r, hr, rfl⟩
      have hr' := mem_Ico.mp hr
      exact grid_mem.mpr ⟨by omega, by omega⟩
    have hP_row : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1 := by
      intro a ha b hb hne hfst
      rcases mem_image.mp ha with ⟨r1, _, rfl⟩
      rcases mem_image.mp hb with ⟨r2, _, rfl⟩
      dsimp only at hfst; subst hfst; exact hne rfl
    refine StrictRegionalHistory.mix (fun S => maskWeight γ S)
      (fun S => ∫ U, deltaSite (circuitBorn L d U) (univ \ S) w i₀ ∂circuitHaar (Fin (circuitEdges L d).length))
      hmw_nn hmw_sum.le (fun S => ?_) le_rfl
    by_cases hiS : i₀ ∈ univ \ S
    · -- Express `∫ U, deltaSite` as `meanResidual L d (retainedWindow (univ \ S) w i₀) (retainedOld (univ \ S) w i₀) i₀`
      have hdisj : Disjoint (retainedWindow (univ \ S) w i₀) (retainedOld (univ \ S) w i₀) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [retainedWindow, retainedOld, oldOf, mem_inter, mem_sdiff] at h1 h2
        exact h2.2.2 h1.2
      have hun : retainedWindow (univ \ S) w i₀ ∪ retainedOld (univ \ S) w i₀ = (univ \ S) ∩ pastOf i₀ := by
        ext v; simp only [retainedWindow, retainedOld, oldOf, mem_union, mem_inter, mem_sdiff]
        have hsub := windowOf_subset_pastOf w i₀
        constructor
        · rintro (⟨hT, hw'⟩ | ⟨hT, hp, _⟩)
          · exact ⟨hT, hsub hw'⟩
          · exact ⟨hT, hp⟩
        · rintro ⟨hT, hp⟩; by_cases hw' : v ∈ windowOf w i₀ <;> [exact Or.inl ⟨hT, hw'⟩; exact Or.inr ⟨hT, hp, hw'⟩]
      have hmr_eq : (∫ U, deltaSite (circuitBorn L d U) (univ \ S) w i₀
            ∂circuitHaar (Fin (circuitEdges L d).length)) =
          meanResidual L d (retainedWindow (univ \ S) w i₀) (retainedOld (univ \ S) w i₀) i₀ := by
        unfold meanResidual
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        dsimp only
        rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) hdisj i₀, hun]
        unfold deltaSite; rw [if_pos hiS]
      dsimp only
      rw [hmr_eq, ← hP_card]
      refine meanResidual_strictRegionalHistory (by omega) hN hprop1 hdisj
        (fun h => not_mem_pastOf i₀ (windowOf_subset_pastOf w i₀ (mem_inter.mp h).2))
        (fun h => not_mem_pastOf i₀ (mem_sdiff.mp (mem_inter.mp h).2).1)
        inter_subset_right hP_grid ?_ hP_row
      intro x hx hxp
      rcases mem_image.mp hxp with ⟨r, hr, hreq⟩
      have hr_ge : N / 2 ≤ r := (mem_Ico.mp hr).1
      have hx_row_le : x.1.1 ≤ i₀.1.1 := by
        rw [hun, mem_insert] at hx
        rcases hx with rfl | hx'
        · exact le_rfl
        · have hp := (mem_filter.mp (mem_inter.mp hx').2).2
          simp only [rowMajor, Equiv.coe_fn_symm_mk, Fin.lt_def] at hp
          by_contra hgt
          have h1 : (i₀.1.1 + 1) * L ≤ x.1.1 * L := Nat.mul_le_mul_right L (by omega)
          rw [Nat.add_mul, one_mul] at h1
          have hi_col := i₀.2.2
          omega
      have hbr := blockOf_row_mono (by omega) hN hx_row_le
      have : (blockOf L d x).1 = r := congrArg Prod.fst hreq.symm
      omega
    · have h0 : (∫ U, deltaSite (circuitBorn L d U) (univ \ S) w i₀
            ∂circuitHaar (Fin (circuitEdges L d).length)) = 0 := by
        have : (fun U => deltaSite (circuitBorn L d U) (univ \ S) w i₀) = fun _ => 0 := by
          funext U; unfold deltaSite; rw [if_neg hiS]
        rw [this]; simp
      dsimp only; rw [h0]; exact strictRegionalHistory_zero _ _ _ _ _
  · -- **CASE 2 (Lower half):** `N / 2 ≤ (blockOf L d i₀).1`! Split mask over `Rest ⊔ Y` with `Y = oldOf w i₀`!
    right
    have hlow : N / 2 ≤ (blockOf L d i₀).1 := by omega
    let Y : Finset (Site L) := oldOf w i₀
    let Rest : Finset (Site L) := univ \ Y
    have hi_notY : i₀ ∉ Y := fun h => not_mem_pastOf i₀ (mem_sdiff.mp h).1
    have hwin_sub_Rest : windowOf w i₀ ⊆ Rest := fun v hv =>
      mem_sdiff.mpr ⟨mem_univ v, fun hY => (mem_sdiff.mp hY).2 hv⟩
    -- Define the `h × N` grid of coarse blocks inside `Y = oldOf w i₀`!
    let blk : Fin h → Fin N → Finset (Site L) := fun r c => blockSites L d (r.1, c.1)
    have hblk_sub : ∀ r c, blk r c ⊆ Y := fun r c =>
      lower_half_blocks_in_oldOf hd hN8 hw hlow r.2 c.2
    have hblk_pw : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (blk r₁ c₁) (blk r₂ c₂) := by
      intro r₁ c₁ r₂ c₂ hne
      rw [Finset.disjoint_left]; intro x h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      have heq := e1.symm.trans e2
      exact hne (Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq)))
    have hblk_pos : ∀ r c, 0 < (blk r c).card := fun r c => by
      have hv : (r.1, c.1) ∈ grid N := grid_mem.mpr ⟨show r.1 < N by omega, c.2⟩
      have hbd : (20 * d * K_of_d d) ^ 2 ≤ (blk r c).card :=
        (blockSites_card_bounds (by omega : 1 ≤ d) hN hv).1
      have hK := K_of_d_pos (by omega : 1 ≤ d)
      have : 0 < (20 * d * K_of_d d) ^ 2 := by positivity
      omega
    have hblk_cap : ∀ r c, (blk r c).card ≤ blockCap d := fun r c =>
      (blockSites_card_bounds (by omega : 1 ≤ d) hN
        (grid_mem.mpr ⟨show r.1 < N by omega, c.2⟩)).2
    -- Apply `SingleSiteConcrete.lower_half_mask_coupling` for every `S_rest ∈ Rest.powerset`!
    have hcouple : ∀ S_rest ∈ Rest.powerset,
        ∃ F_sr : ℕ → ℕ → ℕ → ℝ,
          (∀ k ≤ h, ∀ j s, j + 1 + s ≤ min k w →
            SingleData (blockCap d) (F_sr k (j + 1) s) (F_sr k j s) (F_sr k j (s + 1))) ∧
          (∀ k ≤ h, ∀ s ≤ min k w, StrictRegionalHistory (L * L) N w s L_param (F_sr k 0 s)) ∧
          (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old *
            (∫ U, deltaSite (circuitBorn L d U) (univ \ (S_rest ∪ S_old)) w i₀
              ∂circuitHaar (Fin (circuitEdges L d).length))) ≤
            trials (1 - (1 - γ) ^ N) h (fun k => F_sr k (min k w) 0) := by
      intro S_rest hSr
      by_cases hiSr : i₀ ∈ S_rest
      · refine ⟨fun _ _ _ => 0, fun _ _ _ _ _ => ?_, fun _ _ _ _ => strictRegionalHistory_zero _ _ _ _ _, ?_⟩
        · have h0 := SingleData.mix (M := blockCap d) (K := Empty) (fun e => Empty.elim e)
            (fun e => Empty.elim e) (fun e => Empty.elim e) (fun e => Empty.elim e)
            (fun e => Empty.elim e) (fun e => Empty.elim e)
          simpa using h0
        · have hlhs0 : (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old *
              (∫ U, deltaSite (circuitBorn L d U) (univ \ (S_rest ∪ S_old)) w i₀
                ∂circuitHaar (Fin (circuitEdges L d).length))) = 0 :=
            sum_eq_zero fun S_old _ => by
              have hni : i₀ ∉ univ \ (S_rest ∪ S_old) := by simp [hiSr]
              have hz : (fun U => deltaSite (circuitBorn L d U) (univ \ (S_rest ∪ S_old)) w i₀) = fun _ => 0 := by
                funext U; unfold deltaSite; rw [if_neg hni]
              rw [hz]; simp
          have hrhs0 : trials (1 - (1 - γ) ^ N) h (fun _ => 0) = 0 := by
            have := trials_weighted_sum (∅ : Finset Unit) (fun _ => 0) (1 - (1 - γ) ^ N) h (fun _ _ => 0)
            simpa using this
          rw [hlhs0, hrhs0]
      · let B : Finset (Site L) := windowOf w i₀ \ S_rest
        have hY_disj : Disjoint Y B := by
          rw [Finset.disjoint_left]; intro v hvY hvB
          exact (mem_sdiff.mp hvY).2 (mem_sdiff.mp hvB).1
        have hiB : i₀ ∉ B := fun h => not_mem_pastOf i₀ (windowOf_subset_pastOf w i₀ (mem_sdiff.mp h).1)
        obtain ⟨F_sr, hsd, hconv, htr⟩ := lower_half_mask_coupling (d := d) (w := w) hL2 (by omega) hγ0 hγ1 B Y
          hY_disj hi_notY blk hblk_sub hblk_pw hblk_pos hblk_cap
        refine ⟨F_sr, hsd, fun k hk s hsk => ?_, ?_⟩
        · obtain ⟨K_set, wt, hwt_nn, hwt_sum, hC_spec, hF_eq⟩ := hconv k hk s hsk
          rw [hF_eq]
          have hcoe : (∑ C ∈ K_set, wt C * meanResidual L d B (Y \ C.biUnion fun rc => blk rc.1 rc.2) i₀) =
              ∑ C : ↥K_set, wt C.1 * meanResidual L d B (Y \ C.1.biUnion fun rc => blk rc.1 rc.2) i₀ :=
            (Finset.sum_coe_sort K_set (fun C => wt C * meanResidual L d B (Y \ C.biUnion fun rc => blk rc.1 rc.2) i₀)).symm
          rw [hcoe]
          refine StrictRegionalHistory.mix (K := ↥K_set) (fun C => wt C.1)
            (fun C => meanResidual L d B (Y \ C.1.biUnion fun rc => blk rc.1 rc.2) i₀)
            (fun C => hwt_nn C.1 C.2)
            (by rw [Finset.sum_coe_sort]; exact hwt_sum) (fun C => ?_) le_rfl
          have ⟨hC_card, hC_rows⟩ := hC_spec C.1 C.2
          let P_C : Labels := C.1.image fun rc => (rc.1.1, rc.2.1)
          have hP_card : P_C.card = s := by
            rw [card_image_of_injective _ (fun a b hab => Prod.ext (Fin.ext (congrArg Prod.fst hab))
              (Fin.ext (congrArg Prod.snd hab))), hC_card]
          have hP_grid : P_C ⊆ grid N := fun p hp => by
            rcases mem_image.mp hp with ⟨rc, _, rfl⟩
            exact grid_mem.mpr ⟨by omega, rc.2.2⟩
          have hP_row : ∀ a ∈ P_C, ∀ b ∈ P_C, a ≠ b → a.1 ≠ b.1 := by
            intro a ha b hb hne hfst
            rcases mem_image.mp ha with ⟨ra, hra, rfl⟩
            rcases mem_image.mp hb with ⟨rb, hrb, rfl⟩
            have hne_r : ra ≠ rb := fun h => hne (by rw [h])
            exact hC_rows ra hra rb hrb hne_r (Fin.ext hfst)
          rw [← hP_card]
          refine meanResidual_strictRegionalHistory (by omega) hN hprop1
            (hY_disj.symm.mono_right sdiff_subset) hiB (fun h => hi_notY (sdiff_subset h))
            sdiff_subset hP_grid ?_ hP_row
          intro x hx hxp
          rcases mem_image.mp hxp with ⟨rc, hrc, hrc_eq⟩
          have hx_blk : x ∈ blk rc.1 rc.2 := mem_filter.mpr ⟨mem_univ x, hrc_eq.symm⟩
          have hx_Y : x ∈ Y := hblk_sub rc.1 rc.2 hx_blk
          rcases mem_insert.mp hx with rfl | hx_u
          · exact hi_notY hx_Y
          · rcases mem_union.mp hx_u with hxB | hxC
            · exact Finset.disjoint_left.mp hY_disj hx_Y hxB
            · exact (mem_sdiff.mp hxC).2 (mem_biUnion.mpr ⟨rc, hrc, hx_blk⟩)
        · -- Match `∫ U, deltaSite ... (univ \ (S_rest ∪ S_old))` with `meanResidual L d B (Y \ S_old) i₀`!
          have heq_sum :
              (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old *
                (∫ U, deltaSite (circuitBorn L d U) (univ \ (S_rest ∪ S_old)) w i₀
                  ∂circuitHaar (Fin (circuitEdges L d).length))) =
              ∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * meanResidual L d B (Y \ S_old) i₀ := by
            apply sum_congr rfl; intro S_old hSo
            have hSo_sub : S_old ⊆ Y := mem_powerset.mp hSo
            have hi_in : i₀ ∈ univ \ (S_rest ∪ S_old) :=
              mem_sdiff.mpr ⟨mem_univ _, fun h => by
                rcases mem_union.mp h with h1 | h2
                · exact hiSr h1
                · exact hi_notY (hSo_sub h2)⟩
            have hB_eq : retainedWindow (univ \ (S_rest ∪ S_old)) w i₀ = B := by
              ext v; simp only [retainedWindow, B, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]
              constructor
              · rintro ⟨hnot, hwin⟩; exact ⟨hwin, fun h => hnot (Or.inl h)⟩
              · rintro ⟨hwin, hnot⟩
                refine ⟨fun h => ?_, hwin⟩
                rcases h with h1 | h2
                · exact hnot h1
                · exact (mem_sdiff.mp (hSo_sub h2)).2 hwin
            have hC_eq : retainedOld (univ \ (S_rest ∪ S_old)) w i₀ = Y \ S_old := by
              have hSr_sub : S_rest ⊆ Rest := mem_powerset.mp hSr
              ext v; simp only [retainedOld, Y, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]
              constructor
              · rintro ⟨hnot, hY⟩; exact ⟨hY, fun h => hnot (Or.inr h)⟩
              · rintro ⟨hY, hnot⟩
                refine ⟨fun h => ?_, hY⟩
                rcases h with h1 | h2
                · exact (mem_sdiff.mp (hSr_sub h1)).2 hY
                · exact hnot h2
            have hun : B ∪ (Y \ S_old) = (univ \ (S_rest ∪ S_old)) ∩ pastOf i₀ := by
              rw [← hB_eq, ← hC_eq]
              ext v; simp only [retainedWindow, retainedOld, oldOf, mem_union, mem_inter, mem_sdiff]
              have hsub := windowOf_subset_pastOf w i₀
              constructor
              · rintro (⟨hT, hw'⟩ | ⟨hT, hp, _⟩)
                · exact ⟨hT, hsub hw'⟩
                · exact ⟨hT, hp⟩
              · rintro ⟨hT, hp⟩; by_cases hw' : v ∈ windowOf w i₀ <;> [exact Or.inl ⟨hT, hw'⟩; exact Or.inr ⟨hT, hp, hw'⟩]
            congr 1
            unfold meanResidual
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            dsimp only
            rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) (hY_disj.symm.mono_right sdiff_subset) i₀, hun]
            unfold deltaSite; rw [if_pos hi_in, hB_eq]
          rw [heq_sum]; exact htr
    -- Choose `F_sr` for each `S_rest ∈ Rest.powerset` and average over `Rest.powerset`!
    let F_of (S_rest : Finset (Site L)) : ℕ → ℕ → ℕ → ℝ :=
      if hS : S_rest ∈ Rest.powerset then (hcouple S_rest hS).choose else fun _ _ _ => 0
    let F_avg (k j s : ℕ) : ℝ :=
      ∑ S_rest ∈ Rest.powerset, maskWeightOn Rest γ S_rest * F_of S_rest k j s
    refine ⟨F_avg, ?_, ?_, ?_⟩
    · intro k hk s hsk
      dsimp only [F_avg]
      rw [← Finset.sum_coe_sort Rest.powerset (fun S_rest => maskWeightOn Rest γ S_rest * F_of S_rest k 0 s)]
      refine StrictRegionalHistory.mix (K := ↥Rest.powerset)
        (fun S_rest => maskWeightOn Rest γ S_rest.1)
        (fun S_rest => F_of S_rest.1 k 0 s)
        (fun S_rest => maskWeightOn_nonneg hγ0 hγ1)
        (by rw [Finset.sum_coe_sort]; exact (maskWeightOn_sum_one Rest γ).le)
        (fun S_rest => by
          dsimp only [F_of]; rw [dif_pos S_rest.2]
          exact (hcouple S_rest.1 S_rest.2).choose_spec.2.1 k hk s hsk)
        le_rfl
    · intro k hk j s hjs
      dsimp only [F_avg]
      have hrew : ∀ j' s',
          (∑ S_rest ∈ Rest.powerset, maskWeightOn Rest γ S_rest * F_of S_rest k j' s') =
          ∑ S_rest : ↥Rest.powerset, maskWeightOn Rest γ S_rest.1 * F_of S_rest.1 k j' s' := fun j' s' =>
        (Finset.sum_coe_sort Rest.powerset (fun S_rest => maskWeightOn Rest γ S_rest * F_of S_rest k j' s')).symm
      rw [hrew (j + 1) s, hrew j s, hrew j (s + 1)]
      exact SingleData.mix (M := blockCap d) (K := ↥Rest.powerset)
        (fun S_rest => maskWeightOn Rest γ S_rest.1)
        (fun S_rest => F_of S_rest.1 k (j + 1) s)
        (fun S_rest => F_of S_rest.1 k j s)
        (fun S_rest => F_of S_rest.1 k j (s + 1))
        (fun S_rest => maskWeightOn_nonneg hγ0 hγ1)
        (fun S_rest => by
          dsimp only [F_of]; rw [dif_pos S_rest.2]
          exact (hcouple S_rest.1 S_rest.2).choose_spec.1 k hk j s hjs)
    · rw [maskWeight_split Y γ]
      dsimp only [F_avg]
      rw [trials_weighted_sum Rest.powerset (fun S_rest => maskWeightOn Rest γ S_rest)
        (1 - (1 - γ) ^ N) h (fun S_rest k => F_of S_rest k (min k w) 0)]
      refine sum_le_sum fun S_rest hSr => mul_le_mul_of_nonneg_left ?_ (maskWeightOn_nonneg hγ0 hγ1)
      dsimp only [F_of]; rw [dif_pos hSr]
      exact (hcouple S_rest hSr).choose_spec.2.2

/-! ## 3. Concrete Theorem 1 (`concrete_theorem1_retained`) -/

/-- Pointwise depolarizing output TV contraction: pushing a mixture of distributions through
stochastic fill kernels contracts TV distance. -/
theorem depol_tv_le_retained {L d : ℕ} (w : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    tv
      (push (fun S : Finset (Site L) => maskWeight γ S)
        (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
      (push (fun S : Finset (Site L) => maskWeight γ S)
        (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S))) ≤
    ∑ S : Finset (Site L), maskWeight γ S *
      tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
         (rowSampler (circuitBorn L d U) (univ \ S) w) := by
  have h1 := tv_mix (p := fun S : Finset (Site L) => maskWeight γ S)
    (fun S => mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _))
    (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S))
    (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S))
  refine h1.trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)))
  exact tv_push _ _ (fillKernel_stochastic (by norm_num) (by norm_num) S)

/-- Integrability of the depolarizing output TV under `circuitHaar`. -/
theorem integrable_tv_depol_out {L d : ℕ} (w : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Integrable (fun U =>
      tv
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S))))
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  have hmeas : Measurable (fun U =>
      tv
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))) := by
    unfold tv push
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    have h1 : Measurable fun U => ∑ S : Finset (Site L), maskWeight γ S *
        ∑ z : ↥(univ \ S) → Bool, Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S) z * fillKernel (1 / 2) S z x :=
      Finset.measurable_sum _ fun S _ => measurable_const.mul (Finset.measurable_sum _ fun z _ =>
        (Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable).mul measurable_const)
    have h2 : Measurable fun U => ∑ S : Finset (Site L), maskWeight γ S *
        ∑ z : ↥(univ \ S) → Bool, rowSampler (circuitBorn L d U) (univ \ S) w z * fillKernel (1 / 2) S z x :=
      Finset.measurable_sum _ fun S _ => measurable_const.mul (Finset.measurable_sum _ fun z _ =>
        (measurable_rowSampler (univ \ S) w z).mul measurable_const)
    exact continuous_abs.measurable.comp (h1.sub h2)
  have hret_int : Integrable (fun U => ∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
      (circuitHaar (Fin (circuitEdges L d).length)) :=
    integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _
  refine Integrable.mono' hret_int hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ tv
      (push (fun S : Finset (Site L) => maskWeight γ S)
        (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
      (push (fun S : Finset (Site L) => maskWeight γ S)
        (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S))) := by
    unfold tv; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact depol_tv_le_retained w hγ0 hγ1 U

/-- Helper: asymptotic regime (`N_of_Ld L d ≥ 8`) of concrete Theorem 1. -/
private theorem concrete_theorem1_asymptotic {L d w : ℕ} {γ c K_sr : ℝ}
    (hd16 : 16 ≤ d) (hL1 : 1 ≤ L) (hN8 : 8 ≤ N_of_Ld L d) (hw : w ≤ L / 4)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hprop1 : ∀ (R : ℕ) (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) (P : Labels),
      P ⊆ grid (N_of_Ld L d) →
      (∀ x : {x : Site L // x ∈ M_sites}, blockOf L d x.1 ∉ P) →
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) →
      spanAtLeast (blockOf L d i₀.1) (blockOf L d j₀.1) R →
      StrictPairRecords (N_of_Ld L d) R P.card
        (pairMean (circuitFlipMeasure L d M_sites)
          (fun u => Paper.CircuitDisintegration.marginalDist L d M_sites u.1) Prod.snd i₀ j₀))
    (hsr : ∀ (n N w h : ℕ) (γ : ℝ)
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (S Y : Type) [Fintype S] [Fintype Y]
      (X : S → Type) [∀ s, Fintype (X s)]
      (w_mask : S → ℝ) (P : Ω → ∀ s, ℕ → X s → ℝ)
      (e : ℕ → Ω → S → ℝ) (K_fill : ∀ s, X s → Y → ℝ),
      1 ≤ (n : ℝ) → (N : ℝ) ^ 2 ≤ (n : ℝ) →
      0 ≤ γ → γ ≤ 1 → (w : ℝ) ≤ (40 * (d : ℝ) * (K_of_d d : ℝ)) ^ 2 * (N : ℝ) →
      (n : ℝ) ≤ (40 * (d : ℝ) * (K_of_d d : ℝ)) ^ 2 * (N : ℝ) ^ 2 →
      (1 / 16 : ℝ) * (N : ℝ) ≤ (h : ℝ) →
      (∀ s, 0 ≤ w_mask s) → (∀ s, Stochastic (K_fill s)) →
      (∀ ω s, ∀ i < n, PrefixChange (P ω s i) (P ω s (i + 1)) (e i ω s)) →
      Integrable (fun ω => ∑ s, w_mask s * tv (P ω s 0) (P ω s n)) μ →
      Integrable (fun ω => tv (push w_mask fun s => push (P ω s 0) (K_fill s))
        (push w_mask fun s => push (P ω s n) (K_fill s))) μ →
      (∀ i < n, Integrable (fun ω => ∑ s, w_mask s * e i ω s) μ) →
      (∀ i < n, StrictRegionalSite (40 * (d : ℝ) * (K_of_d d : ℝ)) γ (blockCap d) n N w h
        (∫ ω, (∑ s, w_mask s * e i ω s) ∂μ)) →
      (∫ ω, tv (push w_mask fun s => push (P ω s 0) (K_fill s))
        (push w_mask fun s => push (P ω s n) (K_fill s)) ∂μ) ≤
        (∫ ω, (∑ s, w_mask s * tv (P ω s 0) (P ω s n)) ∂μ) ∧
      (∫ ω, (∑ s, w_mask s * tv (P ω s 0) (P ω s n)) ∂μ) ≤
        (3 * (16 * exp 1 * exp 1) / 2) * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) ∧
      (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
        K_sr * log ((n : ℝ) / ε) ≤ (w : ℝ) → K_sr * log ((n : ℝ) / ε) ≤ (n : ℝ) * γ →
        (∫ ω, (∑ s, w_mask s * tv (P ω s 0) (P ω s n)) ∂μ) ≤ ε / 2)) :
    let n := L * L
    let retainedErr :=
      ∫ U, (∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
      ∂circuitHaar (Fin (circuitEdges L d).length)
    retainedErr ≤ (3 * (16 * exp 1 * exp 1) / 2) * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) ∧
    (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
      K_sr * log ((n : ℝ) / ε) ≤ (w : ℝ) → K_sr * log ((n : ℝ) / ε) ≤ (n : ℝ) * γ →
      retainedErr ≤ ε / 2) := by
  intro n retainedErr
  set N := N_of_Ld L d
  set h := N / 8
  set L_param : ℝ := 40 * (d : ℝ) * (K_of_d d : ℝ)
  set D_param : ℝ := L_param ^ 2
  set Ω := Fin (circuitEdges L d).length → Gate EdgeSpace
  set μ : Measure Ω := circuitHaar (Fin (circuitEdges L d).length)
  have hKpos : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.mul_pos hL1 hL1
  have hN2_le_n : (N : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hNL : N ≤ L := Nat.div_le_self L _
    have : ((N * N : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hNL hNL
    simpa [sq, n] using this
  have hL_le : (L : ℝ) ≤ L_param * (N : ℝ) := by
    have hdiv_lt : L < (N + 1) * (20 * d * K_of_d d) :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have hmul : L ≤ 2 * N * (20 * d * K_of_d d) :=
      le_trans (le_of_lt hdiv_lt) (Nat.mul_le_mul_right _ (by omega))
    have hcast : (L : ℝ) ≤ ((2 * N * (20 * d * K_of_d d) : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hcast; dsimp only [L_param]; linarith
  have hw_le_DN : (w : ℝ) ≤ D_param * (N : ℝ) := by
    have hwL : (w : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans hw (Nat.div_le_self L 4))
    have hL1' : (1 : ℝ) ≤ L_param := by
      dsimp only [L_param]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have : (1 : ℝ) ≤ (K_of_d d : ℝ) := by exact_mod_cast hKpos
      nlinarith
    dsimp only [D_param]; nlinarith
  have hn_le_DN2 : (n : ℝ) ≤ D_param * (N : ℝ) ^ 2 := by
    dsimp only [n, D_param]; push_cast; nlinarith [hL_le]
  have hρ_le_h : (1 / 16 : ℝ) * (N : ℝ) ≤ (h : ℝ) := by
    have hcast : (N : ℝ) ≤ 16 * (h : ℝ) := by exact_mod_cast (show N ≤ 16 * h by dsimp only [h]; omega)
    linarith
  let P_hyb : Ω → ∀ S : Finset (Site L), ℕ → (↥(univ \ S) → Bool) → ℝ :=
    fun U S j => hybridDist (circuitBorn L d U) (univ \ S) w j
  let e_hyb : ℕ → Ω → Finset (Site L) → ℝ :=
    fun i U S => if hi : i < n then deltaSite (circuitBorn L d U) (univ \ S) w (rowMajor L ⟨i, hi⟩) else 0
  have hret_int : Integrable (fun U => ∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w)) μ :=
    integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _
  have hdep_int : Integrable (fun U => tv
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))) μ :=
    integrable_tv_depol_out w hγ0 hγ1
  have hkept_eq : (fun U => ∑ S : Finset (Site L), maskWeight γ S * tv (P_hyb U S 0) (P_hyb U S n)) =
      fun U => ∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w) := by
    funext U; apply sum_congr rfl; intro S _
    dsimp only [P_hyb]
    rw [hybridDist_zero, hybridDist_full (circuitBorn_nonneg L d U) (circuitBorn_sum L d U)]
    congr 1; exact tv_comm _ _
  have hnoisy_eq : (fun U => tv
        (push (fun S : Finset (Site L) => maskWeight γ S) (fun S => push (P_hyb U S 0) (fillKernel (1 / 2) S)))
        (push (fun S : Finset (Site L) => maskWeight γ S) (fun S => push (P_hyb U S n) (fillKernel (1 / 2) S)))) =
      fun U => tv
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S))) := by
    funext U
    dsimp only [P_hyb]
    have h0 : (fun S : Finset (Site L) => push (hybridDist (circuitBorn L d U) (univ \ S) w 0) (fillKernel (1 / 2) S)) =
        fun S : Finset (Site L) => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S) := by
      funext S; rw [hybridDist_zero]
    have hn' : (fun S : Finset (Site L) => push (hybridDist (circuitBorn L d U) (univ \ S) w n) (fillKernel (1 / 2) S)) =
        fun S : Finset (Site L) => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S) := by
      funext S; rw [hybridDist_full (circuitBorn_nonneg L d U) (circuitBorn_sum L d U)]
    rw [h0, hn']
    exact tv_comm _ _
  have hstep_int : ∀ i < n, Integrable (fun U => ∑ S : Finset (Site L), maskWeight γ S * e_hyb i U S) μ := fun i hi => by
    have heq : (fun U => ∑ S : Finset (Site L), maskWeight γ S * e_hyb i U S) =
        fun U => ∑ S : Finset (Site L), maskWeight γ S *
          deltaSite (circuitBorn L d U) (univ \ S) w (rowMajor L ⟨i, hi⟩) := by
      funext U; apply sum_congr rfl; intro S _; simp only [e_hyb, dif_pos hi]
    rw [heq]
    exact integrable_finset_sum _ fun S _ => (integrable_deltaSite (univ \ S) w _).const_mul _
  have hstep_reg : ∀ i < n, StrictRegionalSite L_param γ (blockCap d) n N w h
      (∫ U, (∑ S : Finset (Site L), maskWeight γ S * e_hyb i U S) ∂μ) := fun i hi => by
    have heq : (fun U => ∑ S : Finset (Site L), maskWeight γ S * e_hyb i U S) =
        fun U => ∑ S : Finset (Site L), maskWeight γ S *
          deltaSite (circuitBorn L d U) (univ \ S) w (rowMajor L ⟨i, hi⟩) := by
      funext U; apply sum_congr rfl; intro S _; simp only [e_hyb, dif_pos hi]
    rw [heq]
    exact step_error_strictRegionalSite hd16 hN8 hw hγ0 hγ1 hprop1 (rowMajor L ⟨i, hi⟩)
  obtain ⟨_, herr_bd, herr_eps⟩ := hsr n N w h γ Ω μ
    (Finset (Site L)) (Site L → Bool) (fun S => ↥(univ \ S) → Bool)
    (fun S => maskWeight γ S) P_hyb e_hyb (fun S => fillKernel (1 / 2) S)
    hn1 hN2_le_n hγ0 hγ1 hw_le_DN hn_le_DN2 hρ_le_h
    (fun S => mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _))
    (fun S => fillKernel_stochastic (by norm_num) (by norm_num) S)
    (fun U S i hi => by
      dsimp only [P_hyb, e_hyb]; rw [dif_pos hi]
      exact hybridDist_prefixChange (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) (univ \ S) w i hi)
    (by rw [hkept_eq]; exact hret_int)
    (by rw [hnoisy_eq]; exact hdep_int)
    hstep_int hstep_reg
  rw [hkept_eq] at herr_bd herr_eps
  exact ⟨herr_bd, herr_eps⟩

/-- **Concrete Theorem 1 (`thm:retained`, Main Text Theorem 1 & SM Section VI.A):**
There exists an explicit constant depth threshold `d₀ ≥ 16` such that for EVERY depth `d ≥ d₀`,
there exist constants `C, c, K > 0` depending only on `d` such that for ALL lattice sizes `L ≥ 1`,
ALL window widths `w ≤ L / 4`, and ALL noise rates `γ ∈ [0, 1]`, the actual sequential row
sampler `Paper.Sampler.rowSampler` on the actual depth-`d` 2D Haar-random quantum circuit
`Paper.Circuit.circuitBorn L d U` satisfies:
1. Depolarizing noisy-output TV `≤` retained-site TV;
2. `E_{U, S} TV(p_{U, Sᶜ}, q_{U, Sᶜ, w}) ≤ C n^3 (exp(-c w) + exp(-c n γ))` (`n = L^2`);
3. For `n ≥ 2` and `ε ∈ (0, 1]`, if `w ≥ K log(n / ε)` and `n γ ≥ K log(n / ε)`, then
   `E_{U, S} TV(p_{U, Sᶜ}, q_{U, Sᶜ, w}) ≤ ε / 2`. -/
theorem concrete_theorem1_retained :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
        let n := L * L
        let retainedErr :=
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S *
            tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
               (rowSampler (circuitBorn L d U) (univ \ S) w))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        let depolOutErr :=
          ∫ U, tv
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        depolOutErr ≤ retainedErr ∧
        retainedErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * γ →
          retainedErr ≤ ε / 2) := by
  obtain ⟨d₀, hd₀16, hprop1_all⟩ := concrete_two_point_estimate
  refine ⟨d₀, hd₀16, fun d hd => ?_⟩
  have hd16 : 16 ≤ d := le_trans hd₀16 hd
  have hKpos : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  let L_param : ℝ := 40 * (d : ℝ) * (K_of_d d : ℝ)
  let D_param : ℝ := L_param ^ 2
  have hM_pos : 0 < blockCap d := by unfold blockCap; positivity
  have hL_pos : 0 < L_param := by dsimp only [L_param]; positivity
  have hρ_pos : (0 : ℝ) < 1 / 16 := by norm_num
  have hD_pos : 0 < D_param := by dsimp only [D_param]; positivity
  obtain ⟨c, K_sr, hc, hK_sr, hsr⟩ := strict_sampling_of_regions hM_pos hL_pos hρ_pos hD_pos
  let C_base : ℝ := 3 * (16 * exp 1 * exp 1) / 2
  let C : ℝ := max C_base (exp (c * L_param))
  let K : ℝ := max K_sr (L_param / log 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_base]; positivity) (le_max_left _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le hK_sr (le_max_left _ _)
  refine ⟨C, c, K, hC_pos, hc, hK_pos, fun L w γ hL1 hw hγ0 hγ1 => ?_⟩
  intro n retainedErr depolOutErr
  have hret_int : Integrable (fun U => ∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
      (circuitHaar (Fin (circuitEdges L d).length)) :=
    integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _
  have hdep_int : Integrable (fun U => tv
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
        (push (fun S : Finset (Site L) => maskWeight γ S)
          (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S))))
      (circuitHaar (Fin (circuitEdges L d).length)) :=
    integrable_tv_depol_out w hγ0 hγ1
  have hdep_le : depolOutErr ≤ retainedErr :=
    integral_mono hdep_int hret_int (fun U => depol_tv_le_retained w hγ0 hγ1 U)
  by_cases hN8 : 8 ≤ N_of_Ld L d
  · have hN1 : 1 ≤ N_of_Ld L d := by omega
    obtain ⟨herr_bd, herr_eps⟩ := concrete_theorem1_asymptotic hd16 hL1 hN8 hw hγ0 hγ1
      (fun R M_sites i0 j0 P hP hPun hProw hspan =>
        (hprop1_all d hd L R hN1 M_sites i0 j0 P hP hPun hProw hspan).1) hsr
    refine ⟨hdep_le, ?_, fun ε hn2 hε0 hε1 hwK hγK =>
      herr_eps ε hn2 hε0 hε1
        (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (log_nonneg (by rw [one_le_div hε0]; linarith))) hwK)
        (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (log_nonneg (by rw [one_le_div hε0]; linarith))) hγK)⟩
    refine herr_bd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_base _) (by positivity)) (by positivity))
  · have hL_lt : L < 160 * d * K_of_d d := lt_of_not_ge fun hge => by
      have hN_ge : 8 ≤ N_of_Ld L d := by
        unfold N_of_Ld
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
      exact hN8 hN_ge
    have hw_lt : (w : ℝ) ≤ L_param := by
      have hmul4 : 4 * (40 * d * K_of_d d) = 160 * d * K_of_d d := by ring
      have hw_nat : w ≤ 40 * d * K_of_d d := by omega
      have hcast : (w : ℝ) ≤ ((40 * d * K_of_d d : ℕ) : ℝ) := by exact_mod_cast hw_nat
      simpa [L_param] using hcast
    have hret_le1 : retainedErr ≤ 1 := by
      have hpt : ∀ U, (∑ S : Finset (Site L), maskWeight γ S *
          tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
             (rowSampler (circuitBorn L d U) (univ \ S) w)) ≤ 1 := fun U => by
        calc ∑ S : Finset (Site L), maskWeight γ S *
              tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
                 (rowSampler (circuitBorn L d U) (univ \ S) w)
            ≤ ∑ S : Finset (Site L), maskWeight γ S * 1 := sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_left
                (tv_le_one_of_prob
                  (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U) (univ \ S))
                  (sampler_marginalDist_sum_one (circuitBorn_sum L d U) (univ \ S))
                  (rowSampler_nonneg (circuitBorn_nonneg L d U) (univ \ S) w)
                  (rowSampler_sum_one (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) (univ \ S) w))
                (mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _))
          _ = 1 := by
              simp_rw [mul_one]
              rw [← Finset.powerset_univ]; exact mask_normalized γ
      calc retainedErr ≤ ∫ _U, (1 : ℝ) ∂circuitHaar (Fin (circuitEdges L d).length) :=
            integral_mono hret_int (integrable_const 1) hpt
        _ = 1 := by simp
    refine ⟨hdep_le, ?_, ?_⟩
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_pos hL1 hL1
        exact one_le_pow₀ this
      have hexp_ge : 1 ≤ exp (c * L_param) * exp (-c * (w : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hdiff : 0 ≤ c * (L_param - (w : ℝ)) := mul_nonneg hc.le (sub_nonneg.mpr hw_lt)
        linarith
      have hC_ge : exp (c * L_param) ≤ C := le_max_right _ _
      have hCn3_nn : 0 ≤ C * (n : ℝ) ^ 3 := mul_nonneg hC_pos.le (by positivity)
      calc retainedErr ≤ 1 := hret_le1
        _ ≤ exp (c * L_param) * exp (-c * (w : ℝ)) := hexp_ge
        _ ≤ C * exp (-c * (w : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (exp_pos _).le
        _ ≤ C * (n : ℝ) ^ 3 * exp (-c * (w : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_pos.le hn1) (exp_pos _).le
        _ ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) hCn3_nn
    · intro ε hn2 hε0 hε1 hwK _
      exfalso
      have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
      have hlog_ge : log 2 ≤ log ((n : ℝ) / ε) :=
        log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
      have hKL : L_param / log 2 ≤ K := le_max_right _ _
      have hw_ge : L_param ≤ (w : ℝ) := by
        calc L_param = (L_param / log 2) * log 2 := by field_simp [hlog2_pos.ne']
          _ ≤ K * log ((n : ℝ) / ε) := mul_le_mul hKL hlog_ge hlog2_pos.le hK_pos.le
          _ ≤ (w : ℝ) := hwK
      have h4w : 4 * (w : ℝ) ≤ (L : ℝ) := by
        have hnat : w * 4 ≤ L := Nat.mul_le_of_le_div 4 _ _ hw
        have hcast : (w : ℝ) * 4 ≤ (L : ℝ) := by exact_mod_cast hnat
        linarith
      have hL_cast : (L : ℝ) < 4 * L_param := by
        have hcast : (L : ℝ) < ((160 * d * K_of_d d : ℕ) : ℝ) := by exact_mod_cast hL_lt
        push_cast at hcast; dsimp only [L_param]; linarith
      linarith

/-! ## 4. Concrete Theorem 2 (`concrete_theorem2_channel`) -/

/-- **Concrete Theorem 2 (`thm:channel`, Main Text Theorem 2 & SM Section VII.A):**
There exists an explicit constant depth threshold `d₀ ≥ 16` such that for EVERY depth `d ≥ d₀`,
there exist constants `C, c, K > 0` depending only on `d` such that for ANY concrete single-qubit
CPTP channel `N : QubitChannel`, ALL lattice sizes `L ≥ 2`, and ALL window widths `w ≤ L / 4`:
1. If `N` is non-unital (`applyChannel N 1 ≠ 1`), then `gammaEff N > 0`;
2. `E_U TV(P_{U, N}, Q_{U, N, w}) ≤ C n^3 (exp(-c w) + exp(-c n gammaEff N))` (`n = L^2`);
3. For `n ≥ 2` and `ε ∈ (0, 1]`, if `w ≥ K log(n / ε)` and `n gammaEff N ≥ K log(n / ε)`, then
   `E_U TV(P_{U, N}, Q_{U, N, w}) ≤ ε / 2`. -/
theorem concrete_theorem2_channel :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
        let n := L * L
        let channelErr :=
          ∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
          ∂circuitHaar (Fin (circuitEdges L d).length)
        (applyChannel N 1 ≠ 1 → 0 < gammaEff N) ∧
        channelErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * gammaEff N))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * gammaEff N →
          channelErr ≤ ε / 2) := by
  obtain ⟨d₀, hd₀16, hthm1⟩ := concrete_theorem1_retained
  refine ⟨d₀, hd₀16, fun d hd => ?_⟩
  obtain ⟨C, c, K, hC, hc, hK, hbd⟩ := hthm1 d hd
  refine ⟨C, c, K, hC, hc, hK, fun N L w hL2 hw => ?_⟩
  have ⟨hlo, hle, hhi⟩ := lam_bounds N
  have hrb := rate_bounds hlo hle hhi
  have hred := noisyCircuit_tv_reduction hL2 (by omega : 2 ≤ d) N w
    (integrable_tv_channel N w) (fun S => integrable_tv_retained (univ \ S) w)
  have hret_eq :
      (∑ S : Finset (Site L), maskWeight (gammaEff N) S *
        (∫ U, tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
                 (rowSampler (circuitBorn L d U) (univ \ S) w)
          ∂circuitHaar (Fin (circuitEdges L d).length))) =
      ∫ U, (∑ S : Finset (Site L), maskWeight (gammaEff N) S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
        ∂circuitHaar (Fin (circuitEdges L d).length) := by
    rw [integral_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _]
    exact sum_congr rfl fun S _ => (integral_const_mul _ _).symm
  have ⟨_, hret_bd, hret_eps⟩ := hbd L w (gammaEff N) (by omega) hw hrb.1 hrb.2.1
  rw [hret_eq] at hred
  exact ⟨nonunital_gammaEff_pos N, hred.trans hret_bd,
    fun ε hn2 hε0 hε1 hwK hγK => hred.trans (hret_eps ε hn2 hε0 hε1 hwK hγK)⟩

/-! ## 5. Concrete SM Sections VI.B (Second-Moment Bound) & VI.C (Clipping & Strip Height) -/

/-- **SM Section VI.B Martingale-Increment Second-Moment Bound (SM Eqs. 510–511):**
For ANY finite revelation `History p X F M Y C m`, orthogonality of martingale increments
and `|Y_j| = 1` unconditionally give:
1. `∑ j ∈ range m, ∑ x, p x * (C j x)^2 ≤ ∑ x, p x * (M m x - M 0 x)^2`;
2. If `∀ x, |M m x| ≤ 1 ∧ |M 0 x| ≤ 1`, then
   `∑ x, p x * (M m x - M 0 x)^2 ≤ 2 * ∑ x, p x * |M m x - M 0 x|`. -/
theorem history_second_moment_le {Ω T : Type*} [Fintype Ω]
    {p X : Ω → ℝ} {F : ℕ → Ω → T} {M Y C : ℕ → Ω → ℝ} {m : ℕ}
    (H : History p X F M Y C m) :
    (∑ j ∈ range m, ∑ x, p x * (C j x) ^ 2) ≤ ∑ x, p x * (M m x - M 0 x) ^ 2 := by
  -- Step 1: For every `j < m`, `F j` is coarser than `F (j + 1)`, so `C j` and `M j - M 0` are `F (j + 1)`-measurable.
  have hcoarser : ∀ j < m, ∀ x y, F (j + 1) x = F (j + 1) y → F j x = F j y := fun j hj x y hxy =>
    ((H.reveals j hj).2 x y).mp hxy |>.1
  have hY_meas : ∀ j < m, ∀ x y, F (j + 1) x = F (j + 1) y → Y j x = Y j y := fun j hj x y hxy =>
    ((H.reveals j hj).2 x y).mp hxy |>.2
  -- Step 2: Tower property: for any `F j`-measurable `g`, `∑ x, p x * (M (j+1) x - M j x) * g x = 0`!
  have horth : ∀ j < m, ∀ g : Ω → ℝ, (∀ x y, F j x = F j y → g x = g y) →
      ∑ x, p x * ((M (j + 1) x - M j x) * g x) = 0 := by
    intro j hj g hg
    have h1 := (H.means j (Nat.le_of_lt hj)).2 g hg
    have h2 := (H.means (j + 1) (Nat.succ_le_of_lt hj)).2 g (fun x y hxy => hg x y (hcoarser j hj x y hxy))
    have hdiff : ∑ x, p x * ((M (j + 1) x - M j x) * g x) =
        (∑ x, p x * ((X x - M j x) * g x)) - (∑ x, p x * ((X x - M (j + 1) x) * g x)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [hdiff, h1, h2, sub_self]
  -- Step 3: Martingale increment variance telescoping: `E[(M k - M 0)^2] = ∑ j < k, E[(M (j+1) - M j)^2]`!
  have htelesc : ∀ k ≤ m,
      (∑ x, p x * (M k x - M 0 x) ^ 2) =
      ∑ j ∈ range k, ∑ x, p x * (M (j + 1) x - M j x) ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      have hFk_le : ∀ x y, F k x = F k y → F 0 x = F 0 y := by
        clear ih
        induction k with
        | zero => intro x y h; exact h
        | succ r ihr => intro x y h; exact ihr (Nat.le_of_succ_le hk) x y (hcoarser r (by omega) x y h)
      have hcross : ∑ x, p x * ((M (k + 1) x - M k x) * (M k x - M 0 x)) = 0 :=
        horth k (Nat.lt_of_succ_le hk) (fun x => M k x - M 0 x) fun x y hxy => by
          dsimp only
          rw [(H.means k (Nat.le_of_succ_le hk)).1 x y hxy, (H.means 0 (Nat.zero_le m)).1 x y (hFk_le x y hxy)]
      have hsplit : ∑ x, p x * (M (k + 1) x - M 0 x) ^ 2 =
          (∑ x, p x * (M k x - M 0 x) ^ 2) + (∑ x, p x * (M (k + 1) x - M k x) ^ 2) +
          2 * (∑ x, p x * ((M (k + 1) x - M k x) * (M k x - M 0 x))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [hsplit, hcross, mul_zero, add_zero]
  rw [htelesc m le_rfl]
  -- Step 4: For each `j < m`, `E[C_j^2] ≤ E[(M_{j+1} - M_j)^2]` (even when `|b| = 1`, no division needed)!
  refine sum_le_sum fun j hj => ?_
  have hj' : j < m := mem_range.mp hj
  have hC_meas := (H.cov j hj').1
  have h1 := (H.cov j hj').2 (C j) hC_meas
  have h2 := (H.means (j + 1) (Nat.succ_le_of_lt hj')).2 (fun x => Y j x * C j x) fun x y hxy => by
    dsimp only
    rw [hY_meas j hj' x y hxy, hC_meas x y (hcoarser j hj' x y hxy)]
  have hEq : (∑ x, p x * (C j x) ^ 2) =
      ∑ x, p x * ((M (j + 1) x - M j x) * (Y j x * C j x)) := by
    have hdiff : (∑ x, p x * (C j x) ^ 2) - (∑ x, p x * ((M (j + 1) x - M j x) * (Y j x * C j x))) =
        (∑ x, p x * ((X x - M (j + 1) x) * (Y j x * C j x))) -
        (∑ x, p x * (((X x - M j x) * Y j x - C j x) * C j x)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h2, h1, sub_self] at hdiff
    linarith
  have hsq_nn : 0 ≤ ∑ x, p x * ((M (j + 1) x - M j x) - Y j x * C j x) ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (H.weights x) (sq_nonneg _)
  have hexpand :
      (∑ x, p x * ((M (j + 1) x - M j x) - Y j x * C j x) ^ 2) =
      (∑ x, p x * (M (j + 1) x - M j x) ^ 2) -
      2 * (∑ x, p x * ((M (j + 1) x - M j x) * (Y j x * C j x))) +
      (∑ x, p x * (C j x) ^ 2) := by
    rw [Finset.mul_sum, ← sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hY2 : (Y j x) ^ 2 = 1 := by
      rcases (H.reveals j hj').1 x with h | h <;> simp [h]
    calc p x * (M (j + 1) x - M j x - Y j x * C j x) ^ 2
        = p x * (M (j + 1) x - M j x) ^ 2 -
          2 * (p x * ((M (j + 1) x - M j x) * (Y j x * C j x))) +
          p x * ((Y j x) ^ 2 * (C j x) ^ 2) := by ring
      _ = p x * (M (j + 1) x - M j x) ^ 2 -
          2 * (p x * ((M (j + 1) x - M j x) * (Y j x * C j x))) +
          p x * (C j x) ^ 2 := by rw [hY2, one_mul]
  linarith

theorem sq_diff_le_two_abs_diff {Ω : Type*} [Fintype Ω]
    {p a b : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1) :
    (∑ x, p x * (a x - b x) ^ 2) ≤ 2 * ∑ x, p x * |a x - b x| := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hab : |a x - b x| ≤ 2 := (abs_sub (a x) (b x)).trans (by linarith [ha x, hb x])
  have hsq : (a x - b x) ^ 2 = |a x - b x| * |a x - b x| := by rw [← sq, sq_abs]
  rw [hsq]
  calc p x * (|a x - b x| * |a x - b x|)
      ≤ p x * (2 * |a x - b x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (abs_nonneg _)) (hp x)
    _ = 2 * (p x * |a x - b x|) := by ring

/-- Helper: sitewise second-moment quantity for SM Sec. VI.B. -/
private def secondMomentSite (L d w : ℕ) (S : Finset (Site L)) (i : Site L)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : ℝ :=
  if i ∈ univ \ S then
    let seq := (retainedOld (univ \ S) w i).toList
    ∑ k ∈ range seq.length,
      if hk : k < seq.length then
        ∑ x : Site L → Bool, circuitBorn L d U x *
          (condCovOn (circuitBorn L d U) (retainedWindow (univ \ S) w i ∪ (seq.take k).toFinset)
            i (seq.get ⟨k, hk⟩) x) ^ 2
      else 0
  else 0

/-- Helper: pointwise bound `secondMomentSite ≤ 2 * deltaSite`. -/
private theorem secondMomentSite_le (L d w : ℕ) (S : Finset (Site L)) (i : Site L)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    secondMomentSite L d w S i U ≤ 2 * deltaSite (circuitBorn L d U) (univ \ S) w i := by
  unfold secondMomentSite
  by_cases hi : i ∈ univ \ S
  · rw [if_pos hi]
    let seq := (retainedOld (univ \ S) w i).toList
    have hH := revelation_history (circuitBorn_nonneg L d U) (retainedWindow (univ \ S) w i) i seq
    have hsm := history_second_moment_le hH
    have hbound : ∀ k (x : Site L → Bool),
        |condSpinOn (circuitBorn L d U) (retainedWindow (univ \ S) w i ∪ (seq.take k).toFinset) i x| ≤ 1 := by
      intro k x
      have ⟨h0, h1⟩ := condFalseOn_bounds (circuitBorn_nonneg L d U)
        (retainedWindow (univ \ S) w i ∪ (seq.take k).toFinset) i x
      unfold condSpinOn; rw [abs_le]; constructor <;> linarith
    have h2 := sq_diff_le_two_abs_diff (circuitBorn_nonneg L d U) (hbound seq.length) (hbound 0)
    have hlhs_eq :
        (∑ k ∈ range seq.length,
          if hk : k < seq.length then
            ∑ x : Site L → Bool, circuitBorn L d U x *
              (condCovOn (circuitBorn L d U) (retainedWindow (univ \ S) w i ∪ (seq.take k).toFinset)
                i (seq.get ⟨k, hk⟩) x) ^ 2
          else 0) =
        ∑ k ∈ range seq.length, ∑ x : Site L → Bool, circuitBorn L d U x *
          (if hk : k < seq.length then
            condCovOn (circuitBorn L d U) (retainedWindow (univ \ S) w i ∪ (seq.take k).toFinset)
              i (seq.get ⟨k, hk⟩) x else 0) ^ 2 :=
      sum_congr rfl fun k hk => by rw [dif_pos (mem_range.mp hk)]; exact sum_congr rfl fun x _ => by rw [dif_pos (mem_range.mp hk)]
    have hF0 : retainedWindow (univ \ S) w i ∪ (seq.take 0).toFinset = retainedWindow (univ \ S) w i := by simp
    have hFm : retainedWindow (univ \ S) w i ∪ (seq.take seq.length).toFinset = (univ \ S) ∩ pastOf i := by
      have htake : (seq.take seq.length).toFinset = retainedOld (univ \ S) w i := by
        rw [List.take_length]; ext v; simp [seq]
      rw [htake]
      ext v; simp only [retainedWindow, retainedOld, oldOf, mem_union, mem_inter, mem_sdiff]
      have hsub := windowOf_subset_pastOf w i
      constructor
      · rintro (⟨hT, hw'⟩ | ⟨hT, hp, _⟩)
        · exact ⟨hT, hsub hw'⟩
        · exact ⟨hT, hp⟩
      · rintro ⟨hT, hp⟩; by_cases hw' : v ∈ windowOf w i <;> [exact Or.inl ⟨hT, hw'⟩; exact Or.inr ⟨hT, hp, hw'⟩]
    rw [hlhs_eq]
    refine (hsm.trans h2).trans (le_of_eq ?_)
    unfold deltaSite; rw [if_pos hi, hFm, hF0]
  · rw [if_neg hi]; unfold deltaSite; rw [if_neg hi, mul_zero]

/-- Helper: integrability of `secondMomentSite` under `circuitHaar`. -/
private theorem integrable_secondMomentSite (L d w : ℕ) (S : Finset (Site L)) (i : Site L) :
    Integrable (fun U => secondMomentSite L d w S i U)
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  have hmeas : Measurable (fun U => secondMomentSite L d w S i U) := by
    unfold secondMomentSite
    by_cases hi : i ∈ univ \ S
    · simp only [hi, ↓reduceIte]
      refine Finset.measurable_sum _ fun k _ => ?_
      by_cases hk : k < (retainedOld (univ \ S) w i).toList.length
      · simp only [hk, ↓reduceDIte]
        refine Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable.mul ?_
        let A := retainedWindow (univ \ S) w i ∪ ((retainedOld (univ \ S) w i).toList.take k).toFinset
        let j := (retainedOld (univ \ S) w i).toList.get ⟨k, hk⟩
        have hm_meas : Measurable (fun U => marginalOn (circuitBorn L d U) A x) :=
          Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable
        have hcs_meas : Measurable (fun U => condSpinOn (circuitBorn L d U) A i x) := by
          unfold condSpinOn condFalseOn
          have hnum : Measurable fun U =>
              ∑ y ∈ univ.filter (fun z => agreeOn A x z ∧ z i = false), circuitBorn L d U y :=
            Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable
          exact (measurable_const.mul (Measurable.ite (measurableSet_eq_fun hm_meas measurable_const)
            measurable_const (hnum.div hm_meas))).sub measurable_const
        have hnum_cov : Measurable fun U =>
            ∑ y ∈ univ.filter (agreeOn A x),
              circuitBorn L d U y * ((signBit (y i) - condSpinOn (circuitBorn L d U) A i x) * signBit (y j)) :=
          Finset.measurable_sum _ fun y _ =>
            (continuous_circuitBorn L d y).measurable.mul ((measurable_const.sub hcs_meas).mul measurable_const)
        exact (Measurable.ite (measurableSet_eq_fun hm_meas measurable_const)
          measurable_const (hnum_cov.div hm_meas)).pow_const 2
      · simp only [hk, ↓reduceDIte]; exact measurable_const
    · simp only [hi, ↓reduceIte]; exact measurable_const
  refine Integrable.mono' ((integrable_deltaSite (univ \ S) w i).const_mul 2) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ secondMomentSite L d w S i U := by
    unfold secondMomentSite; split_ifs
    · exact sum_nonneg fun k _ => by
        split_ifs; exact sum_nonneg fun x _ => mul_nonneg (circuitBorn_nonneg L d U x) (sq_nonneg _); exact le_rfl
    · exact le_rfl
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact secondMomentSite_le L d w S i U

/-- Helper: site-averaged `deltaSite` bound `≤ 2` for finite-size regime. -/
private theorem site_delta_le_two {L d w : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : Site L) :
    (∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ 2 := by
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S := fun S =>
    mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
  have hmw_sum : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← Finset.powerset_univ]; exact mask_normalized γ
  have hdelta_le2 : ∀ S U, deltaSite (circuitBorn L d U) (univ \ S) w i ≤ 2 := fun S U => by
    unfold deltaSite
    split_ifs
    · calc ∑ x : Site L → Bool, circuitBorn L d U x *
            |condSpinOn (circuitBorn L d U) ((univ \ S) ∩ pastOf i) i x -
             condSpinOn (circuitBorn L d U) (retainedWindow (univ \ S) w i) i x|
          ≤ ∑ x : Site L → Bool, circuitBorn L d U x * 2 := sum_le_sum fun x _ => by
            refine mul_le_mul_of_nonneg_left ?_ (circuitBorn_nonneg L d U x)
            have ⟨a0, a1⟩ := condFalseOn_bounds (circuitBorn_nonneg L d U) ((univ \ S) ∩ pastOf i) i x
            have ⟨b0, b1⟩ := condFalseOn_bounds (circuitBorn_nonneg L d U) (retainedWindow (univ \ S) w i) i x
            have ha : |condSpinOn (circuitBorn L d U) ((univ \ S) ∩ pastOf i) i x| ≤ 1 := by
              unfold condSpinOn; rw [abs_le]; constructor <;> linarith
            have hb : |condSpinOn (circuitBorn L d U) (retainedWindow (univ \ S) w i) i x| ≤ 1 := by
              unfold condSpinOn; rw [abs_le]; constructor <;> linarith
            exact (abs_sub _ _).trans (by linarith)
        _ = 2 := by rw [← Finset.sum_mul, circuitBorn_sum L d U, one_mul]
    · norm_num
  calc ∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
          ∂circuitHaar (Fin (circuitEdges L d).length)
      ≤ ∫ _U, (2 : ℝ) ∂circuitHaar (Fin (circuitEdges L d).length) := by
        refine integral_mono (integrable_finset_sum _ fun S _ => (integrable_deltaSite (univ \ S) w i).const_mul _)
          (integrable_const 2) fun U => ?_
        calc ∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i
            ≤ ∑ S : Finset (Site L), maskWeight γ S * 2 :=
              sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hdelta_le2 S U) (hmw_nn S)
          _ = 2 := by rw [← Finset.sum_mul, hmw_sum, one_mul]
    _ = 2 := by simp

/-- **Concrete SM Section VI.B Conditional Second-Moment Bound (SM Eqs. 510–515):**
For the actual depth-`d` 2D random circuit (`d ≥ d₀`), the normalized sum of conditional second
moments `S = 9 E_{U, S} ∑_{i ∈ Sᶜ} ∑_{j < |C_i|} E_{p_U} [c_{ij}(F_j)^2]` satisfies
`S ≤ C'_d n^3 (exp(-c_d w) + exp(-c_d n γ))` for all `L ≥ 1`, `w ≤ L / 4`, `γ ∈ [0, 1]`! -/
theorem concrete_second_moment_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C' c : ℝ, 0 < C' ∧ 0 < c ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
        let n := L * L
        let secondMomentSite' (S : Finset (Site L)) (i : Site L)
            (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : ℝ :=
          if i ∈ univ \ S then
            let seq := (retainedOld (univ \ S) w i).toList
            ∑ k ∈ range seq.length,
              if hk : k < seq.length then
                ∑ x : Site L → Bool, circuitBorn L d U x *
                  (condCovOn (circuitBorn L d U) (retainedWindow (univ \ S) w i ∪ (seq.take k).toFinset)
                    i (seq.get ⟨k, hk⟩) x) ^ 2
              else 0
          else 0
        9 * (∑ S : Finset (Site L), maskWeight γ S *
          ∑ i : Site L, ∫ U, secondMomentSite' S i U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
        C' * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) := by
  obtain ⟨d₀, hd₀16, hprop1_all⟩ := concrete_two_point_estimate
  refine ⟨d₀, hd₀16, fun d hd => ?_⟩
  have hd16 : 16 ≤ d := le_trans hd₀16 hd
  have hKpos : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  let L_param : ℝ := 40 * (d : ℝ) * (K_of_d d : ℝ)
  let D_param : ℝ := L_param ^ 2
  have hM_pos : 0 < blockCap d := by unfold blockCap; positivity
  have hL_pos : 0 < L_param := by dsimp only [L_param]; positivity
  have hlow : 0 < (1 + exp (-(1 : ℝ))) / 2 := by positivity
  have hhigh : (1 + exp (-(1 : ℝ))) / 2 < 1 := by
    linarith [exp_lt_one_iff.mpr (show -(1 : ℝ) < 0 by norm_num)]
  obtain ⟨η₀, hη₀, hu⟩ := uniform_loss_rate hM_pos hlow hhigh
  have hD_pos : 0 < D_param := by dsimp only [D_param]; positivity
  obtain ⟨η, c, hη, hη', hc, hpred⟩ := prediction_bound (by norm_num : (0 : ℝ) < 1)
    (div_pos (by norm_num : (0 : ℝ) < 1) hL_pos) hη₀ (by norm_num : (0 : ℝ) < 1 / 16) hD_pos
  let B_const : ℝ := 16 * exp 1 * exp 1
  let C' : ℝ := max (54 * B_const) (36 * exp (c * L_param))
  refine ⟨C', c, lt_of_lt_of_le (by dsimp only [B_const]; positivity) (le_max_left _ _), hc,
    fun L w γ hL1 hw hγ0 hγ1 => ?_⟩
  intro n secondMomentSite'
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S := fun S =>
    mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
  have hmain_le :
      9 * (∑ S : Finset (Site L), maskWeight γ S *
        ∑ i : Site L, ∫ U, secondMomentSite' S i U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      18 * ∑ i : Site L,
        ∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
          ∂circuitHaar (Fin (circuitEdges L d).length) := by
    have hswap :
        (∑ S : Finset (Site L), maskWeight γ S *
          ∑ i : Site L, ∫ U, secondMomentSite L d w S i U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
        2 * ∑ i : Site L,
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
            ∂circuitHaar (Fin (circuitEdges L d).length) := by
      calc ∑ S : Finset (Site L), maskWeight γ S *
            ∑ i : Site L, ∫ U, secondMomentSite L d w S i U ∂circuitHaar (Fin (circuitEdges L d).length)
          ≤ ∑ S : Finset (Site L), maskWeight γ S *
              ∑ i : Site L, ∫ U, 2 * deltaSite (circuitBorn L d U) (univ \ S) w i
                ∂circuitHaar (Fin (circuitEdges L d).length) :=
            sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
              (sum_le_sum fun i _ => integral_mono (integrable_secondMomentSite L d w S i)
                ((integrable_deltaSite (univ \ S) w i).const_mul 2) (secondMomentSite_le L d w S i)) (hmw_nn S)
        _ = 2 * ∑ S : Finset (Site L), ∑ i : Site L,
              maskWeight γ S * ∫ U, deltaSite (circuitBorn L d U) (univ \ S) w i
                ∂circuitHaar (Fin (circuitEdges L d).length) := by
            simp_rw [integral_const_mul]
            rw [Finset.mul_sum]
            apply sum_congr rfl; intro S _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply sum_congr rfl; intro i _; ring
        _ = 2 * ∑ i : Site L,
              ∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
                ∂circuitHaar (Fin (circuitEdges L d).length) := by
            congr 1; rw [Finset.sum_comm]
            apply sum_congr rfl; intro i _
            rw [integral_finset_sum _ fun S _ => (integrable_deltaSite (univ \ S) w i).const_mul _]
            exact sum_congr rfl fun S _ => (integral_const_mul _ _).symm
    change 9 * (∑ S : Finset (Site L), maskWeight γ S *
        ∑ i : Site L, ∫ U, secondMomentSite L d w S i U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ _
    linarith
  refine hmain_le.trans ?_
  by_cases hN8 : 8 ≤ N_of_Ld L d
  · set N := N_of_Ld L d
    set h := N / 8
    have hN1 : 1 ≤ N := by omega
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.mul_pos hL1 hL1
    have hN2_le_n : (N : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hNL : N ≤ L := Nat.div_le_self L _
      have : ((N * N : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hNL hNL
      simpa [sq, n] using this
    have hL_le : (L : ℝ) ≤ L_param * (N : ℝ) := by
      have hdiv_lt : L < (N + 1) * (20 * d * K_of_d d) :=
        Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
      have hmul : L ≤ 2 * N * (20 * d * K_of_d d) :=
        le_trans (le_of_lt hdiv_lt) (Nat.mul_le_mul_right _ (by omega))
      have hcast : (L : ℝ) ≤ ((2 * N * (20 * d * K_of_d d) : ℕ) : ℝ) := by exact_mod_cast hmul
      push_cast at hcast; dsimp only [L_param]; linarith
    have hw_le_DN : (w : ℝ) ≤ D_param * (N : ℝ) := by
      have hwL : (w : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans hw (Nat.div_le_self L 4))
      have hL1' : (1 : ℝ) ≤ L_param := by
        dsimp only [L_param]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have : (1 : ℝ) ≤ (K_of_d d : ℝ) := by exact_mod_cast hKpos
        nlinarith
      dsimp only [D_param]; nlinarith
    have hn_le_DN2 : (n : ℝ) ≤ D_param * (N : ℝ) ^ 2 := by
      dsimp only [n, D_param]; push_cast; nlinarith [hL_le]
    have hρ_le_h : (1 / 16 : ℝ) * (N : ℝ) ≤ (h : ℝ) := by
      have hcast : (N : ℝ) ≤ 16 * (h : ℝ) := by exact_mod_cast (show N ≤ 16 * h by dsimp only [h]; omega)
      linarith
    have hsite : ∀ i : Site L,
        (∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
          ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
        3 * (B_const * (n : ℝ) ^ 2) * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) := fun i => by
      have hreg := step_error_strictRegionalSite hd16 hN8 hw hγ0 hγ1
        (fun R M_sites i0 j0 P hP hPun hProw hspan =>
          (hprop1_all d hd L R hN1 M_sites i0 j0 P hP hPun hProw hspan).1) i
      have hsi := site_of_data (by positivity : (0 : ℝ) ≤ 16 * exp 1) (by norm_num : (0 : ℝ) < 1)
        hL_pos hn1 hN2_le_n hη.le (fun m hm hm' => hη'.trans (hu m hm hm'))
        (strict_regional_site hreg)
      exact hpred (B_const * (n : ℝ) ^ 2) γ _ n N w h (by dsimp only [B_const]; positivity)
        hγ0 hγ1 hw_le_DN hn_le_DN2 hρ_le_h hsi
    have hcard_site : (univ : Finset (Site L)).card = n := by simp [Site, n]
    calc 18 * ∑ i : Site L,
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
            ∂circuitHaar (Fin (circuitEdges L d).length)
        ≤ 18 * ∑ _i : Site L, 3 * (B_const * (n : ℝ) ^ 2) * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsite i) (by norm_num)
      _ = 54 * B_const * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) := by
          rw [Finset.sum_const, hcard_site, nsmul_eq_mul]; ring
      _ ≤ C' * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · have hL_lt : L < 160 * d * K_of_d d := lt_of_not_ge fun hge =>
      hN8 ((Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith))
    have hw_lt : (w : ℝ) ≤ L_param := by
      have hmul4 : 4 * (40 * d * K_of_d d) = 160 * d * K_of_d d := by ring
      have hcast : (w : ℝ) ≤ ((40 * d * K_of_d d : ℕ) : ℝ) := by exact_mod_cast (show w ≤ 40 * d * K_of_d d by omega)
      simpa [L_param] using hcast
    have hcard_site : (univ : Finset (Site L)).card = n := by simp [Site, n]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_pos hL1 hL1
    have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    have hexp_ge : 1 ≤ exp (c * L_param) * exp (-c * (w : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hdiff : 0 ≤ c * (L_param - (w : ℝ)) := mul_nonneg hc.le (sub_nonneg.mpr hw_lt)
      linarith
    have hC'_ge : 36 * exp (c * L_param) ≤ C' := le_max_right _ _
    have hnn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    have hC'_nn : 0 ≤ C' := le_trans (by positivity) hC'_ge
    calc 18 * ∑ i : Site L,
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i)
            ∂circuitHaar (Fin (circuitEdges L d).length)
        ≤ 18 * ∑ _i : Site L, (2 : ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => site_delta_le_two hγ0 hγ1 i) (by norm_num)
      _ = 36 * (n : ℝ) := by rw [Finset.sum_const, hcard_site, nsmul_eq_mul]; ring
      _ ≤ 36 * (n : ℝ) ^ 3 := by linarith
      _ ≤ 36 * (n : ℝ) ^ 3 * (exp (c * L_param) * exp (-c * (w : ℝ))) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) hnn3) hexp_ge
      _ = (36 * exp (c * L_param)) * (n : ℝ) ^ 3 * exp (-c * (w : ℝ)) := by ring
      _ ≤ C' * (n : ℝ) ^ 3 * exp (-c * (w : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'_ge hnn3) (exp_pos _).le
      _ ≤ C' * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (mul_nonneg hC'_nn hnn3)

/-- **SM Section VI.C Finite-Precision Clipping TV Bound (SM Eqs. 526–529):**
Given true binary joint probabilities `p0, p1 ≥ 0` (`pb = p0 + p1`) and finite-precision
approximations `a0, a1` within `ξ ≥ 0`, clipping `v_i = max a_i 0` and normalizing yields
`pb * TV(p(·|b), p̂(·|b)) ≤ |p0 - v0| + |p1 - v1| ≤ 2 ξ`, and summing over at most `2^n` window
records across `n` steps with `ξ = ε / (32 * n * 2^n)` yields total error `≤ ε / 16`! -/
theorem finite_precision_clipping_tv {p0 p1 a0 a1 ξ : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (h0 : |p0 - a0| ≤ ξ) (h1 : |p1 - a1| ≤ ξ) :
    let pb := p0 + p1
    let v0 := max a0 0
    let v1 := max a1 0
    let sv := v0 + v1
    let r0 := if pb = 0 then (1 / 2 : ℝ) else p0 / pb
    let r1 := if pb = 0 then (1 / 2 : ℝ) else p1 / pb
    let q0 := if sv = 0 then (1 / 2 : ℝ) else v0 / sv
    let q1 := if sv = 0 then (1 / 2 : ℝ) else v1 / sv
    pb * ((|r0 - q0| + |r1 - q1|) / 2) ≤ |p0 - v0| + |p1 - v1| ∧
    |p0 - v0| + |p1 - v1| ≤ 2 * ξ := by
  intro pb v0 v1 sv r0 r1 q0 q1
  have hclip : ∀ p a : ℝ, 0 ≤ p → |p - max a 0| ≤ |p - a| := fun p a hp => by
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, sub_zero, abs_of_nonneg hp]
      have : p ≤ p - a := by linarith
      exact this.trans (le_abs_self _)
    · rw [max_eq_left ha]
  have hle2 : |p0 - v0| + |p1 - v1| ≤ 2 * ξ := by
    have c0 := (hclip p0 a0 hp0).trans h0
    have c1 := (hclip p1 a1 hp1).trans h1
    linarith
  refine ⟨?_, hle2⟩
  have hv0 : 0 ≤ v0 := le_max_right a0 0
  have hv1 : 0 ≤ v1 := le_max_right a1 0
  by_cases hpb : pb = 0
  · rw [hpb, zero_mul]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · have hpb_pos : 0 < pb := lt_of_le_of_ne (add_nonneg hp0 hp1) (Ne.symm hpb)
    by_cases hsv : sv = 0
    · have hsv' : v0 + v1 = 0 := hsv
      have hv00 : v0 = 0 := by linarith
      have hv10 : v1 = 0 := by linarith
      have hr0_ge : 0 ≤ r0 := by dsimp only [r0]; rw [if_neg hpb]; exact div_nonneg hp0 hpb_pos.le
      have hr1_ge : 0 ≤ r1 := by dsimp only [r1]; rw [if_neg hpb]; exact div_nonneg hp1 hpb_pos.le
      have hr_sum : r0 + r1 = 1 := by
        dsimp only [r0, r1]; rw [if_neg hpb, if_neg hpb, ← add_div]; exact div_self hpb
      have hq0_eq : q0 = 1 / 2 := by dsimp only [q0]; rw [if_pos hsv]
      have hq1_eq : q1 = 1 / 2 := by dsimp only [q1]; rw [if_pos hsv]
      have htv1 : (|r0 - q0| + |r1 - q1|) / 2 ≤ 1 := by
        rw [hq0_eq, hq1_eq]
        have a0 : |r0 - 1 / 2| ≤ r0 + 1 / 2 := by rw [abs_le]; constructor <;> linarith
        have a1 : |r1 - 1 / 2| ≤ r1 + 1 / 2 := by rw [abs_le]; constructor <;> linarith
        linarith
      rw [hv00, hv10, sub_zero, sub_zero, abs_of_nonneg hp0, abs_of_nonneg hp1]
      change pb * ((|r0 - q0| + |r1 - q1|) / 2) ≤ pb
      nlinarith
    · have hsv_pos : 0 < sv := lt_of_le_of_ne (add_nonneg hv0 hv1) (Ne.symm hsv)
      have h1 : pb * |r0 - q0| = |p0 - (pb / sv) * v0| := by
        dsimp only [r0, q0]; rw [if_neg hpb, if_neg hsv]
        conv_lhs => arg 1; rw [← abs_of_pos hpb_pos]
        rw [← abs_mul]; congr 1; field_simp [hpb, hsv]; ring
      have h2 : pb * |r1 - q1| = |p1 - (pb / sv) * v1| := by
        dsimp only [r1, q1]; rw [if_neg hpb, if_neg hsv]
        conv_lhs => arg 1; rw [← abs_of_pos hpb_pos]
        rw [← abs_mul]; congr 1; field_simp [hpb, hsv]; ring
      have ht0 : |p0 - (pb / sv) * v0| ≤ |p0 - v0| + |sv - pb| * (v0 / sv) := by
        have hid : p0 - (pb / sv) * v0 = (p0 - v0) + (sv - pb) * (v0 / sv) := by field_simp [hsv]; ring
        rw [hid]
        calc |(p0 - v0) + (sv - pb) * (v0 / sv)|
            ≤ |p0 - v0| + |(sv - pb) * (v0 / sv)| := abs_add_le _ _
          _ = |p0 - v0| + |sv - pb| * (v0 / sv) := by
              rw [abs_mul, abs_of_nonneg (div_nonneg hv0 hsv_pos.le)]
      have ht1 : |p1 - (pb / sv) * v1| ≤ |p1 - v1| + |sv - pb| * (v1 / sv) := by
        have hid : p1 - (pb / sv) * v1 = (p1 - v1) + (sv - pb) * (v1 / sv) := by field_simp [hsv]; ring
        rw [hid]
        calc |(p1 - v1) + (sv - pb) * (v1 / sv)|
            ≤ |p1 - v1| + |(sv - pb) * (v1 / sv)| := abs_add_le _ _
          _ = |p1 - v1| + |sv - pb| * (v1 / sv) := by
              rw [abs_mul, abs_of_nonneg (div_nonneg hv1 hsv_pos.le)]
      have hsum_v : v0 / sv + v1 / sv = 1 := by rw [← add_div]; exact div_self hsv
      have hsp : |sv - pb| ≤ |p0 - v0| + |p1 - v1| := by
        have : sv - pb = -(p0 - v0) + -(p1 - v1) := by dsimp only [sv, pb]; ring
        rw [this]
        calc |-(p0 - v0) + -(p1 - v1)| ≤ |-(p0 - v0)| + |-(p1 - v1)| := abs_add_le _ _
          _ = |p0 - v0| + |p1 - v1| := by rw [abs_neg, abs_neg]
      have hcomb : pb * |r0 - q0| + pb * |r1 - q1| ≤ 2 * (|p0 - v0| + |p1 - v1|) := by
        rw [h1, h2]
        have : |sv - pb| * (v0 / sv) + |sv - pb| * (v1 / sv) = |sv - pb| := by
          rw [← mul_add, hsum_v, mul_one]
        linarith
      have hdist : pb * ((|r0 - q0| + |r1 - q1|) / 2) = (pb * |r0 - q0| + pb * |r1 - q1|) / 2 := by ring
      rw [hdist, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith [hcomb]

/-- Total finite-precision clipping budget over `n` steps and `2^n` window records (SM line 529):
choosing `ξ = ε / (32 * n * 2^n)` bounds the summed clipping error by `ε / 16`. -/
theorem finite_precision_total_budget {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} :
    let ξ := ε / (32 * (n : ℝ) * (2 : ℝ) ^ n)
    (n : ℝ) * (2 : ℝ) ^ n * (2 * ξ) = ε / 16 := by
  intro ξ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
  dsimp only [ξ]
  field_simp [hn0, h20]
  ring

/-- **SM Section VI.C Backward Light-Cone Strip Height (SM line 520):**
Every physical site `x : Site L` within Manhattan graph distance `≤ d` of the target-plus-window
set `insert i₀ (windowOf w i₀)` lies in rows `[i₀.row - (w + d), i₀.row + d]`, a horizontal strip
of at most `w + 2 * d + 1` rows (hence vertical cut width `O(d (w + d))`)! -/
theorem backward_cone_strip_height {L d w : ℕ} (i₀ : Site L) :
    let strip : Finset (Site L) := univ.filter fun x : Site L =>
      ∃ y ∈ insert i₀ (windowOf w i₀), gridDist x y ≤ d
    (∀ x ∈ strip, i₀.1.1 ≤ x.1.1 + (w + d) ∧ x.1.1 ≤ i₀.1.1 + d) ∧
    (strip.image fun x => x.1.1).card ≤ w + 2 * d + 1 := by
  intro strip
  have hrow_bd : ∀ x ∈ strip, i₀.1.1 ≤ x.1.1 + (w + d) ∧ x.1.1 ≤ i₀.1.1 + d := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨y, hy, hdist⟩
    rw [gridDist_eq_natDist] at hdist
    have hxy_row : natDist x.1.1 y.1.1 ≤ d := by omega
    have hy_bd : i₀.1.1 ≤ y.1.1 + w ∧ y.1.1 ≤ i₀.1.1 := by
      rcases mem_insert.mp hy with rfl | hyw
      · exact ⟨by omega, le_rfl⟩
      · have h1 := (mem_filter.mp hyw).2
        have h2 := (mem_filter.mp (mem_filter.mp hyw).1).2
        simp only [rowMajor, Equiv.coe_fn_symm_mk, Fin.lt_def] at h2
        have hy_le : y.1.1 ≤ i₀.1.1 := by
          by_contra hgt
          have hmul : (i₀.1.1 + 1) * L ≤ y.1.1 * L := Nat.mul_le_mul_right L (by omega)
          rw [Nat.add_mul, one_mul] at hmul
          have := i₀.2.2
          omega
        exact ⟨h1, hy_le⟩
    unfold natDist at hxy_row
    omega
  refine ⟨hrow_bd, ?_⟩
  have hsub : strip.image (fun x => x.1.1) ⊆ Icc (i₀.1.1 - (w + d)) (i₀.1.1 + d) := by
    intro r hr
    rcases mem_image.mp hr with ⟨x, hx, rfl⟩
    have ⟨h1, h2⟩ := hrow_bd x hx
    exact mem_Icc.mpr ⟨by omega, h2⟩
  calc (strip.image fun x => x.1.1).card
      ≤ (Icc (i₀.1.1 - (w + d)) (i₀.1.1 + d)).card := card_le_card hsub
    _ = i₀.1.1 + d + 1 - (i₀.1.1 - (w + d)) := Nat.card_Icc _ _
    _ ≤ w + 2 * d + 1 := by omega

end
end Paper.MainTheorems
