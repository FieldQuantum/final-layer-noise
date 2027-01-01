import Paper.MainTheorems

/-!
# Heterogeneous local readout, Supplemental Material S7

The common mask uses any lower bound g on the site rates. A retained bit
is still subject to an additional replacement. Its probability can be set
to zero at g = 1 because then every bit is erased by the common mask.
-/

namespace Paper.Heterogeneous
open Finset FinalLayer Paper.Sampler Paper.ChannelsConcrete Paper.Circuit
noncomputable section

/-- Probability of a replacement conditional on surviving the common mask. -/
def extra (g γ : ℝ) : ℝ := (γ - g) / (1 - g)

theorem extra_spec {g γ : ℝ} (hle : g ≤ γ) (hγ : γ ≤ 1) :
    0 ≤ extra g γ ∧ extra g γ ≤ 1 ∧ g + (1 - g) * extra g γ = γ := by
  rcases (hle.trans hγ).eq_or_lt with he | hlt
  · have h : γ = 1 := le_antisymm hγ (he ▸ hle)
    simp [extra, he, h]
  · have hp := sub_pos.mpr hlt
    unfold extra
    refine ⟨div_nonneg (sub_nonneg.mpr hle) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right hγ g), ?_⟩
    rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]

/-- The zero outcome has probability q when the bit is replaced. -/
def localKernel (γ q : ℝ) (x y : Bool) : ℝ :=
  γ * bit q y + (1 - γ) * (if x = y then 1 else 0)

theorem local_split {g γ : ℝ} (hle : g ≤ γ) (hγ : γ ≤ 1) (q : ℝ) (x y : Bool) :
    localKernel γ q x y =
      g * bit q y + (1 - g) * localKernel (extra g γ) q x y := by
  unfold localKernel
  linear_combination ((if x = y then 1 else 0) - bit q y) * (extra_spec hle hγ).2.2

private theorem bit_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bit q b := by
  cases b
  · exact hq.1
  · exact sub_nonneg.mpr hq.2

theorem local_stochastic {γ q : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Stochastic (localKernel γ q) := by
  constructor
  · intro x y
    exact add_nonneg (mul_nonneg hγ.1 (bit_nonneg hq y))
      (mul_nonneg (sub_nonneg.mpr hγ.2) (by split <;> norm_num))
  · intro x
    cases x <;> simp [Fintype.sum_bool, localKernel, bit] <;> ring

/-- Five labels for a division-free implementation. None means keep.
For some (c, b), the first bit marks common (true) versus extra (false)
replacement, and the second bit is the value written. -/
def labelWeight (g γ q : ℝ) : Option (Bool × Bool) → ℝ
  | none => 1 - γ
  | some (true, b) => g * bit q b
  | some (false, b) => (γ - g) * bit q b

theorem label_spec {g γ q : ℝ} (hg : 0 ≤ g) (hle : g ≤ γ) (hγ : γ ≤ 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∀ l, 0 ≤ labelWeight g γ q l) ∧ (∑ l, labelWeight g γ q l) = 1 ∧
    (∑ b, labelWeight g γ q (some (true, b))) = g ∧
    (∑ b, labelWeight g γ q (some (false, b))) = γ - g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨c, b⟩)
    · exact sub_nonneg.mpr hγ
    cases c
    · exact mul_nonneg (sub_nonneg.mpr hle) (bit_nonneg hq b)
    · exact mul_nonneg hg (bit_nonneg hq b)
  · simp [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, labelWeight, bit]
    ring
  · simp [Fintype.sum_bool, labelWeight, bit]; ring
  · simp [Fintype.sum_bool, labelWeight, bit]; ring

/-- Keeping and the two extra labels reproduce the unnormalized retained
branch of the postprocessing kernel, including at g = 1. -/
theorem labels_retained {g γ : ℝ} (hle : g ≤ γ) (hγ : γ ≤ 1) (q : ℝ) (x y : Bool) :
    labelWeight g γ q none * (if x = y then 1 else 0) +
      labelWeight g γ q (some (false, y)) =
      (1 - g) * localKernel (extra g γ) q x y := by
  have h := local_split hle hγ q x y
  unfold localKernel at h ⊢
  simp only [labelWeight]
  linear_combination h

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The independent local readout kernels, before introducing the common mask. -/
def productKernel (γ q : V → ℝ) (x y : V → Bool) : ℝ :=
  ∏ i, localKernel (γ i) (q i) (x i) (y i)

/-- Postprocessing takes only a sample on the retained set as input. -/
def postKernel (g : ℝ) (γ q : V → ℝ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (y : V → Bool) : ℝ :=
  ∏ i, if i ∈ S then bit (q i) (y i)
       else localKernel (extra g (γ i)) (q i) (pad (univ \ S) z i) (y i)

theorem post_stochastic {g : ℝ} {γ q : V → ℝ} (hle : ∀ i, g ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (S : Finset V) :
    Stochastic (postKernel g γ q S) := by
  have hs (i : V) := local_stochastic
    ⟨(extra_spec (hle i) (hγ i)).1, (extra_spec (hle i) (hγ i)).2.1⟩ (hq i)
  constructor
  · intro z y
    apply prod_nonneg
    intro i _
    split
    · exact bit_nonneg (hq i) _
    · exact (hs i).1 _ _
  · intro z
    unfold postKernel
    rw [← Fintype.prod_sum (fun i b => if i ∈ S then bit (q i) b
      else localKernel (extra g (γ i)) (q i) (pad (univ \ S) z i) b)]
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ S
    · simp [hi, Fintype.sum_bool, bit]
    · simp only [hi, ↓reduceIte]
      exact (hs i).2 _

theorem product_expansion {g : ℝ} {γ : V → ℝ} (hle : ∀ i, g ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (q : V → ℝ) (x y : V → Bool) :
    productKernel γ q x y = ∑ S : Finset V, maskWeight g S *
      postKernel g γ q S (Paper.Sampler.restrict (univ \ S) x) y := by
  unfold productKernel
  simp_rw [fun i => local_split (hle i) (hγ i) (q i) (x i) (y i)]
  rw [prod_add, powerset_univ]
  apply sum_congr rfl
  intro S _
  unfold maskWeight postKernel
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_ite,
    filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter]
  have hpad : (∏ i ∈ univ \ S, localKernel (extra g (γ i)) (q i)
      (pad (univ \ S) (Paper.Sampler.restrict (univ \ S) x) i) (y i)) =
      ∏ i ∈ univ \ S, localKernel (extra g (γ i)) (q i) (x i) (y i) := by
    apply prod_congr rfl
    intro i hi
    simp [pad, Paper.Sampler.restrict, hi]
  rw [hpad]
  ring

private theorem push_restrict (p : (V → Bool) → ℝ) (T : Finset V)
    (K : (↥T → Bool) → (V → Bool) → ℝ) (y : V → Bool) :
    (∑ x, p x * K (Paper.Sampler.restrict T x) y) = push (marginalDist p T) K y := by
  rw [← sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict T) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  unfold marginalDist marginalOn
  have hf : univ.filter (fun x => Paper.Sampler.restrict T x = z) =
      univ.filter (agreeOn T (pad T z)) := by
    ext x
    simp only [mem_filter, funext_iff, agreeOn_pad_iff Subset.rfl, Paper.Sampler.restrict]
  rw [← hf, sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

/-- Mix the retained sampler over the independent common mask. -/
def maskedLaw (g : ℝ) (γ q : V → ℝ)
    (a : ∀ T : Finset V, (↥T → Bool) → ℝ) : (V → Bool) → ℝ :=
  push (maskWeight g) (fun S => push (a (univ \ S)) (postKernel g γ q S))

theorem common_mask {g : ℝ} {γ : V → ℝ} (hle : ∀ i, g ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (q : V → ℝ) (p : (V → Bool) → ℝ) :
    push p (productKernel γ q) = maskedLaw g γ q (marginalDist p) := by
  funext y
  unfold push maskedLaw
  simp_rw [product_expansion hle hγ, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  dsimp only
  rw [← push_restrict, mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- TV after all replacements is bounded by the average retained error. -/
theorem common_mask_tv {g : ℝ} {γ q : V → ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i, g ≤ γ i) (hγ : ∀ i, γ i ≤ 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (p : (V → Bool) → ℝ) (a : ∀ T : Finset V, (↥T → Bool) → ℝ) :
    tv (push p (productKernel γ q)) (maskedLaw g γ q a) ≤
      ∑ S : Finset V, maskWeight g S * tv (marginalDist p (univ \ S)) (a (univ \ S)) := by
  rw [common_mask hle hγ]
  exact tv_readout (fun S : Finset V =>
    show 0 ≤ maskWeight g S from
      mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg (sub_nonneg.mpr hg.2) _))
    (fun S => marginalDist p (univ \ S)) (fun S => a (univ \ S))
    (postKernel g γ q) (post_stochastic hle hγ hq)

/-- The endpoint g = 1 has no dependence on the ideal distribution. -/
theorem full_replacement {γ : V → ℝ} (hle : ∀ i, 1 ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (q : V → ℝ) (p : (V → Bool) → ℝ) (hp : ∑ x, p x = 1) :
    push p (productKernel γ q) = fun y => ∏ i, bit (q i) (y i) := by
  have hone (i : V) : γ i = 1 := le_antisymm (hγ i) (hle i)
  funext y
  simp only [push, productKernel, localKernel, hone, one_mul, sub_self, zero_mul,
    add_zero, ← sum_mul, hp]

/-! ## Site-dependent concrete qubit channels -/

open Matrix Paper.HaarMeasure

private theorem effect_entry (N : QubitChannel) (b : Bool) (i j : Qubit) :
    (if b then effect1 N else effect0 N) i j =
      ∑ r : Qubit, star ((eigenUnitary N).val r i) *
        ((readout (lamHi N) (lamLo N) (qubitToBool r) b : ℝ) : ℂ) *
          (eigenUnitary N).val r j := by
  let Vg := eigenUnitary N
  let Vm := Vg.val
  let dVal (b : Bool) (q : Qubit) : ℝ :=
    readout (lamHi N) (lamLo N) (qubitToBool q) b
  have hdiag : (if b then effect1 N else effect0 N) =
      star Vm * Matrix.diagonal (fun q => ((dVal b q : ℝ) : ℂ)) * Vm := by
    have hV : Vm * (if b then effect1 N else effect0 N) * star Vm =
        Matrix.diagonal (fun q => ((dVal b q : ℝ) : ℂ)) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eigenUnitary_diag_effect0 N]
        ext r c; fin_cases r <;> fin_cases c <;> simp [dVal, readout, bit, qubitToBool]
      · simp only [↓reduceIte]
        rw [eigenUnitary_diag_effect1 N]
        ext r c; fin_cases r <;> fin_cases c <;> simp [dVal, readout, bit, qubitToBool]
    calc (if b then effect1 N else effect0 N)
        = (star Vm * Vm) * (if b then effect1 N else effect0 N) * (star Vm * Vm) := by
            rw [Vg.prop.1, one_mul, mul_one]
      _ = star Vm * (Vm * (if b then effect1 N else effect0 N) * star Vm) * Vm := by
            simp only [mul_assoc]
      _ = star Vm * Matrix.diagonal (fun q => ((dVal b q : ℝ) : ℂ)) * Vm := by rw [hV]
  rw [hdiag]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro q _
  rw [Finset.sum_eq_single q]
  · simp [mul_assoc, Vm, Vg, dVal]
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (mem_univ _) h

/-- Diagonalize each readout effect separately. No independence assumption on
the input state is required. -/
theorem hybridNoisyBorn_eq_product (M : V → QubitChannel) (ψ : State V) :
    hybridNoisyBorn M ψ =
      push (bornProb (applyAllSingles (fun i => eigenUnitary (M i)) ψ))
        (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i))) := by
  funext x
  let Vg := fun v => eigenUnitary (M v)
  let Vm := fun v => (Vg v).val
  let dVal (v : V) (b : Bool) (q : Qubit) : ℝ :=
    readout (lamHi (M v)) (lamLo (M v)) (qubitToBool q) b
  -- Expand the product `∏ v, M_{x v} (a v) (b v)` into a sum over `q : Config V`
  have hprod : ∀ a b : Config V,
      (∏ v : V, (if x v then effect1 (M v) else effect0 (M v)) (a v) (b v)) =
      ∑ q : Config V,
        (∏ v : V, star (Vm v (q v) (a v))) *
        ((∏ v : V, dVal v (x v) (q v) : ℝ) : ℂ) *
        (∏ v : V, Vm v (q v) (b v)) := by
    intro a b
    simp_rw [effect_entry, Fintype.prod_sum]
    apply sum_congr rfl
    intro q _
    simp only [Complex.ofReal_prod, Finset.prod_mul_distrib, Vm, Vg, dVal]
  -- Substitute into `hybridNoisyBorn` and collapse sums over `a` and `b` using `applyAllSingles_apply`
  unfold hybridNoisyBorn
  simp_rw [hprod, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 1; arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  -- Now outer sum is over `q : Config V`, inner over `b` then `a`
  have hterm : ∀ q : Config V,
      (∑ b : Config V, ∑ a : Config V,
        star (ψ a) * ((∏ v : V, star (Vm v (q v) (a v))) *
          ((∏ v : V, dVal v (x v) (q v) : ℝ) : ℂ) * (∏ v : V, Vm v (q v) (b v))) * ψ b).re =
      ‖applyAllSingles Vg ψ q‖ ^ 2 * ∏ v : V, dVal v (x v) (q v) := by
    intro q
    have hfac :
        (∑ b : Config V, ∑ a : Config V,
          star (ψ a) * ((∏ v : V, star (Vm v (q v) (a v))) *
            ((∏ v : V, dVal v (x v) (q v) : ℝ) : ℂ) * (∏ v : V, Vm v (q v) (b v))) * ψ b) =
        ((∏ v : V, dVal v (x v) (q v) : ℝ) : ℂ) *
          (star (applyAllSingles Vg ψ q) * applyAllSingles Vg ψ q) := by
      rw [applyAllSingles_apply, star_sum]
      simp_rw [star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      ring
    rw [hfac, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [Complex.re_sum]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (configBoolEquiv V)]
  apply sum_congr rfl
  intro y _
  unfold bornProb dVal productKernel
  congr 1
  apply prod_congr rfl
  intro v _
  have hqb : qubitToBool (configBoolEquiv V y v) = y v := by
    cases h : y v <;> simp [configBoolEquiv, boolToQubit, qubitToBool, h]
  rw [hqb]
  obtain ⟨hlo, hle, hhi⟩ := lam_bounds (M v)
  exact readout_decomposition hlo hle hhi (y v) (x v)

theorem channel_bounds (N : QubitChannel) :
    gammaEff N ∈ Set.Icc (0 : ℝ) 1 ∧ fillBias N ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hle, hhi⟩ := lam_bounds N
  obtain ⟨ha, hb, hc, hd, _⟩ := rate_bounds hlo hle hhi
  exact ⟨⟨ha, hb⟩, hc, hd⟩

theorem hybridNoisyBorn_eq_maskedLaw (M : V → QubitChannel) (ψ : State V)
    {g : ℝ} (hle : ∀ i, g ≤ gammaEff (M i)) :
    hybridNoisyBorn M ψ =
      maskedLaw g (fun i => gammaEff (M i)) (fun i => fillBias (M i))
        (marginalDist (bornProb (applyAllSingles (fun i => eigenUnitary (M i)) ψ))) := by
  rw [hybridNoisyBorn_eq_product]
  exact common_mask hle (fun i => (channel_bounds (M i)).1.2) _ _

theorem hybridNoisyBorn_tv (M : V → QubitChannel) (ψ : State V)
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ i, g ≤ gammaEff (M i))
    (a : ∀ T : Finset V, (↥T → Bool) → ℝ) :
    tv (hybridNoisyBorn M ψ)
        (maskedLaw g (fun i => gammaEff (M i)) (fun i => fillBias (M i)) a) ≤
      ∑ S : Finset V, maskWeight g S *
        tv (marginalDist (bornProb (applyAllSingles (fun i => eigenUnitary (M i)) ψ))
             (univ \ S)) (a (univ \ S)) := by
  rw [hybridNoisyBorn_eq_product]
  exact common_mask_tv hg hle (fun i => (channel_bounds (M i)).1.2)
    (fun i => (channel_bounds (M i)).2) _ _

/-! ## The row sampler and its Haar-averaged error -/

open MeasureTheory Paper.MainTheorems

/-- Retain the whole common-mask complement while generating the row history.
Extra replacements are applied after this step. -/
def rowLaw {L : ℕ} (M : Site L → QubitChannel) (g : ℝ) (w : ℕ)
    (ψ : State (Site L)) : (Site L → Bool) → ℝ :=
  maskedLaw g (fun i => gammaEff (M i)) (fun i => fillBias (M i))
    (fun T => rowSampler (bornProb (applyAllSingles (fun i => eigenUnitary (M i)) ψ)) T w)

/-- S7, inequality for the mean output TV before applying the retained-site
estimate. Integrability of the output error follows from its measurable
finite-sum expression and the integrable retained-site bound. -/
theorem haar_tv_reduction {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (M : Site L → QubitChannel) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (w : ℕ) :
    (∫ U, tv (hybridNoisyBorn M (circuitState L d U)) (rowLaw M g w (circuitState L d U))
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      ∫ U, (∑ S : Finset (Site L), maskWeight g S *
        tv (marginalDist (circuitBorn L d U) (univ \ S))
          (rowSampler (circuitBorn L d U) (univ \ S) w))
        ∂circuitHaar (Fin (circuitEdges L d).length) := by
  let γ := fun i => gammaEff (M i)
  let q := fun i => fillBias (M i)
  let W := fun i => eigenUnitary (M i)
  let μ := circuitHaar (Fin (circuitEdges L d).length)
  let B := circuitBorn L d
  let out := fun U => tv (push (B U) (productKernel γ q))
    (maskedLaw g γ q (fun T => rowSampler (B U) T w))
  let ret := fun U => ∑ S : Finset (Site L), maskWeight g S *
    tv (marginalDist (B U) (univ \ S)) (rowSampler (B U) (univ \ S) w)
  have hbound (U) : out U ≤ ret U :=
    common_mask_tv hg hle (fun i => (channel_bounds (M i)).1.2)
      (fun i => (channel_bounds (M i)).2) (B U) (fun T => rowSampler (B U) T w)
  have hi : Integrable ret μ :=
    integrable_finset_sum univ fun S _ =>
      (integrable_tv_retained (L := L) (d := d) (univ \ S) w).const_mul (maskWeight g S)
  have hm : Measurable out := by
    unfold out tv
    refine (Finset.measurable_sum _ fun y _ =>
      continuous_abs.measurable.comp (Measurable.sub ?_ ?_)).div measurable_const
    · exact Finset.measurable_sum _ fun x _ =>
        (continuous_circuitBorn L d x).measurable.mul measurable_const
    · exact Finset.measurable_sum (univ : Finset (Finset (Site L))) fun S _ =>
        measurable_const.mul (Finset.measurable_sum (univ : Finset (↥(univ \ S) → Bool))
          fun z _ => (measurable_rowSampler (d := d) (univ \ S) w z).mul measurable_const)
  have ho : Integrable out μ := by
    refine Integrable.mono' hi hm.aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
    have ho0 : 0 ≤ out U := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg ho0]
    exact hbound U
  let A := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd) W
  let shift : (Fin (circuitEdges L d).length → Gate EdgeSpace) ≃ᵐ
      (Fin (circuitEdges L d).length → Gate EdgeSpace) :=
    (Homeomorph.piCongrRight fun k => Homeomorph.mulLeft (A k)).toMeasurableEquiv
  have hmp : MeasurePreserving shift μ μ :=
    MeasureTheory.measurePreserving_pi (fun _ => haarU4) (fun _ => haarU4)
      (fun k => measurePreserving_mul_left haarU4 (A k))
  have heq : (fun U => tv (hybridNoisyBorn M (circuitState L d U))
      (rowLaw M g w (circuitState L d U))) = fun U => out (shift U) := by
    funext U
    rw [hybridNoisyBorn_eq_product]
    unfold rowLaw
    rw [circuitState_absorb_singles hL hd W U]
    rfl
  rw [heq, hmp.integral_comp' out]
  exact integral_mono ho hi hbound

end
end Paper.Heterogeneous
