import Paper.Seeded.LocalGeometry
import Paper.Seeded.SingleSiteConcrete
import FinalLayer.LayerInput
import FinalLayer.Parseval

/-!
# Concrete Quantum Disintegration, Heisenberg `HaarPass`, and Output Twirl

This module provides the exact quantum-mechanical and measure-theoretic bridge from the
actual depth-`d` four-matching 2D random circuit (`Paper.Seeded.Circuit.circuitBorn L d U`) under
`Paper.HaarMeasure.circuitHaar` to the repaired Section II interfaces (`StrictLayerInput`,
`StrictLayerEndpoint`):

1. **Concrete Probability Measures (`unifBool`, `circuitHaar` factorization, `withDensity`):**
   - Uniform probability measure `unifBool I` on finite Boolean cubes `I → Bool`.
   - Measure-preserving splitting (`circuitHaar_equiv`, `circuitHaar_split`, `circuitHaar_finSucc`,
     `circuitHaar_leftMul`) for partitioning and peeling gates from `circuitHaar`.
   - Concrete Born-weighted exterior probability measure `extMeasure` via `Measure.withDensity`.
2. **Exact Layered Circuit Commutation & Causal Cancellation:**
   - `circuitLayerEdges L d`: pairs every gate index `k` in `circuitEdges L d` with its exact
     layer `gateLayer L d k < d`, proving `matchingEdges_nodup`, layer monotonicity, and
     same-layer vertex-disjointness.
   - `applyGateList_commute_closed`: if no gate outside `S` shares a vertex with an earlier gate
     in `S`, then `U_all = U_S ∘ U_{Sᶜ}`.
   - `applyGateList_cancel_outside`: any unitary list touching no site in `A` leaves the
     marginal Born distribution and every `Z_S` (`S ⊆ A`) expectation identically invariant.
3. **Concrete Multi-Rectangle Terminal Disintegration (SM Eq. S10):**
   - For any finite family of separated physical rectangles `V_i`, reduces `circuitEdges L d`
     to `K_all` (backward light cone of `A_kept ∪ E_sites`), splits `K_all = G_term ⊔ K_ext`
     via `LocalGeometry.terminalG_causal_separation`, conditions on `(U_ext, z_ext) ~ μ₀`
     yielding a normalized conditional state `ψ_cond` on `Site L`, and reinserts fresh
     independent Haar gates on `G_all \ G_term` without altering any `Z_S` (`S ⊆ A_kept`).
   - Proves exact `avgNorm` equality `avgNorm ν_M m_in = avgNorm μ b` and `FlipLaw μ b`.
4. **Concrete Heisenberg `HaarPass` and Single-Qubit Output Twirl:**
   - Constructs `HaarPass {e j} (f d j) (f d (j + 1))` for every serialized Heisenberg gate `e j`
     of `G_all` using `Paper.HaarMeasure.haarU4` and the explicit two-copy `MatrixTest`.
   - Uses `FinalLayer.pauli_orbit` + `Paper.Seeded.Circuit.absorb_all_singles` + left-invariance of
     `circuitHaar` to prove the exact output twirl identity:
     `∑ S, ∫ u, (b u S)^2 ∂μ = ∑ d, ∑ p, selected U marks (family d) p * f d 0 p`!
-/

set_option autoImplicit false

namespace Paper.Seeded.CircuitDisintegration

open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.LightCone Paper.Seeded.CoarseGrid Paper.Seeded.LocalGeometry
open scoped Kronecker ComplexConjugate Classical

noncomputable section

/-! ## 1. Measure Helpers: `unifBool`, `circuitHaar` Splitting/Peeling, and `extMeasure` -/

/-- Every finite function space `I → Bool` has discrete measurable space (since `Bool` is discrete). -/
instance instDiscreteMeasurableSpaceFunBool (I : Type) [Fintype I] :
    DiscreteMeasurableSpace (I → Bool) := by
  constructor
  intro s
  have hs : s = ⋃ z ∈ s, ({z} : Set (I → Bool)) := by
    ext x; simp
  rw [hs]
  refine Set.Finite.measurableSet_biUnion (Set.toFinite s) fun z _ => ?_
  have hsing : ({z} : Set (I → Bool)) = Set.univ.pi fun i => {z i} := by
    ext x; simp [funext_iff]
  rw [hsing]
  exact MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete

/-- Measurability of a function `α × β → γ` when `β` is finite discrete and each slice is measurable. -/
theorem measurable_prod_finite_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Fintype β] [MeasurableSpace γ] {f : α × β → γ}
    (hf : ∀ b : β, Measurable (fun a => f (a, b))) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ b : β, ((fun a => f (a, b)) ⁻¹' s) ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun b => (hf b hs).prod MeasurableSet.of_discrete

/-- Clean integral-change-of-variables helper for `MeasurePreserving` without `▸` casts. -/
theorem mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  have h1 : AEStronglyMeasurable g (Measure.map f μ) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  have h2 := MeasureTheory.integral_map hmp.measurable.aemeasurable h1
  rw [hmp.map_eq] at h2
  exact h2.symm

/-- First projection from a product with a probability measure is measure-preserving. -/
theorem mp_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fst hs,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by ext ⟨a, b⟩; simp,
    Measure.prod_prod, measure_univ, mul_one]

/-- Concrete uniform probability measure on a finite Boolean cube `I → Bool`. -/
def unifBool (I : Type) [Fintype I] : Measure (I → Bool) :=
  ((2 : ENNReal) ^ Fintype.card I)⁻¹ • Measure.count

instance instIsProbabilityMeasureUnifBool (I : Type) [Fintype I] :
    IsProbabilityMeasure (unifBool I) := by
  constructor
  rw [unifBool, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

theorem count_real_singleton {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] (b : β) :
    (Measure.count : Measure β).real {b} = 1 := by
  rw [Measure.real_def, Measure.count_apply MeasurableSet.of_discrete, Set.encard_singleton,
    ENat.toENNReal_one, ENNReal.toReal_one]

theorem integral_unifBool {I : Type} [DecidableEq I] [Fintype I] (f : (I → Bool) → ℝ) :
    (∫ z, f z ∂unifBool I) = (1 / (2 : ℝ) ^ Fintype.card I) * ∑ z : I → Bool, f z := by
  rw [unifBool, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, one_div]
  congr 1
  rw [integral_fintype _ (Integrable.of_finite)]
  simp [count_real_singleton]

theorem measurePreserving_unifBool_equiv {I : Type} [Fintype I] (e : Equiv.Perm (I → Bool)) :
    MeasurePreserving e (unifBool I) (unifBool I) := by
  refine ⟨measurable_of_finite _, ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  simp only [unifBool, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  rw [Set.encard_eq_coe_toFinset_card, Set.encard_eq_coe_toFinset_card]
  have hcard : (e ⁻¹' s).toFinset.card = s.toFinset.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      have h : x ∈ e ⁻¹' s := Set.mem_toFinset.mp hx
      exact Set.mem_toFinset.mpr h
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro y hy
      have h : e.symm y ∈ e ⁻¹' s := by simpa using Set.mem_toFinset.mp hy
      exact ⟨e.symm y, Set.mem_toFinset.mpr h, e.apply_symm_apply y⟩
  exact congrArg (fun n : ℕ => ((n : ENat) : ENNReal)) hcard

theorem measurePreserving_invertBit {I : Type} [DecidableEq I] [Fintype I] (i : I) :
    MeasurePreserving (fun z : I → Bool => invertBit z i) (unifBool I) (unifBool I) := by
  let e : Equiv.Perm (I → Bool) := {
    toFun := fun z => invertBit z i
    invFun := fun z => invertBit z i
    left_inv := fun z => by
      funext j; by_cases h : j = i
      · subst h; simp [invertBit]
      · simp [invertBit, h]
    right_inv := fun z => by
      funext j; by_cases h : j = i
      · subst h; simp [invertBit]
      · simp [invertBit, h]
  }
  exact measurePreserving_unifBool_equiv e

/-- Reindexing `circuitHaar` along a bijection `α ≃ β` is measure-preserving. -/
theorem measurePreserving_circuitHaar_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    MeasurePreserving (fun (U : α → Gate EdgeSpace) (b : β) => U (e.symm b))
      (circuitHaar α) (circuitHaar β) := by
  unfold circuitHaar
  have h := MeasureTheory.measurePreserving_piCongrLeft (fun _ : β => haarU4) e
  have heq : (fun (U : α → Gate EdgeSpace) (b : β) => U (e.symm b)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : β => Gate EdgeSpace) e) := by
    funext U b
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft']
  rw [heq]
  exact h

/-- Splitting `circuitHaar (α ⊕ β)` into `(circuitHaar α).prod (circuitHaar β)`. -/
theorem measurePreserving_circuitHaar_sum {α β : Type} [Fintype α] [Fintype β] :
    MeasurePreserving (fun U : (α ⊕ β) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr))
      (circuitHaar (α ⊕ β)) ((circuitHaar α).prod (circuitHaar β)) := by
  have hmeas : Measurable (fun U : (α ⊕ β) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr)) :=
    (measurable_pi_lambda _ fun a => measurable_pi_apply (Sum.inl a)).prodMk
      (measurable_pi_lambda _ fun b => measurable_pi_apply (Sum.inr b))
  let eqv : ((α ⊕ β) → Gate EdgeSpace) ≃ᵐ ((α → Gate EdgeSpace) × (β → Gate EdgeSpace)) := {
    toFun := fun U => (U ∘ Sum.inl, U ∘ Sum.inr)
    invFun := fun p x => Sum.casesOn x p.1 p.2
    left_inv := fun U => by funext x; cases x <;> rfl
    right_inv := fun ⟨f, g⟩ => by apply Prod.ext <;> funext x <;> rfl
    measurable_toFun := hmeas
    measurable_invFun := measurable_pi_lambda _ fun x => by
      cases x with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
  }
  have hinv : MeasurePreserving eqv.symm ((circuitHaar α).prod (circuitHaar β)) (circuitHaar (α ⊕ β)) := by
    refine ⟨eqv.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun E hE => ?_
    rw [Measure.map_apply eqv.symm.measurable (MeasurableSet.univ_pi hE)]
    have hpre : eqv.symm ⁻¹' Set.univ.pi E =
        (Set.univ.pi (fun a : α => E (Sum.inl a))) ×ˢ (Set.univ.pi (fun b : β => E (Sum.inr b))) := by
      ext ⟨f, g⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        eqv, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
      exact ⟨fun h => ⟨fun a => h (Sum.inl a), fun b => h (Sum.inr b)⟩,
             fun ⟨h1, h2⟩ x => Sum.casesOn x h1 h2⟩
    rw [hpre, Measure.prod_prod, circuitHaar, circuitHaar, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  exact hinv.symm eqv.symm

/-- Splitting `circuitHaar ι` along a decidable predicate `P : ι → Prop`. -/
theorem measurePreserving_circuitHaar_partition {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    MeasurePreserving
      (fun U : ι → Gate EdgeSpace =>
        ((fun i : {i : ι // P i} => U i.1), (fun i : {i : ι // ¬ P i} => U i.1)))
      (circuitHaar ι) ((circuitHaar {i : ι // P i}).prod (circuitHaar {i : ι // ¬ P i})) := by
  let e : ι ≃ ({i : ι // P i} ⊕ {i : ι // ¬ P i}) := (Equiv.sumCompl P).symm
  have h1 := measurePreserving_circuitHaar_equiv e
  have h2 := measurePreserving_circuitHaar_sum (α := {i : ι // P i}) (β := {i : ι // ¬ P i})
  have hcomp := h2.comp h1
  have hfun : (fun U : ι → Gate EdgeSpace =>
      ((fun i : {i : ι // P i} => U i.1), (fun i : {i : ι // ¬ P i} => U i.1))) =
      (fun U : ({i : ι // P i} ⊕ {i : ι // ¬ P i}) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr)) ∘
      (fun (U : ι → Gate EdgeSpace) b => U (e.symm b)) := by
    funext U
    apply Prod.ext <;> funext i <;> simp [e, Equiv.sumCompl]
  rw [hfun]
  exact hcomp

/-- Peeling off the last gate `Fin.last m` from `circuitHaar (Fin (m + 1))`. -/
theorem measurePreserving_circuitHaar_finSucc (m : ℕ) :
    MeasurePreserving
      (fun U : Fin (m + 1) → Gate EdgeSpace => ((fun j : Fin m => U j.castSucc), U (Fin.last m)))
      (circuitHaar (Fin (m + 1))) ((circuitHaar (Fin m)).prod haarU4) := by
  let e : Fin (m + 1) ≃ (Fin m ⊕ Unit) := {
    toFun := fun i => if h : i.1 < m then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
    invFun := fun s => match s with | Sum.inl j => j.castSucc | Sum.inr () => Fin.last m
    left_inv := fun i => by
      dsimp only
      split_ifs with h
      · exact Fin.ext rfl
      · exact Fin.ext (by simp only [Fin.last]; omega)
    right_inv := fun s => by
      cases s with
      | inl j => simp [j.2]
      | inr u => cases u; simp [Fin.last]
  }
  have h1 := measurePreserving_circuitHaar_equiv e
  have h2 := measurePreserving_circuitHaar_sum (α := Fin m) (β := Unit)
  have h3 : MeasurePreserving (fun f : Unit → Gate EdgeSpace => f ()) (circuitHaar Unit) haarU4 := by
    refine ⟨measurable_pi_apply (), ?_⟩
    symm
    have heq : Measure.map (fun f : Unit → Gate EdgeSpace => f ()) (circuitHaar Unit) = haarU4 := by
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply ()) hs]
      have hpre : (fun f : Unit → Gate EdgeSpace => f ()) ⁻¹' s = Set.univ.pi (fun _ : Unit => s) := by
        ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        exact ⟨fun h _ => h, fun h => h ()⟩
      rw [hpre, circuitHaar, Measure.pi_pi]
      simp
    exact heq.symm
  have h4 : MeasurePreserving (Prod.map id (fun f : Unit → Gate EdgeSpace => f ()))
      ((circuitHaar (Fin m)).prod (circuitHaar Unit)) ((circuitHaar (Fin m)).prod haarU4) :=
    (MeasurePreserving.id _).prod h3
  have hcomp := h4.comp (h2.comp h1)
  have hfun : (fun U : Fin (m + 1) → Gate EdgeSpace =>
      ((fun j : Fin m => U j.castSucc), U (Fin.last m))) =
      (Prod.map id (fun f : Unit → Gate EdgeSpace => f ())) ∘
      (fun U : (Fin m ⊕ Unit) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr)) ∘
      (fun (U : Fin (m + 1) → Gate EdgeSpace) b => U (e.symm b)) := by
    funext U
    apply Prod.ext
    · funext j; rfl
    · rfl
  rw [hfun]
  exact hcomp

/-- Left multiplication by any fixed gate tuple `L : ι → Gate EdgeSpace` preserves `circuitHaar ι`. -/
theorem measurePreserving_circuitHaar_leftMul {ι : Type} [Fintype ι] (L : ι → Gate EdgeSpace) :
    MeasurePreserving (fun U : ι → Gate EdgeSpace => fun i => L i * U i)
      (circuitHaar ι) (circuitHaar ι) :=
  measurePreserving_pi _ _ (fun i => measurePreserving_mul_left haarU4 (L i))

/-- Bounded measurable real functions on a probability space are integrable. -/
theorem integrable_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

/-- Product-measure integral of a measurable function independent of the second factor. -/
theorem integral_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) :
    (∫ p : α × β, f p.1 ∂(μ.prod ν)) = ∫ a, f a ∂μ :=
  mp_integral_comp (mp_fst_prob μ ν) hf

/-- Weighted mixture measure on `α × β` where `β` is finite discrete and `w : α → β → ℝ` is a
measurable probability kernel (`0 ≤ w a b`, `∑ b, w a b = 1`). -/
def kernelMeasure {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Fintype β]
    (μ : Measure α) (w : α → β → ℝ) : Measure (α × β) :=
  (μ.prod Measure.count).withDensity (fun p => ENNReal.ofReal (w p.1 p.2))

theorem isProbabilityMeasure_kernelMeasure {α β : Type} [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [Fintype β]
    (μ : Measure α) [IsProbabilityMeasure μ] (w : α → β → ℝ)
    (hw_meas : ∀ b, Measurable (fun a => w a b))
    (hw_nn : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b, w a b = 1) :
    IsProbabilityMeasure (kernelMeasure μ w) := by
  have hmeas_w : Measurable (fun p : α × β => ENNReal.ofReal (w p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_prod_finite_right hw_meas)
  constructor
  rw [kernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_prod _ hmeas_w.aemeasurable]
  have hinner : ∀ a : α, ∫⁻ b : β, ENNReal.ofReal (w a b) ∂Measure.count = 1 := fun a => by
    rw [lintegral_count]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun b _ => hw_nn a b), hw_sum a,
      ENNReal.ofReal_one]
  simp_rw [hinner]
  simp

theorem integral_kernelMeasure {α β : Type} [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [Fintype β]
    (μ : Measure α) [IsProbabilityMeasure μ] (w : α → β → ℝ)
    (hw_meas : ∀ b, Measurable (fun a => w a b))
    (hw_nn : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b, w a b = 1)
    {f : α × β → ℝ} (hf_meas : ∀ b, Measurable (fun a => f (a, b)))
    {C : ℝ} (hf_bd : ∀ a b, |f (a, b)| ≤ C) :
    (∫ p, f p ∂kernelMeasure μ w) = ∫ a, (∑ b, w a b * f (a, b)) ∂μ := by
  have hw_le1 : ∀ a b, w a b ≤ 1 := fun a b => by
    rw [← hw_sum a]; exact single_le_sum (fun b' _ => hw_nn a b') (mem_univ b)
  have hmeas_w : Measurable (fun p : α × β => ENNReal.ofReal (w p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_prod_finite_right hw_meas)
  have hlt : ∀ᵐ p ∂(μ.prod Measure.count), ENNReal.ofReal (w p.1 p.2) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul hmeas_w hlt]
  have hsimp : (fun p : α × β => (ENNReal.ofReal (w p.1 p.2)).toReal • f p) =
      fun p => w p.1 p.2 * f p := by
    funext ⟨a, b⟩; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn a b)]
  rw [hsimp]
  have hint_prod : Integrable (fun p : α × β => w p.1 p.2 * f p) (μ.prod Measure.count) := by
    haveI : IsFiniteMeasure (Measure.count : Measure β) :=
      ⟨by rw [Measure.count_univ]; exact ENat.toENNReal_lt_top.mpr (by rw [ENat.card_eq_coe_fintype_card]; exact ENat.coe_lt_top _)⟩
    haveI : IsFiniteMeasure (μ.prod (Measure.count : Measure β)) := inferInstance
    refine (integrable_const (max 0 C)).mono'
      ((measurable_prod_finite_right fun b => (hw_meas b).mul (hf_meas b)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ⟨a, b⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn a b)]
    calc w a b * |f (a, b)| ≤ 1 * max 0 C :=
          mul_le_mul (hw_le1 a b) ((hf_bd a b).trans (le_max_right 0 C)) (abs_nonneg _) zero_le_one
      _ = max 0 C := one_mul _
  rw [integral_prod _ hint_prod]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  dsimp only
  rw [integral_fintype _ (Integrable.of_finite)]
  simp [count_real_singleton]

/-! ## 2. Exact Layered Circuit Structure, Commutation, and Causal Cancellation -/

/-- `horizMatching` is duplicate-free. -/
theorem horizMatching_nodup (L p : ℕ) : (horizMatching L p).Nodup := by
  unfold horizMatching
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · refine (List.nodup_finRange L).filterMap fun c₁ c₂ e h1 h2 => ?_
    simp only at h1 h2
    split_ifs at h1
    · split_ifs at h2
      · simp only [Option.mem_def, Option.some.injEq] at h1 h2
        exact congrArg (fun x : Site L × Site L => x.1.2) (h1.trans h2.symm)
      · simp at h2
    · simp at h1
  · refine (List.nodup_finRange L).pairwise_of_forall_ne fun r₁ _ r₂ _ hne e he1 he2 => ?_
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at he1 he2
    rcases he1 with ⟨c₁, h1⟩; rcases he2 with ⟨c₂, h2⟩
    split_ifs at h1
    split_ifs at h2
    have h1' := Option.some.inj h1
    have h2' := Option.some.inj h2
    exact hne (congrArg (fun x : Site L × Site L => x.1.1) (h1'.trans h2'.symm))

/-- `vertMatching` is duplicate-free. -/
theorem vertMatching_nodup (L p : ℕ) : (vertMatching L p).Nodup := by
  unfold vertMatching
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · refine (List.nodup_finRange L).filterMap fun c₁ c₂ e h1 h2 => ?_
    simp only at h1 h2
    split_ifs at h1
    · split_ifs at h2
      simp only [Option.mem_def, Option.some.injEq] at h1 h2
      exact congrArg (fun x : Site L × Site L => x.1.2) (h1.trans h2.symm)
    · simp at h1
  · refine (List.nodup_finRange L).pairwise_of_forall_ne fun r₁ _ r₂ _ hne e he1 he2 => ?_
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at he1 he2
    rcases he1 with ⟨c₁, h1⟩; rcases he2 with ⟨c₂, h2⟩
    split_ifs at h1
    split_ifs at h2
    have h1' := Option.some.inj h1
    have h2' := Option.some.inj h2
    exact hne (congrArg (fun x : Site L × Site L => x.1.1) (h1'.trans h2'.symm))

/-- Every matching layer `matchingEdges L r` is duplicate-free. -/
theorem matchingEdges_nodup (L : ℕ) (r : Fin 4) : (matchingEdges L r).Nodup := by
  fin_cases r
  · exact horizMatching_nodup L 0
  · exact horizMatching_nodup L 1
  · exact vertMatching_nodup L 1
  · exact vertMatching_nodup L 0

/-- Layer-tagged gate list `(t, e)` of the concrete depth-`d` four-matching circuit. -/
def circuitLayerEdges (L d : ℕ) : List (ℕ × (Site L × Site L)) :=
  (List.range d).flatMap fun t =>
    (matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).map fun e => (t, e)

theorem circuitLayerEdges_map_snd (L d : ℕ) :
    (circuitLayerEdges L d).map Prod.snd = circuitEdges L d := by
  simp [circuitLayerEdges, circuitEdges, List.map_flatMap, List.map_map, Function.comp_def]

theorem circuitLayerEdges_length (L d : ℕ) :
    (circuitLayerEdges L d).length = (circuitEdges L d).length := by
  rw [← circuitLayerEdges_map_snd L d, List.length_map]

theorem circuitLayerEdges_nodup (L d : ℕ) : (circuitLayerEdges L d).Nodup := by
  unfold circuitLayerEdges
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (matchingEdges_nodup L _).map fun _ _ h => congrArg Prod.snd h, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun t₁ _ t₂ _ hne x hx1 hx2 => ?_
  simp only [List.mem_map] at hx1 hx2
  rcases hx1 with ⟨e₁, _, rfl⟩; rcases hx2 with ⟨e₂, _, h2⟩
  exact hne (congrArg Prod.fst h2).symm

/-- Exact layer index `t ∈ {0, ..., d - 1}` of gate `k` in `circuitEdges L d`. -/
def gateLayer (L d : ℕ) (k : Fin (circuitEdges L d).length) : ℕ :=
  ((circuitLayerEdges L d).get ⟨k.1, (circuitLayerEdges_length L d).symm ▸ k.2⟩).1

theorem circuitLayerEdges_get_eq (L d : ℕ) (k : Fin (circuitEdges L d).length) :
    (circuitLayerEdges L d).get ⟨k.1, (circuitLayerEdges_length L d).symm ▸ k.2⟩ =
      (gateLayer L d k, (circuitEdges L d).get k) := by
  refine Prod.ext rfl ?_
  have hlen : k.1 < (circuitLayerEdges L d).length := by rw [circuitLayerEdges_length]; exact k.2
  have h := congrArg (fun l : List (Site L × Site L) => l[k.1]?) (circuitLayerEdges_map_snd L d)
  dsimp only at h
  rw [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem k.2] at h
  exact Option.some.inj h

theorem gateLayer_spec (L d : ℕ) (k : Fin (circuitEdges L d).length) :
    gateLayer L d k < d ∧
    (circuitEdges L d).get k ∈
      matchingEdges L ⟨gateLayer L d k % 4, Nat.mod_lt _ (by decide)⟩ := by
  have hmem : (gateLayer L d k, (circuitEdges L d).get k) ∈ circuitLayerEdges L d := by
    rw [← circuitLayerEdges_get_eq]
    exact List.get_mem _ _
  simp only [circuitLayerEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
  rcases hmem with ⟨t, ht, e, he, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨ht, he⟩

/-- Layers are weakly increasing along `circuitEdges L d`. -/
theorem gateLayer_mono {L d : ℕ} {k₁ k₂ : Fin (circuitEdges L d).length} (h : k₁ ≤ k₂) :
    gateLayer L d k₁ ≤ gateLayer L d k₂ := by
  have hpair : ((circuitLayerEdges L d).map Prod.fst).Pairwise (· ≤ ·) := by
    unfold circuitLayerEdges
    rw [List.map_flatMap]
    have hinner : ∀ t : ℕ, ((matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).map
        (fun e => (t, e))).map Prod.fst =
        List.replicate (matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).length t := fun t => by
      induction matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩ with
      | nil => rfl
      | cons _ _ ih => simp [List.replicate_succ, ih]
    simp_rw [hinner]
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    refine List.pairwise_lt_range.imp fun {t₁ t₂} hlt => ?_
    intro x hx y hy
    rw [List.mem_replicate.mp hx |>.2, List.mem_replicate.mp hy |>.2]
    exact hlt.le
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hlen : ((circuitLayerEdges L d).map Prod.fst).length = (circuitEdges L d).length := by
      rw [List.length_map, circuitLayerEdges_length]
    have hrel := List.pairwise_iff_getElem.mp hpair k₁.1 k₂.1 (by omega) (by omega) hlt
    simpa [gateLayer] using hrel

/-- Two distinct gates in the same layer of `circuitEdges L d` are vertex-disjoint. -/
theorem same_layer_disjoint {L d : ℕ} {k₁ k₂ : Fin (circuitEdges L d).length}
    (hne : k₁ ≠ k₂) (hlay : gateLayer L d k₁ = gateLayer L d k₂) :
    ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
    ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
    ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
    ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2 := by
  have hs1 := (gateLayer_spec L d k₁).2
  have hs2 := (gateLayer_spec L d k₂).2
  rw [← hlay] at hs2
  have hene : (circuitEdges L d).get k₁ ≠ (circuitEdges L d).get k₂ := by
    intro heq
    have hnd := circuitLayerEdges_nodup L d
    have hpair_eq : (circuitLayerEdges L d).get ⟨k₁.1, (circuitLayerEdges_length L d).symm ▸ k₁.2⟩ =
        (circuitLayerEdges L d).get ⟨k₂.1, (circuitLayerEdges_length L d).symm ▸ k₂.2⟩ := by
      rw [circuitLayerEdges_get_eq, circuitLayerEdges_get_eq, hlay, heq]
    have hidx := List.nodup_iff_injective_get.mp hnd hpair_eq
    have hval : k₁.1 = k₂.1 := by simpa using congrArg Fin.val hidx
    exact hne (Fin.ext hval)
  exact matchingEdges_disjoint hs1 hs2 hene

/-- Transitivity of `CausalPath`. -/
theorem causalPath_trans {L d t₁ t₂ t₃ : ℕ} {x₁ x₂ x₃ : Site L}
    (h1 : CausalPath L d t₁ x₁ t₂ x₂) (h2 : CausalPath L d t₂ x₂ t₃ x₃) :
    CausalPath L d t₁ x₁ t₃ x₃ := by
  induction h2 with
  | refl => exact h1
  | stay _ ih => exact CausalPath.stay (ih h1)
  | cross _ he ih => exact CausalPath.cross (ih h1) he

/-- Repeated `stay`: any wire reaches itself at any later time `t₁ ≤ t₂`. -/
theorem causalPath_stay_le {L d t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : Site L) :
    CausalPath L d t₁ x t₂ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact CausalPath.refl t₁ x
  | succ k ih => exact CausalPath.stay ih

/-- **List Commutation Lemma:** if `gs` is a gate list and `P : α → Bool` splits `gs` such that
no gate with `P = true` precedes a touching gate with `P = false`, then applying `gs` equals
applying the `P = false` gates first, followed by the `P = true` gates! -/
theorem applyGateList_commute_partition {V : Type} [DecidableEq V]
    (gs : List (V × V × Gate EdgeSpace)) (P : (V × V × Gate EdgeSpace) → Bool)
    (hclosed : gs.Pairwise fun g₁ g₂ =>
      P g₁ = true → P g₂ = false →
        g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2.1 ∧ g₁.2.1 ≠ g₂.1 ∧ g₁.2.1 ≠ g₂.2.1)
    (ψ : State V) :
    applyGateList gs ψ =
      applyGateList (gs.filter fun g => P g) (applyGateList (gs.filter fun g => !P g) ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.pairwise_cons] at hclosed
    rcases hclosed with ⟨hhead, htail⟩
    have hcomm_one : ∀ (hs : List (V × V × Gate EdgeSpace)) (φ : State V),
        (∀ h ∈ hs, g.1 ≠ h.1 ∧ g.1 ≠ h.2.1 ∧ g.2.1 ≠ h.1 ∧ g.2.1 ≠ h.2.1) →
        applyGateList hs (applyGate (g.1, g.2.1) g.2.2 φ) =
        applyGate (g.1, g.2.1) g.2.2 (applyGateList hs φ) := by
      intro hs
      induction hs with
      | nil => intro _ _; rfl
      | cons h hs' ihs =>
        intro φ hdisj
        have hd := hdisj h List.mem_cons_self
        change applyGateList hs' (applyGate (h.1, h.2.1) h.2.2 (applyGate (g.1, g.2.1) g.2.2 φ)) =
          applyGate (g.1, g.2.1) g.2.2 (applyGateList hs' (applyGate (h.1, h.2.1) h.2.2 φ))
        rw [applyGate_comm hd.1.symm hd.2.2.1.symm hd.2.1.symm hd.2.2.2.symm]
        exact ihs _ (fun h' hh' => hdisj h' (List.mem_cons_of_mem h hh'))
    cases hp : P g
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ih htail (applyGate (g.1, g.2.1) g.2.2 ψ)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      change applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ) =
        applyGateList (gs.filter fun g => P g)
          (applyGate (g.1, g.2.1) g.2.2 (applyGateList (gs.filter fun g => !P g) ψ))
      rw [ih htail (applyGate (g.1, g.2.1) g.2.2 ψ)]
      refine congrArg (applyGateList (gs.filter fun g => P g)) ?_
      refine hcomm_one _ ψ fun h hh => ?_
      have ⟨hmem, hpf⟩ := List.mem_filter.mp hh
      have hpf' : P h = false := by simpa using hpf
      exact hhead h hmem hp hpf'

/-- Index-based partition commutation for `zipGates` on a finite gate list `edges`!
If no index `k₁ < k₂` with `P k₁` and `¬ P k₂` shares a vertex, then applying all gates equals
applying the `¬ P` gates first, followed by the `P` gates. -/
theorem zipGates_commute_partition {V : Type} [DecidableEq V]
    (edges : List (V × V)) (U : Fin edges.length → Gate EdgeSpace)
    (P : Fin edges.length → Bool)
    (hclosed : ∀ k₁ k₂ : Fin edges.length, k₁ < k₂ → P k₁ = true → P k₂ = false →
      (edges.get k₁).1 ≠ (edges.get k₂).1 ∧ (edges.get k₁).1 ≠ (edges.get k₂).2 ∧
      (edges.get k₁).2 ≠ (edges.get k₂).1 ∧ (edges.get k₁).2 ≠ (edges.get k₂).2)
    (ψ : State V) :
    applyGateList (zipGates edges U) ψ =
      applyGateList (((List.finRange edges.length).filter fun k => P k).map fun k =>
          ((edges.get k).1, (edges.get k).2, U k))
        (applyGateList (((List.finRange edges.length).filter fun k => !P k).map fun k =>
          ((edges.get k).1, (edges.get k).2, U k)) ψ) := by
  -- Prove directly by induction on any sublist `ks : List (Fin edges.length)` with `ks.Pairwise (· < ·)`!
  suffices ∀ (ks : List (Fin edges.length)) (hord : ks.Pairwise (· < ·)) (φ : State V),
      applyGateList (ks.map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ =
      applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))
        (applyGateList ((ks.filter fun k => !P k).map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ) by
    have hord : (List.finRange edges.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using hij
    exact this (List.finRange edges.length) hord ψ
  intro ks hord
  induction ks with
  | nil => intro _; rfl
  | cons k ks ih =>
    intro φ
    rw [List.pairwise_cons] at hord
    rcases hord with ⟨hlt, htail⟩
    have hcomm_one : ∀ (js : List (Fin edges.length)) (χ : State V),
        (∀ j ∈ js, (edges.get k).1 ≠ (edges.get j).1 ∧ (edges.get k).1 ≠ (edges.get j).2 ∧
          (edges.get k).2 ≠ (edges.get j).1 ∧ (edges.get k).2 ≠ (edges.get j).2) →
        applyGateList (js.map fun j => ((edges.get j).1, (edges.get j).2, U j))
          (applyGate (edges.get k) (U k) χ) =
        applyGate (edges.get k) (U k)
          (applyGateList (js.map fun j => ((edges.get j).1, (edges.get j).2, U j)) χ) := by
      intro js
      induction js with
      | nil => intro _ _; rfl
      | cons j js' ihj =>
        intro χ hdisj
        have hd := hdisj j List.mem_cons_self
        change applyGateList (js'.map _) (applyGate (edges.get j) (U j) (applyGate (edges.get k) (U k) χ)) =
          applyGate (edges.get k) (U k) (applyGateList (js'.map _) (applyGate (edges.get j) (U j) χ))
        rw [applyGate_comm hd.1.symm hd.2.2.1.symm hd.2.1.symm hd.2.2.2.symm]
        exact ihj _ (fun j' hj' => hdisj j' (List.mem_cons_of_mem j hj'))
    cases hp : P k
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ih htail (applyGate (edges.get k) (U k) φ)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      change applyGateList (ks.map fun k => ((edges.get k).1, (edges.get k).2, U k))
          (applyGate (edges.get k) (U k) φ) =
        applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))
          (applyGate (edges.get k) (U k)
            (applyGateList ((ks.filter fun k => !P k).map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ))
      rw [ih htail (applyGate (edges.get k) (U k) φ)]
      refine congrArg (applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))) ?_
      refine hcomm_one _ φ fun j hj => ?_
      have ⟨hmem, hpf⟩ := List.mem_filter.mp hj
      have hpf' : P j = false := by simpa using hpf
      exact hclosed k j (hlt j hmem) hp hpf'

/-- A single proper 2-qubit gate whose endpoints lie outside `A` preserves the marginal
Born distribution on `A`. -/
theorem applyGate_marginal_outside {V : Type} [DecidableEq V] [Fintype V]
    {e : V × V} (he : e.1 ≠ e.2) {A : Finset V} (h1 : e.1 ∉ A) (h2 : e.2 ∉ A)
    (U : Gate EdgeSpace) (ψ : State V) (y : {v : V // v ∈ A} → Bool) :
    (∑ x ∈ univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ A}, x v.1 = y v),
      bornProb (applyGate e U ψ) x) =
    (∑ x ∈ univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ A}, x v.1 = y v),
      bornProb ψ x) := by
  let Rest := {v : V // v ≠ e.1 ∧ v ≠ e.2}
  let embed (r : Rest → Qubit) (ab : EdgeSpace) : Config V :=
    fun v => if h1' : v = e.1 then ab.1 else if h2' : v = e.2 then ab.2 else r ⟨v, h1', h2'⟩
  let eqv : ((Rest → Qubit) × EdgeSpace) ≃ Config V := {
    toFun := fun p => embed p.1 p.2
    invFun := fun x => (fun v => x v.1, (x e.1, x e.2))
    left_inv := fun ⟨r, a, b⟩ => by
      apply Prod.ext
      · funext v; simp [embed, v.2.1, v.2.2]
      · simp [embed, he.symm]
    right_inv := fun x => by
      funext v
      by_cases hv1 : v = e.1
      · subst hv1; simp [embed]
      · by_cases hv2 : v = e.2
        · subst hv2; simp [embed, hv1]
        · simp [embed, hv1, hv2]
  }
  have hrew : ∀ φ : State V,
      (∑ x ∈ univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ A}, x v.1 = y v),
        bornProb φ x) =
      ∑ r : Rest → Qubit,
        (if ∀ v : {v : V // v ∈ A}, r ⟨v.1, fun h => h1 (h ▸ v.2), fun h => h2 (h ▸ v.2)⟩ =
            boolToQubit (y v) then (1 : ℝ) else 0) *
        ∑ ab : EdgeSpace, ‖φ (embed r ab)‖ ^ 2 := fun φ => by
    rw [Finset.sum_filter]
    have hcomp := Equiv.sum_comp (configBoolEquiv V).symm
      (fun x : V → Bool => if (∀ v : {v : V // v ∈ A}, x v.1 = y v) then bornProb φ x else 0)
    rw [← hcomp, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    apply sum_congr rfl; intro r _
    have hcond : ∀ ab : EdgeSpace,
        (∀ v : {v : V // v ∈ A}, (configBoolEquiv V).symm (embed r ab) v.1 = y v) ↔
        (∀ v : {v : V // v ∈ A}, r ⟨v.1, fun h => h1 (h ▸ v.2), fun h => h2 (h ▸ v.2)⟩ =
          boolToQubit (y v)) := fun ab => by
      constructor <;> intro h v
      · have hv := h v
        have hv1 : v.1 ≠ e.1 := fun h' => h1 (h' ▸ v.2)
        have hv2 : v.1 ≠ e.2 := fun h' => h2 (h' ▸ v.2)
        have hq : qubitToBool (r ⟨v.1, hv1, hv2⟩) = y v := by
          simpa [configBoolEquiv, embed, hv1, hv2] using hv
        rw [← hq]
        match hval : r ⟨v.1, hv1, hv2⟩ with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      · have hv := h v
        have hv1 : v.1 ≠ e.1 := fun h' => h1 (h' ▸ v.2)
        have hv2 : v.1 ≠ e.2 := fun h' => h2 (h' ▸ v.2)
        simp only [configBoolEquiv, Equiv.coe_fn_symm_mk, embed, hv1, hv2, ↓reduceDIte, hv]
        cases y v <;> rfl
    simp only [eqv, Equiv.coe_fn_mk, bornProb, Equiv.apply_symm_apply, hcond]
    by_cases hc : ∀ v : {v : V // v ∈ A}, r ⟨v.1, fun h => h1 (h ▸ v.2), fun h => h2 (h ▸ v.2)⟩ =
        boolToQubit (y v)
    · simp [hc]
    · simp [hc]
  rw [hrew, hrew]
  apply sum_congr rfl; intro r _
  congr 1
  -- On each fiber `r`, `applyGate e U` acts as the unitary matrix `U.val` on `EdgeSpace → ℂ`,
  -- which preserves the Euclidean norm squared!
  let vec : EdgeSpace → ℂ := fun ab => ψ (embed r ab)
  have happ : ∀ ab : EdgeSpace, applyGate e U ψ (embed r ab) = (U.val *ᵥ vec) ab := fun ab => by
    unfold applyGate Matrix.mulVec dotProduct
    have h1' : embed r ab e.1 = ab.1 := by simp [embed]
    have h2' : embed r ab e.2 = ab.2 := by simp [embed, he.symm]
    rw [h1', h2']
    apply sum_congr rfl; intro c _
    congr 1; congr 1
    funext v
    by_cases hv1 : v = e.1
    · subst hv1; simp [embed]
    · by_cases hv2 : v = e.2
      · subst hv2; simp [embed, hv1]
      · simp [embed, hv1, hv2]
  simp_rw [happ]
  have hunit : ∑ ab : EdgeSpace, ‖(U.val *ᵥ vec) ab‖ ^ 2 = ∑ ab : EdgeSpace, ‖vec ab‖ ^ 2 := by
    have hstar : star U.val * U.val = 1 := unitary.coe_star_mul_self U
    have h1 : (∑ ab : EdgeSpace, star ((U.val *ᵥ vec) ab) * (U.val *ᵥ vec) ab) =
        ∑ ab : EdgeSpace, star (vec ab) * vec ab := by
      have hl : (∑ ab : EdgeSpace, star ((U.val *ᵥ vec) ab) * (U.val *ᵥ vec) ab) =
          ∑ c : EdgeSpace, ∑ c' : EdgeSpace, star (vec c) * ((star U.val * U.val) c c') * vec c' := by
        simp only [Matrix.mulVec, dotProduct, star_sum, StarMul.star_mul, Finset.sum_mul,
          Finset.mul_sum, Matrix.mul_apply, Matrix.star_apply]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro c _
        apply sum_congr rfl; intro c' _
        apply sum_congr rfl; intro ab _
        ring
      rw [hl, hstar]
      apply sum_congr rfl; intro c _
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [Matrix.one_apply, Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum] at hre
    have ht : ∀ f : EdgeSpace → ℂ, ∀ ab, (star (f ab) * f ab).re = ‖f ab‖ ^ 2 := fun f ab => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [ht] using hre
  exact hunit

/-- Any list of proper 2-qubit gates touching no wire in `A` preserves the marginal Born
distribution on `A`. -/
theorem applyGateList_marginal_outside {V : Type} [DecidableEq V] [Fintype V]
    (gs : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gs, g.1 ≠ g.2.1)
    {A : Finset V} (hout : ∀ g ∈ gs, g.1 ∉ A ∧ g.2.1 ∉ A)
    (ψ : State V) (y : {v : V // v ∈ A} → Bool) :
    (∑ x ∈ univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ A}, x v.1 = y v),
      bornProb (applyGateList gs ψ) x) =
    (∑ x ∈ univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ A}, x v.1 = y v),
      bornProb ψ x) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change (∑ x ∈ _, bornProb (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ)) x) = _
    rw [ih (fun g' hg' => hprop g' (List.mem_cons_of_mem g hg'))
      (fun g' hg' => hout g' (List.mem_cons_of_mem g hg'))]
    have hg := hout g List.mem_cons_self
    exact applyGate_marginal_outside (hprop g List.mem_cons_self) hg.1 hg.2 g.2.2 ψ y

/-- Any list of proper 2-qubit gates touching no wire in `S` preserves `⟨ψ | Z_S | ψ⟩`. -/
theorem applyGateList_expectZ_outside {V : Type} [DecidableEq V] [Fintype V]
    (gs : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gs, g.1 ≠ g.2.1)
    {S : Finset V} (hout : ∀ g ∈ gs, g.1 ∉ S ∧ g.2.1 ∉ S) (ψ : State V) :
    (innerState (applyGateList gs ψ) (applyZ S (applyGateList gs ψ))).re =
      (innerState ψ (applyZ S ψ)).re := by
  rw [← walsh_bornProb_eq_expectZ, ← walsh_bornProb_eq_expectZ]
  unfold walsh
  have hfib : ∀ φ : State V,
      (∑ x : V → Bool, bornProb φ x * character x S) =
      ∑ y : {v : V // v ∈ S} → Bool,
        (∏ v : {v : V // v ∈ S}, signBit (y v)) *
        ∑ x ∈ univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ S}, x v.1 = y v),
          bornProb φ x := fun φ => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun (x : V → Bool) (v : {v : V // v ∈ S}) => x v.1)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    have hfilt : univ.filter (fun x : V → Bool => (fun v : {v : V // v ∈ S} => x v.1) = y) =
        univ.filter (fun x : V → Bool => ∀ v : {v : V // v ∈ S}, x v.1 = y v) := by
      ext x; simp [funext_iff]
    rw [hfilt]
    apply sum_congr rfl; intro x hx
    have hxy := (mem_filter.mp hx).2
    have hch : character x S = ∏ v : {v : V // v ∈ S}, signBit (y v) := by
      unfold character
      rw [← Finset.prod_attach S (fun v => signBit (x v))]
      refine Finset.prod_bij (fun v _ => v) (fun _ _ => mem_univ _) (fun _ _ _ _ h => h)
        (fun v _ => ⟨v, mem_attach _ _, rfl⟩) (fun v _ => by rw [hxy v])
    rw [hch, mul_comm]
  rw [hfib, hfib]
  apply sum_congr rfl; intro y _
  rw [applyGateList_marginal_outside gs hprop hout ψ y]

/-- Applying a 2-qubit gate with both endpoints outside `E` commutes with projecting
a state vector onto a computational basis assignment `z_E : {v // v ∈ E} → Bool`! -/
def projectState {V : Type} [DecidableEq V] (E : Finset V) (z : {v : V // v ∈ E} → Bool)
    (ψ : State V) : State V :=
  fun x => if ∀ v : {v : V // v ∈ E}, x v.1 = boolToQubit (z v) then ψ x else 0

theorem applyGate_projectState_comm {V : Type} [DecidableEq V]
    {e : V × V} {E : Finset V} (h1 : e.1 ∉ E) (h2 : e.2 ∉ E)
    (U : Gate EdgeSpace) (z : {v : V // v ∈ E} → Bool) (ψ : State V) :
    applyGate e U (projectState E z ψ) = projectState E z (applyGate e U ψ) := by
  funext x
  unfold applyGate projectState
  have hcond : ∀ a : EdgeSpace,
      (∀ v : {v : V // v ∈ E},
        Function.update (Function.update x e.2 a.2) e.1 a.1 v.1 = boolToQubit (z v)) ↔
      (∀ v : {v : V // v ∈ E}, x v.1 = boolToQubit (z v)) := fun a => by
    constructor <;> intro h v
    · have hv1 : v.1 ≠ e.1 := fun h' => h1 (h' ▸ v.2)
      have hv2 : v.1 ≠ e.2 := fun h' => h2 (h' ▸ v.2)
      simpa [hv1, hv2] using h v
    · have hv1 : v.1 ≠ e.1 := fun h' => h1 (h' ▸ v.2)
      have hv2 : v.1 ≠ e.2 := fun h' => h2 (h' ▸ v.2)
      simpa [hv1, hv2] using h v
  simp_rw [hcond]
  split_ifs
  · rfl
  · simp

theorem applyGateList_projectState_comm {V : Type} [DecidableEq V]
    (gs : List (V × V × Gate EdgeSpace))
    {E : Finset V} (hout : ∀ g ∈ gs, g.1 ∉ E ∧ g.2.1 ∉ E)
    (z : {v : V // v ∈ E} → Bool) (ψ : State V) :
    applyGateList gs (projectState E z ψ) = projectState E z (applyGateList gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applyGateList gs (applyGate (g.1, g.2.1) g.2.2 (projectState E z ψ)) =
      projectState E z (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ))
    have hg := hout g List.mem_cons_self
    rw [applyGate_projectState_comm hg.1 hg.2,
      ih (fun g' hg' => hout g' (List.mem_cons_of_mem g hg'))]

theorem applyGate_smul {V : Type} [DecidableEq V] (e : V × V) (U : Gate EdgeSpace)
    (c : ℂ) (ψ : State V) :
    applyGate e U (fun x => c * ψ x) = fun x => c * applyGate e U ψ x := by
  funext x; unfold applyGate; rw [Finset.mul_sum]
  apply sum_congr rfl; intro a _; ring

theorem applyGateList_smul {V : Type} [DecidableEq V] (gs : List (V × V × Gate EdgeSpace))
    (c : ℂ) (ψ : State V) :
    applyGateList gs (fun x => c * ψ x) = fun x => c * applyGateList gs ψ x := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applyGateList gs (applyGate (g.1, g.2.1) g.2.2 (fun x => c * ψ x)) = _
    rw [applyGate_smul, ih]
    rfl

/-! ## 3. Concrete Multi-Rectangle Terminal Disintegration (SM Eq. S10) -/

/-- Marginal Born distribution of `circuitBorn L d U` on a measured site subset `M_sites`. -/
def marginalDist (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (y : {x : Site L // x ∈ M_sites} → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ M_sites}, x v.1 = y v),
    circuitBorn L d U x

theorem marginalDist_nonneg (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (y : {x : Site L // x ∈ M_sites} → Bool) :
    0 ≤ marginalDist L d M_sites U y :=
  sum_nonneg fun x _ => circuitBorn_nonneg L d U x

theorem marginalDist_sum (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    ∑ y : {x : Site L // x ∈ M_sites} → Bool, marginalDist L d M_sites U y = 1 := by
  unfold marginalDist
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Site L → Bool)))
    (t := (univ : Finset ({x : Site L // x ∈ M_sites} → Bool)))
    (g := fun (x : Site L → Bool) (v : {x : Site L // x ∈ M_sites}) => x v.1)
    (fun _ _ => mem_univ _) (circuitBorn L d U)
  have hfilt : ∀ y : {x : Site L // x ∈ M_sites} → Bool,
      univ.filter (fun x : Site L → Bool => (fun v : {x : Site L // x ∈ M_sites} => x v.1) = y) =
      univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ M_sites}, x v.1 = y v) := fun y => by
    ext x; simp [funext_iff]
  simp_rw [hfilt] at hfib
  rw [hfib, circuitBorn_sum]

theorem walsh_marginalDist (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (S : Finset {x : Site L // x ∈ M_sites}) :
    walsh (marginalDist L d M_sites U) S = walsh (circuitBorn L d U) (S.image Subtype.val) := by
  unfold walsh marginalDist
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Site L → Bool)))
    (t := (univ : Finset ({x : Site L // x ∈ M_sites} → Bool)))
    (g := fun (x : Site L → Bool) (v : {x : Site L // x ∈ M_sites}) => x v.1)
    (fun _ _ => mem_univ _)
    (fun x => circuitBorn L d U x * character x (S.image Subtype.val))
  rw [← hfib]
  apply sum_congr rfl; intro y _
  have hfilt : univ.filter (fun x : Site L → Bool => (fun v : {x : Site L // x ∈ M_sites} => x v.1) = y) =
      univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ M_sites}, x v.1 = y v) := by
    ext x; simp [funext_iff]
  rw [hfilt, Finset.sum_mul]
  apply sum_congr rfl; intro x hx
  have hxy := (mem_filter.mp hx).2
  congr 1
  unfold character
  rw [Finset.prod_image (fun a _ b _ hab => Subtype.ext hab)]
  exact prod_congr rfl fun v _ => by rw [hxy v]

theorem continuous_marginalDist (L d : ℕ) (M_sites : Finset (Site L))
    (y : {x : Site L // x ∈ M_sites} → Bool) :
    Continuous (fun U : Fin (circuitEdges L d).length → Gate EdgeSpace =>
      marginalDist L d M_sites U y) :=
  continuous_finset_sum _ fun x _ => continuous_circuitBorn L d x

/-- Product probability measure `ν_M = circuitHaar × unifBool` on `(U, z)` for measured sites `M_sites`. -/
def circuitFlipMeasure (L d : ℕ) (M_sites : Finset (Site L)) :
    Measure ((Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) :=
  (circuitHaar (Fin (circuitEdges L d).length)).prod (unifBool {x : Site L // x ∈ M_sites})

instance instIsProbabilityMeasureCircuitFlip (L d : ℕ) (M_sites : Finset (Site L)) :
    IsProbabilityMeasure (circuitFlipMeasure L d M_sites) := by
  unfold circuitFlipMeasure; infer_instance

/-- Signed Walsh table on `M_sites` for `(U, z)`. -/
def circuitSignedWalsh (L d : ℕ) (M_sites : Finset (Site L))
    (u : (Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool))
    (S : Finset {x : Site L // x ∈ M_sites}) : ℝ :=
  signedWalsh (marginalDist L d M_sites u.1) u.2 S

theorem circuitSignedWalsh_stat (L d : ℕ) (M_sites : Finset (Site L))
    (S : Finset {x : Site L // x ∈ M_sites}) :
    Statistic (fun u => circuitSignedWalsh L d M_sites u S) := by
  refine ⟨?_, 1, fun ⟨U, z⟩ => ?_⟩
  · refine measurable_prod_finite_right fun z => ?_
    have hc : Continuous (fun U => signedWalsh (marginalDist L d M_sites U) z S) :=
      (continuous_finset_sum _ fun y _ =>
        (continuous_marginalDist L d M_sites y).mul continuous_const).mul continuous_const
    exact hc.measurable
  · unfold circuitSignedWalsh signedWalsh walsh
    have hch : ∀ y, |character y S| = 1 := fun y => by
      unfold character
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun v _ => by cases y v <;> simp [signBit]
    rw [abs_mul, hch z, mul_one]
    calc |∑ y, marginalDist L d M_sites U y * character y S|
        ≤ ∑ y, |marginalDist L d M_sites U y * character y S| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, marginalDist L d M_sites U y := sum_congr rfl fun y _ => by
          rw [abs_mul, abs_of_nonneg (marginalDist_nonneg L d M_sites U y), hch y, mul_one]
      _ = 1 := marginalDist_sum L d M_sites U

theorem circuitSignedWalsh_flipLaw (L d : ℕ) (M_sites : Finset (Site L)) :
    FlipLaw (circuitFlipMeasure L d M_sites) (circuitSignedWalsh L d M_sites) := by
  refine ⟨circuitSignedWalsh_stat L d M_sites, fun i => ?_⟩
  refine ⟨fun p => (p.1, invertBit p.2 i),
    (MeasurePreserving.id _).prod (measurePreserving_invertBit i), fun ⟨U, z⟩ S => ?_⟩
  unfold circuitSignedWalsh signedWalsh
  rw [character_flip, mul_assoc]

theorem circuitSignedWalsh_avgNorm_eq_one (L d : ℕ) (M_sites : Finset (Site L)) :
    avgNorm (circuitFlipMeasure L d M_sites) (circuitSignedWalsh L d M_sites) = 1 := by
  unfold avgNorm circuitFlipMeasure
  have hint : Integrable (fun u => |series (circuitSignedWalsh L d M_sites) u|)
      ((circuitHaar _).prod (unifBool _)) :=
    (stat_int (flip_stat (circuitSignedWalsh_flipLaw L d M_sites))).abs
  rw [integral_prod _ hint]
  have hinner : ∀ U, (∫ z, |series (circuitSignedWalsh L d M_sites) (U, z)| ∂unifBool _) = 1 := fun U => by
    rw [integral_unifBool]
    have hterm : ∀ z, |series (circuitSignedWalsh L d M_sites) (U, z)| =
        (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} * marginalDist L d M_sites U z := fun z => by
      change |∑ S, signedWalsh (marginalDist L d M_sites U) z S| = _
      rw [walsh_invert, abs_of_nonneg (mul_nonneg (by positivity) (marginalDist_nonneg L d M_sites U z))]
    rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum, marginalDist_sum, mul_one]
    have hpos : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} ≠ 0 := by positivity
    field_simp [hpos]
  simp_rw [hinner]
  simp

private lemma unifBool_cellEntries_mass_eq_one {I : Type} [DecidableEq I] [Fintype I]
    (p : (I → Bool) → ℝ) (hsum : ∑ z : I → Bool, p z = 1) (i₀ j₀ : I) :
    (∫ z : I → Bool,
      mass (entry p z) (entry p (invertBit z j₀)) (entry p (invertBit z i₀))
        (entry p (invertBit (invertBit z i₀) j₀)) ∂unifBool I) = 1 := by
  rw [integral_unifBool]
  let inv (k : I) : Equiv.Perm (I → Bool) := {
    toFun := fun z => invertBit z k
    invFun := fun z => invertBit z k
    left_inv := fun z => by funext v; by_cases h : v = k <;> simp [invertBit, h]
    right_inv := fun z => by funext v; by_cases h : v = k <;> simp [invertBit, h]
  }
  have hsum_eq : ∀ g : Equiv.Perm (I → Bool), (∑ z : I → Bool, p (g z)) = 1 := fun g => by
    rw [Equiv.sum_comp g p, hsum]
  have hsum4 : (∑ z : I → Bool,
      mass (entry p z) (entry p (invertBit z j₀)) (entry p (invertBit z i₀))
        (entry p (invertBit (invertBit z i₀) j₀))) = (2 : ℝ) ^ Fintype.card I := by
    unfold mass entry
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have h1 : ∑ z : I → Bool, p z = 1 := hsum
    have h2 : ∑ z : I → Bool, p (invertBit z j₀) = 1 := hsum_eq (inv j₀)
    have h3 : ∑ z : I → Bool, p (invertBit z i₀) = 1 := hsum_eq (inv i₀)
    have h4 : ∑ z : I → Bool, p (invertBit (invertBit z i₀) j₀) = 1 := hsum_eq ((inv i₀).trans (inv j₀))
    rw [h1, h2, h3, h4]; ring
  rw [hsum4]
  have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp [hpos]

private lemma cellEntries_mass_abs_le {I : Type} [DecidableEq I] [Fintype I]
    (p : (I → Bool) → ℝ) (hnn : ∀ y, 0 ≤ p y) (hle1 : ∀ y, p y ≤ 1) (i₀ j₀ : I) (z : I → Bool) :
    |mass (entry p z) (entry p (invertBit z j₀)) (entry p (invertBit z i₀))
      (entry p (invertBit (invertBit z i₀) j₀))| ≤ (2 : ℝ) ^ Fintype.card I := by
  unfold mass entry
  set c : ℝ := (2 : ℝ) ^ Fintype.card I
  have hc : 0 ≤ c := by positivity
  have h0 : 0 ≤ c * p z / 4 + c * p (invertBit z j₀) / 4 + c * p (invertBit z i₀) / 4 +
      c * p (invertBit (invertBit z i₀) j₀) / 4 := by
    have := hnn z; have := hnn (invertBit z j₀); have := hnn (invertBit z i₀)
    have := hnn (invertBit (invertBit z i₀) j₀); positivity
  rw [abs_of_nonneg h0]
  have h1 := hle1 z; have h2 := hle1 (invertBit z j₀)
  have h3 := hle1 (invertBit z i₀); have h4 := hle1 (invertBit (invertBit z i₀) j₀)
  calc c * p z / 4 + c * p (invertBit z j₀) / 4 + c * p (invertBit z i₀) / 4 +
        c * p (invertBit (invertBit z i₀) j₀) / 4
      ≤ c * 1 / 4 + c * 1 / 4 + c * 1 / 4 + c * 1 / 4 := by gcongr
    _ = c := by ring

theorem circuitFlip_cellEntries_mass_eq_one (L d : ℕ) (M_sites : Finset (Site L))
    (i₀ j₀ : {x : Site L // x ∈ M_sites}) :
    Integrable (cellEntries (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ mass)
      (circuitFlipMeasure L d M_sites) ∧
    (∫ u, cellEntries (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ mass u
      ∂circuitFlipMeasure L d M_sites) = 1 := by
  have hmeas : Measurable (cellEntries (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ mass) := by
    refine measurable_prod_finite_right fun z => ?_
    unfold cellEntries mass entry
    have hc : ∀ y, Continuous (fun U => (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} *
        marginalDist L d M_sites U y / 4) := fun y =>
      (continuous_const.mul (continuous_marginalDist L d M_sites y)).div_const 4
    exact (((hc z).add (hc (invertBit z j₀))).add (hc (invertBit z i₀))).add
      (hc (invertBit (invertBit z i₀) j₀)) |>.measurable
  have hbd : ∀ u, |cellEntries (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ mass u| ≤
      (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} := fun ⟨U, z⟩ =>
    cellEntries_mass_abs_le (marginalDist L d M_sites U) (marginalDist_nonneg L d M_sites U)
      (fun y => by
        rw [← marginalDist_sum L d M_sites U]
        exact single_le_sum (fun y' _ => marginalDist_nonneg L d M_sites U y') (mem_univ y))
      i₀ j₀ z
  have hint : Integrable (cellEntries (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ mass)
      (circuitFlipMeasure L d M_sites) :=
    integrable_of_bounded_measurable hmeas hbd
  refine ⟨hint, ?_⟩
  rw [circuitFlipMeasure, integral_prod _ hint]
  have hinner : ∀ U, (∫ z, cellEntries (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ mass (U, z)
      ∂unifBool {x : Site L // x ∈ M_sites}) = 1 := fun U =>
    unifBool_cellEntries_mass_eq_one (marginalDist L d M_sites U) (marginalDist_sum L d M_sites U) i₀ j₀
  simp_rw [hinner]
  simp

/-- Helper: index-based partition commutation on ANY strictly increasing sublist `ks` of `Fin edges.length`. -/
private lemma finSublist_commute_partition {V : Type} [DecidableEq V]
    (edges : List (V × V)) (U : Fin edges.length → Gate EdgeSpace)
    (P : Fin edges.length → Bool)
    (ks : List (Fin edges.length)) (hord : ks.Pairwise (· < ·))
    (hclosed : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ < k₂ → P k₁ = true → P k₂ = false →
      (edges.get k₁).1 ≠ (edges.get k₂).1 ∧ (edges.get k₁).1 ≠ (edges.get k₂).2 ∧
      (edges.get k₁).2 ≠ (edges.get k₂).1 ∧ (edges.get k₁).2 ≠ (edges.get k₂).2)
    (φ : State V) :
    applyGateList (ks.map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ =
      applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))
        (applyGateList ((ks.filter fun k => !P k).map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ) := by
  induction ks generalizing φ with
  | nil => rfl
  | cons k ks ih =>
    rw [List.pairwise_cons] at hord
    rcases hord with ⟨hlt, htail⟩
    have hclosed_tail : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ < k₂ → P k₁ = true → P k₂ = false →
        (edges.get k₁).1 ≠ (edges.get k₂).1 ∧ (edges.get k₁).1 ≠ (edges.get k₂).2 ∧
        (edges.get k₁).2 ≠ (edges.get k₂).1 ∧ (edges.get k₁).2 ≠ (edges.get k₂).2 :=
      fun k₁ h1 k₂ h2 => hclosed k₁ (List.mem_cons_of_mem k h1) k₂ (List.mem_cons_of_mem k h2)
    have hcomm_one : ∀ (js : List (Fin edges.length)) (χ : State V),
        (∀ j ∈ js, (edges.get k).1 ≠ (edges.get j).1 ∧ (edges.get k).1 ≠ (edges.get j).2 ∧
          (edges.get k).2 ≠ (edges.get j).1 ∧ (edges.get k).2 ≠ (edges.get j).2) →
        applyGateList (js.map fun j => ((edges.get j).1, (edges.get j).2, U j))
          (applyGate (edges.get k) (U k) χ) =
        applyGate (edges.get k) (U k)
          (applyGateList (js.map fun j => ((edges.get j).1, (edges.get j).2, U j)) χ) := by
      intro js
      induction js with
      | nil => intro _ _; rfl
      | cons j js' ihj =>
        intro χ hdisj
        have hd := hdisj j List.mem_cons_self
        change applyGateList (js'.map _) (applyGate (edges.get j) (U j) (applyGate (edges.get k) (U k) χ)) =
          applyGate (edges.get k) (U k) (applyGateList (js'.map _) (applyGate (edges.get j) (U j) χ))
        rw [applyGate_comm hd.1.symm hd.2.2.1.symm hd.2.1.symm hd.2.2.2.symm]
        exact ihj _ (fun j' hj' => hdisj j' (List.mem_cons_of_mem j hj'))
    cases hp : P k
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ih htail hclosed_tail (applyGate (edges.get k) (U k) φ)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      change applyGateList (ks.map fun k => ((edges.get k).1, (edges.get k).2, U k))
          (applyGate (edges.get k) (U k) φ) =
        applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))
          (applyGate (edges.get k) (U k)
            (applyGateList ((ks.filter fun k => !P k).map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ))
      rw [ih htail hclosed_tail (applyGate (edges.get k) (U k) φ)]
      refine congrArg (applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))) ?_
      refine hcomm_one _ φ fun j hj => ?_
      have ⟨hmem, hpf⟩ := List.mem_filter.mp hj
      have hpf' : P j = false := by simpa using hpf
      exact hclosed k List.mem_cons_self j (List.mem_cons_of_mem k hmem) (hlt j hmem) hp hpf'

/-- Helper: `|⟨φ | Z_T | φ⟩.re| ≤ 1` for every unit state `φ`. -/
private lemma innerState_applyZ_abs_le_one {V : Type} [DecidableEq V] [Fintype V]
    (φ : State V) (hφ : normSqState φ = 1) (T : Finset V) :
    |(innerState φ (applyZ T φ)).re| ≤ 1 := by
  rw [← walsh_bornProb_eq_expectZ]
  unfold walsh
  calc |∑ x, bornProb φ x * character x T|
      ≤ ∑ x, |bornProb φ x * character x T| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, bornProb φ x := sum_congr rfl fun x _ => by
        have hc : |character x T| = 1 := by
          unfold character; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun v _ => by cases x v <;> simp [signBit]
        rw [abs_mul, abs_of_nonneg (bornProb_nonneg _ _), hc, mul_one]
    _ = 1 := bornProb_sum _ hφ

/-- Helper: measurability of a single matrix entry `(U k).val a b`. -/
private lemma measurable_gateEntry {ι : Type} [Fintype ι] (k : ι) (a b : EdgeSpace) :
    Measurable (fun U : ι → Gate EdgeSpace => (U k).val a b) := by
  have hc : Continuous (fun U : ι → Gate EdgeSpace => (U k).val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp
      (continuous_subtype_val.comp (continuous_apply k)))
  exact hc.measurable

/-- Helper: applying a filtered sublist of `circuitEdges L d` using a gate tuple on `S`. -/
private def applySub (L d : ℕ) (S : Finset (Fin (circuitEdges L d).length))
    (U_S : ↥S → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
  applyGateList (((List.finRange (circuitEdges L d).length).filter fun k => k ∈ S).attach.map fun k =>
    let e := (circuitEdges L d).get k.1
    (e.1, e.2, U_S ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ

private lemma applySub_restrict (L d : ℕ) (S : Finset (Fin (circuitEdges L d).length))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (ψ : State (Site L)) :
    applySub L d S (fun k => U k.1) ψ =
    applyGateList (((List.finRange (circuitEdges L d).length).filter fun k => k ∈ S).map fun k =>
      ((circuitEdges L d).get k |>.1, (circuitEdges L d).get k |>.2, U k)) ψ := by
  unfold applySub
  refine congrArg (fun l => applyGateList l ψ) ?_
  refine List.ext_getElem (by simp only [List.length_map, List.length_attach]) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_attach]

private lemma applySub_normSq (L d : ℕ) (S : Finset (Fin (circuitEdges L d).length))
    (U_S : ↥S → Gate EdgeSpace) (ψ : State (Site L)) (hψ : normSqState ψ = 1) :
    normSqState (applySub L d S U_S ψ) = 1 := by
  unfold applySub
  rw [applyGateList_normSq _ _ ψ, hψ]
  intro g hg
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
  rcases hg with ⟨k, _, rfl⟩
  exact (circuitEdges_proper (List.get_mem _ k)).1

private lemma continuous_applySub (L d : ℕ) (S : Finset (Fin (circuitEdges L d).length))
    (ψ : State (Site L)) (x : Config (Site L)) :
    Continuous (fun U_S : ↥S → Gate EdgeSpace => applySub L d S U_S ψ x) := by
  suffices ∀ (ks : List ↥S) (x : Config (Site L)),
      Continuous (fun U_S : ↥S → Gate EdgeSpace =>
        applyGateList (ks.map fun k => ((circuitEdges L d).get k.1 |>.1,
          (circuitEdges L d).get k.1 |>.2, U_S k)) ψ x) by
    have h := this (((List.finRange (circuitEdges L d).length).filter fun k => k ∈ S).attach.map
      fun k => ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩) x
    simpa only [applySub, List.map_map, Function.comp_def] using h
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro x; simpa [applyGateList] using continuous_const
  | append_singleton ks k ih =>
    intro x
    have hfold : ∀ U_S : ↥S → Gate EdgeSpace,
        applyGateList ((ks ++ [k]).map fun j => ((circuitEdges L d).get j.1 |>.1,
          (circuitEdges L d).get j.1 |>.2, U_S j)) ψ x =
        applyGate ((circuitEdges L d).get k.1) (U_S k)
          (applyGateList (ks.map fun j => ((circuitEdges L d).get j.1 |>.1,
            (circuitEdges L d).get j.1 |>.2, U_S j)) ψ) x := fun U_S => by
      simp [applyGateList, List.map_append, List.foldl_append]
    simp_rw [hfold]
    exact continuous_applyGate _ (continuous_apply k) ih x

private lemma measurable_applySub_comp {Ω : Type} [MeasurableSpace Ω] (L d : ℕ)
    (S : Finset (Fin (circuitEdges L d).length))
    (U_f : Ω → ↥S → Gate EdgeSpace) (hU : Measurable U_f)
    (ψ_f : Ω → State (Site L)) (hψ : ∀ x, Measurable (fun ω => ψ_f ω x))
    (x : Config (Site L)) :
    Measurable (fun ω => applySub L d S (U_f ω) (ψ_f ω) x) := by
  suffices ∀ (ks : List ↥S) (x : Config (Site L)),
      Measurable (fun ω =>
        applyGateList (ks.map fun k => ((circuitEdges L d).get k.1 |>.1,
          (circuitEdges L d).get k.1 |>.2, U_f ω k)) (ψ_f ω) x) by
    have h := this (((List.finRange (circuitEdges L d).length).filter fun k => k ∈ S).attach.map
      fun k => ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩) x
    simpa only [applySub, List.map_map, Function.comp_def] using h
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro x; exact hψ x
  | append_singleton ks k ih =>
    intro x
    have hfold : ∀ ω,
        applyGateList ((ks ++ [k]).map fun j => ((circuitEdges L d).get j.1 |>.1,
          (circuitEdges L d).get j.1 |>.2, U_f ω j)) (ψ_f ω) x =
        applyGate ((circuitEdges L d).get k.1) (U_f ω k)
          (applyGateList (ks.map fun j => ((circuitEdges L d).get j.1 |>.1,
            (circuitEdges L d).get j.1 |>.2, U_f ω j)) (ψ_f ω)) x := fun ω => by
      simp [applyGateList, List.map_append, List.foldl_append]
    simp_rw [hfold]
    unfold applyGate
    refine Finset.measurable_sum _ fun a _ => ?_
    exact ((measurable_gateEntry k _ a).comp hU).mul (ih _)

private lemma abs_sum_expectZ_char_le {L : ℕ} {A_kept : Finset (Site L)}
    (keep : Finset {x : Site L // x ∈ A_kept} → Prop) [DecidablePred keep]
    (φ : State (Site L)) (hφ : normSqState φ = 1) (z_in : {x : Site L // x ∈ A_kept} → Bool) :
    |∑ S ∈ univ.filter keep,
      (innerState φ (applyZ (S.image Subtype.val) φ)).re * character z_in S| ≤
    (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by
  calc |∑ S ∈ univ.filter keep, _|
      ≤ ∑ S ∈ univ.filter keep,
          |(innerState φ (applyZ (S.image Subtype.val) φ)).re * character z_in S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ univ.filter keep, (1 : ℝ) := sum_le_sum fun S _ => by
        rw [abs_mul]
        have hch : |character z_in S| = 1 := by
          unfold character; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun v _ => by cases z_in v <;> simp [signBit]
        rw [hch, mul_one]
        exact innerState_applyZ_abs_le_one φ hφ (S.image Subtype.val)
    _ ≤ (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        have hle := card_le_univ (univ.filter keep)
        rw [Fintype.card_finset] at hle; exact_mod_cast hle

private lemma integral_unifBool_le_const {I : Type} [DecidableEq I] [Fintype I]
    {f : (I → Bool) → ℝ} {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    |∫ z, f z ∂unifBool I| ≤ C := by
  rw [integral_unifBool, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (2 : ℝ) ^ Fintype.card I) * |∑ z, f z|
      ≤ (1 / (2 : ℝ) ^ Fintype.card I) * ∑ z, |f z| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ Fintype.card I) * ∑ _z : I → Bool, C :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hf z) (by positivity)
    _ = C := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
        have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
        field_simp [hpos]

private lemma boolToQubit_eq_iff (b₁ b₂ : Bool) : boolToQubit b₁ = boolToQubit b₂ ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> decide

private lemma innerState_applyZ_smul_real {V : Type} [DecidableEq V] [Fintype V]
    (c : ℝ) (φ : State V) (S : Finset V) :
    (innerState (fun x => (c : ℂ) * φ x) (applyZ S (fun x => (c : ℂ) * φ x))).re =
    (c * c) * (innerState φ (applyZ S φ)).re := by
  unfold innerState applyZ
  simp only [Complex.re_sum, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro x _
  set s : ℂ := ((∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ)
  have hre : (starRingEnd ℂ) (φ x) * (c : ℂ) * (s * ((c : ℂ) * φ x)) =
      ((c * c : ℝ) : ℂ) * ((starRingEnd ℂ) (φ x) * (s * φ x)) := by push_cast; ring
  rw [hre, Complex.re_ofReal_mul]

private lemma measurable_innerState_applyZ_applySub {Ω : Type} [MeasurableSpace Ω] (L d : ℕ)
    (S : Finset (Fin (circuitEdges L d).length)) (T : Finset (Site L))
    (U_f : Ω → ↥S → Gate EdgeSpace) (hU : Measurable U_f)
    (ψ_f : Ω → State (Site L)) (hψ : ∀ x, Measurable (fun ω => ψ_f ω x)) :
    Measurable (fun ω => (innerState (applySub L d S (U_f ω) (ψ_f ω))
      (applyZ T (applySub L d S (U_f ω) (ψ_f ω)))).re) := by
  have hst : ∀ x, Measurable (fun ω => applySub L d S (U_f ω) (ψ_f ω) x) :=
    measurable_applySub_comp L d S U_f hU ψ_f hψ
  unfold innerState applyZ
  exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
    (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))

private def tdGAll {L d r : ℕ} (V_rect A_star : Fin r → Finset (Site L)) :
    Finset (Fin (circuitEdges L d).length) :=
  univ.filter fun k => ∃ i : Fin r,
    inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
      (gateLayer L d k) ((circuitEdges L d).get k)

private def tdReaches {L d : ℕ} (S : Finset (Site L)) (k : Fin (circuitEdges L d).length) : Prop :=
  ∃ a ∈ S, CausalPath L d (gateLayer L d k + 1) ((circuitEdges L d).get k).1 d a ∨
           CausalPath L d (gateLayer L d k + 1) ((circuitEdges L d).get k).2 d a

private def tdKAll {L d r : ℕ} (M_sites : Finset (Site L)) (V_rect A_star : Fin r → Finset (Site L)) :
    Finset (Fin (circuitEdges L d).length) :=
  univ.filter fun k => tdReaches (((univ.biUnion A_star) ∩ M_sites) ∪ (M_sites \ univ.biUnion V_rect)) k

private def tdGTerm {L d r : ℕ} (M_sites : Finset (Site L)) (V_rect A_star : Fin r → Finset (Site L)) :
    Finset (Fin (circuitEdges L d).length) :=
  (tdGAll (d := d) V_rect A_star).filter fun k => tdReaches ((univ.biUnion A_star) ∩ M_sites) k

private def tdKExt {L d r : ℕ} (M_sites : Finset (Site L)) (V_rect A_star : Fin r → Finset (Site L)) :
    Finset (Fin (circuitEdges L d).length) :=
  tdKAll (d := d) M_sites V_rect A_star \ tdGTerm (d := d) M_sites V_rect A_star

private def tdPhiExt {L d r : ℕ} (M_sites : Finset (Site L)) (V_rect A_star : Fin r → Finset (Site L))
    (U_ext : ↥(tdKExt (d := d) M_sites V_rect A_star) → Gate EdgeSpace) : State (Site L) :=
  applySub L d (tdKExt (d := d) M_sites V_rect A_star) U_ext (ketZero (Site L))

private def tdPExt {L d r : ℕ} (M_sites : Finset (Site L)) (V_rect A_star : Fin r → Finset (Site L))
    (U_ext : ↥(tdKExt (d := d) M_sites V_rect A_star) → Gate EdgeSpace)
    (z_ext : {x : Site L // x ∈ M_sites \ univ.biUnion V_rect} → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Site L → Bool =>
    ∀ v : {x : Site L // x ∈ M_sites \ univ.biUnion V_rect}, x v.1 = z_ext v),
    bornProb (tdPhiExt (d := d) M_sites V_rect A_star U_ext) x

private def tdPsiCond {L d r : ℕ} (M_sites : Finset (Site L)) (V_rect A_star : Fin r → Finset (Site L))
    (ξ : (↥(tdKExt (d := d) M_sites V_rect A_star) → Gate EdgeSpace) ×
      ({x : Site L // x ∈ M_sites \ univ.biUnion V_rect} → Bool)) : State (Site L) :=
  if 0 < tdPExt (d := d) M_sites V_rect A_star ξ.1 ξ.2 then
    fun x => ((1 / Real.sqrt (tdPExt (d := d) M_sites V_rect A_star ξ.1 ξ.2) : ℝ) : ℂ) *
      projectState (M_sites \ univ.biUnion V_rect) ξ.2 (tdPhiExt (d := d) M_sites V_rect A_star ξ.1) x
  else ketZero (Site L)

private lemma td_causal_facts {L d r : ℕ} (M_sites : Finset (Site L))
    (V_rect A_star : Fin r → Finset (Site L))
    (hA_sub : ∀ i, A_star i ⊆ V_rect i)
    (hsep : ∀ i j : Fin r, i ≠ j → ∀ x ∈ V_rect i, ∀ y ∈ V_rect j, 2 * d < gridDist x y) :
    let V_union : Finset (Site L) := univ.biUnion V_rect
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all := tdGAll (d := d) V_rect A_star
    let K_all := tdKAll (d := d) M_sites V_rect A_star
    let G_term := tdGTerm (d := d) M_sites V_rect A_star
    let K_ext := tdKExt (d := d) M_sites V_rect A_star
    Disjoint A_kept E_sites ∧
    G_term ⊆ K_all ∧
    G_term ⊆ G_all ∧
    (∀ k₁ k₂ : Fin (circuitEdges L d).length, k₁ < k₂ →
      (decide (k₁ ∉ K_all)) = true → (decide (k₂ ∉ K_all)) = false →
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2) ∧
    (∀ k : Fin (circuitEdges L d).length, k ∉ K_all →
      ((circuitEdges L d).get k).1 ∉ A_kept ∪ E_sites ∧ ((circuitEdges L d).get k).2 ∉ A_kept ∪ E_sites) ∧
    (∀ k₁ k₂ : Fin (circuitEdges L d).length, k₁ < k₂ →
      k₁ ∈ G_term → k₂ ∈ K_ext →
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2) ∧
    (∀ k₁ k₂ : Fin (circuitEdges L d).length, k₁ < k₂ →
      k₁ ∈ G_all \ G_term → k₂ ∈ G_term →
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2) ∧
    (∀ k : Fin (circuitEdges L d).length, k ∈ G_all \ G_term →
      ((circuitEdges L d).get k).1 ∉ A_kept ∧ ((circuitEdges L d).get k).2 ∉ A_kept) ∧
    (∀ k ∈ G_term, ((circuitEdges L d).get k).1 ∉ E_sites ∧ ((circuitEdges L d).get k).2 ∉ E_sites) := by
  intro V_union A_kept E_sites G_all K_all G_term K_ext
  have hA_sub_V : A_kept ⊆ V_union := fun x hx => by
    rcases mem_biUnion.mp (mem_inter.mp hx).1 with ⟨i, _, hi⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, hA_sub i hi⟩
  have hdisj_AE : Disjoint A_kept E_sites := by
    rw [Finset.disjoint_left]; intro x hxA hxE
    exact (mem_sdiff.mp hxE).2 (hA_sub_V hxA)
  have hGt_sub_K : G_term ⊆ K_all := fun k hk => by
    have ⟨_, a, ha, hpath⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ k, a, mem_union_left _ ha, hpath⟩
  have hGt_sub_G : G_term ⊆ G_all := filter_subset _ _
  have hshare_step : ∀ {S : Finset (Site L)} {k₁ k₂ : Fin (circuitEdges L d).length},
      k₁ < k₂ →
      ¬ ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∨
      ¬ ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∨
      ¬ ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∨
      ¬ ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2 →
      tdReaches S k₂ → tdReaches S k₁ := by
    intro S k₁ k₂ hlt htouch hreach2
    have hlay_le : gateLayer L d k₁ ≤ gateLayer L d k₂ := gateLayer_mono hlt.le
    have hlay_lt : gateLayer L d k₁ < gateLayer L d k₂ := by
      refine lt_of_le_of_ne hlay_le fun heq => ?_
      have hd := same_layer_disjoint hlt.ne heq
      rcases htouch with h | h | h | h
      · exact h hd.1
      · exact h hd.2.1
      · exact h hd.2.2.1
      · exact h hd.2.2.2
    rcases hreach2 with ⟨a, ha, hp2⟩
    have hm2 := (gateLayer_spec L d k₂).2
    have hstep_v : ∀ v w : Site L,
        (v = ((circuitEdges L d).get k₂).1 ∨ v = ((circuitEdges L d).get k₂).2) →
        (w = ((circuitEdges L d).get k₂).1 ∨ w = ((circuitEdges L d).get k₂).2) →
        CausalPath L d (gateLayer L d k₁ + 1) v (gateLayer L d k₂ + 1) w := fun v w hv hw => by
      have hstay : CausalPath L d (gateLayer L d k₁ + 1) v (gateLayer L d k₂) v :=
        causalPath_stay_le (by omega) v
      by_cases hvw : v = w
      · subst hvw; exact CausalPath.stay hstay
      · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact (hvw rfl).elim
        · exact CausalPath.cross hstay (Or.inl hm2)
        · exact CausalPath.cross hstay (Or.inr hm2)
        · exact (hvw rfl).elim
    push_neg at htouch
    rcases htouch with h11 | h12 | h21 | h22
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inl (causalPath_trans (hstep_v _ _ (Or.inl h11) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inl (causalPath_trans (hstep_v _ _ (Or.inl h11) (Or.inr rfl)) hp)⟩
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inl (causalPath_trans (hstep_v _ _ (Or.inr h12) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inl (causalPath_trans (hstep_v _ _ (Or.inr h12) (Or.inr rfl)) hp)⟩
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inr (causalPath_trans (hstep_v _ _ (Or.inl h21) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inr (causalPath_trans (hstep_v _ _ (Or.inl h21) (Or.inr rfl)) hp)⟩
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inr (causalPath_trans (hstep_v _ _ (Or.inr h22) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inr (causalPath_trans (hstep_v _ _ (Or.inr h22) (Or.inr rfl)) hp)⟩
  have hK_closed : ∀ k₁ k₂ : Fin (circuitEdges L d).length, k₁ < k₂ →
      (decide (k₁ ∉ K_all)) = true → (decide (k₂ ∉ K_all)) = false →
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2 := by
    intro k₁ k₂ hlt h1 h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at h1 h2
    have hr2 : tdReaches (A_kept ∪ E_sites) k₂ := (mem_filter.mp h2).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply h1 <;> refine mem_filter.mpr ⟨mem_univ k₁, ?_⟩
    · exact hshare_step hlt (Or.inl (not_not.mpr heq)) hr2
    · exact hshare_step hlt (Or.inr (Or.inl (not_not.mpr heq))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inl (not_not.mpr heq)))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inr (not_not.mpr heq)))) hr2
  have hnotK_out : ∀ k : Fin (circuitEdges L d).length, k ∉ K_all →
      ((circuitEdges L d).get k).1 ∉ A_kept ∪ E_sites ∧ ((circuitEdges L d).get k).2 ∉ A_kept ∪ E_sites := by
    intro k hk
    have hlt := (gateLayer_spec L d k).1
    constructor <;> intro hmem <;> apply hk <;> refine mem_filter.mpr ⟨mem_univ k, _, hmem, ?_⟩
    · exact Or.inl (causalPath_stay_le (by omega) _)
    · exact Or.inr (causalPath_stay_le (by omega) _)
  have hGt_rect_unique : ∀ {k : Fin (circuitEdges L d).length} {i : Fin r},
      inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d (gateLayer L d k) ((circuitEdges L d).get k) →
      tdReaches A_kept k →
      ∃ a ∈ A_star i,
        CausalPath L d (gateLayer L d k + 1) ((circuitEdges L d).get k).1 d a ∨
        CausalPath L d (gateLayer L d k + 1) ((circuitEdges L d).get k).2 d a := by
    intro k i hGi ⟨a, ha, hpath⟩
    rcases mem_biUnion.mp (mem_inter.mp ha).1 with ⟨j, _, haj⟩
    by_cases hij : i = j
    · subst hij; exact ⟨a, haj, hpath⟩
    · exfalso
      have hdist_gt : ∀ x ∈ V_rect i, 2 * d < gridDist x a := fun x hx =>
        hsep i j hij x hx a (hA_sub j haj)
      rcases hpath with hp | hp
      · have hd1 := causalPath_dist_le hp; have hd2 := hdist_gt _ hGi.1; omega
      · have hd1 := causalPath_dist_le hp; have hd2 := hdist_gt _ hGi.2.1; omega
  have hGt_Kext_disj : ∀ k₁ k₂ : Fin (circuitEdges L d).length, k₁ < k₂ →
      k₁ ∈ G_term → k₂ ∈ K_ext →
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2 := by
    intro k₁ k₂ hlt hk1 hk2
    have hlay_le : gateLayer L d k₁ ≤ gateLayer L d k₂ := gateLayer_mono hlt.le
    rcases hlay_le.eq_or_lt with hlay_eq | hlay_lt
    · exact same_layer_disjoint hlt.ne hlay_eq
    · have ⟨hk1G, hr1⟩ := mem_filter.mp hk1
      rcases (mem_filter.mp hk1G).2 with ⟨i, hGi⟩
      obtain ⟨a, haAi, hpathA⟩ := hGt_rect_unique hGi hr1
      have ⟨hk2K, hk2_notGt⟩ := mem_sdiff.mp hk2
      have hdist1 : gridDist ((circuitEdges L d).get k₁).1 ((circuitEdges L d).get k₁).2 = 1 :=
        (circuitEdges_proper (List.get_mem _ k₁)).2
      have hdist2 : gridDist ((circuitEdges L d).get k₂).1 ((circuitEdges L d).get k₂).2 = 1 :=
        (circuitEdges_proper (List.get_mem _ k₂)).2
      have hm2 := (gateLayer_spec L d k₂).2
      have ht1 := (gateLayer_spec L d k₁).1
      have ht2 := (gateLayer_spec L d k₂).1
      have hcontra : ∀ x₁ x₂ : Site L,
          (x₁ = ((circuitEdges L d).get k₁).1 ∨ x₁ = ((circuitEdges L d).get k₁).2) →
          (x₂ = ((circuitEdges L d).get k₂).1 ∨ x₂ = ((circuitEdges L d).get k₂).2) →
          x₁ = x₂ → False := fun x₁ x₂ hx1 hx2 heq => by
        subst heq
        have hreach_w : ∀ w : Site L,
            (w = ((circuitEdges L d).get k₂).1 ∨ w = ((circuitEdges L d).get k₂).2) →
            CausalPath L d (gateLayer L d k₁ + 1) x₁ (gateLayer L d k₂ + 1) w := fun w hw => by
          have hstay : CausalPath L d (gateLayer L d k₁ + 1) x₁ (gateLayer L d k₂) x₁ :=
            causalPath_stay_le (by omega) x₁
          by_cases hxw : x₁ = w
          · subst hxw; exact CausalPath.stay hstay
          · rcases hx2 with h | h <;> rcases hw with h' | h'
            · exact (hxw (h.trans h'.symm)).elim
            · exact CausalPath.cross hstay (Or.inl (by rw [h, h']; exact hm2))
            · exact CausalPath.cross hstay (Or.inr (by rw [h, h']; exact hm2))
            · exact (hxw (h.trans h'.symm)).elim
        have hw_in_V : ∀ w : Site L,
            (w = ((circuitEdges L d).get k₂).1 ∨ w = ((circuitEdges L d).get k₂).2) →
            w ∈ V_rect i := fun w hw => Classical.byContradiction fun hw_out => by
          rcases hpathA with hpA | hpA
          · exact terminalG_causal_separation ht1 hGi hdist1 (Or.inl rfl) hx1 haAi hpA
              (by omega) hw_out (hreach_w w hw)
          · exact terminalG_causal_separation ht1 hGi hdist1 (Or.inr rfl) hx1 haAi hpA
              (by omega) hw_out (hreach_w w hw)
        have hw_far : ∀ w : Site L,
            (w = ((circuitEdges L d).get k₂).1 ∨ w = ((circuitEdges L d).get k₂).2) →
            farFrom (Pstar (V_rect i) (A_star i) d) (d - (gateLayer L d k₂ + 1)) w := fun w hw p hp => by
          have hx1_far : d - (gateLayer L d k₁ + 1) < gridDist x₁ p :=
            hx1.elim (fun h => h ▸ hGi.2.2.1 p hp) (fun h => h ▸ hGi.2.2.2 p hp)
          have hdw : gridDist x₁ w ≤ 1 := by
            rcases hx2 with h | h <;> rcases hw with h' | h'
            · rw [h, h', gridDist_self]; exact Nat.zero_le 1
            · rw [h, h', hdist2]
            · rw [h, h', gridDist_symm, hdist2]
            · rw [h, h', gridDist_self]; exact Nat.zero_le 1
          have htri := gridDist_triangle x₁ w p
          omega
        have hk2G : k₂ ∈ G_all :=
          mem_filter.mpr ⟨mem_univ k₂, i, hw_in_V _ (Or.inl rfl), hw_in_V _ (Or.inr rfl),
            hw_far _ (Or.inl rfl), hw_far _ (Or.inr rfl)⟩
        rcases (mem_filter.mp hk2K).2 with ⟨z, hz, hp2⟩
        have hzA : z ∈ A_kept := by
          rcases mem_union.mp hz with hzA | hzE
          · exact hzA
          · exfalso
            have hz_out : z ∉ V_rect i := fun h =>
              (mem_sdiff.mp hzE).2 (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)
            have hpath_z : CausalPath L d (gateLayer L d k₁ + 1) x₁ d z :=
              hp2.elim (fun hp => causalPath_trans (hreach_w _ (Or.inl rfl)) hp)
                       (fun hp => causalPath_trans (hreach_w _ (Or.inr rfl)) hp)
            rcases hpathA with hpA | hpA
            · exact terminalG_causal_separation ht1 hGi hdist1 (Or.inl rfl) hx1 haAi hpA
                le_rfl hz_out hpath_z
            · exact terminalG_causal_separation ht1 hGi hdist1 (Or.inr rfl) hx1 haAi hpA
                le_rfl hz_out hpath_z
        exact hk2_notGt (mem_filter.mpr ⟨hk2G, z, hzA, hp2⟩)
      exact ⟨fun h => hcontra _ _ (Or.inl rfl) (Or.inl rfl) h,
             fun h => hcontra _ _ (Or.inl rfl) (Or.inr rfl) h,
             fun h => hcontra _ _ (Or.inr rfl) (Or.inl rfl) h,
             fun h => hcontra _ _ (Or.inr rfl) (Or.inr rfl) h⟩
  have hdead_Gt_disj : ∀ k₁ k₂ : Fin (circuitEdges L d).length, k₁ < k₂ →
      k₁ ∈ G_all \ G_term → k₂ ∈ G_term →
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).1 ≠ ((circuitEdges L d).get k₂).2 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).1 ∧
      ((circuitEdges L d).get k₁).2 ≠ ((circuitEdges L d).get k₂).2 := by
    intro k₁ k₂ hlt hk1 hk2
    have ⟨hk1G, hk1not⟩ := mem_sdiff.mp hk1
    have hr2 : tdReaches A_kept k₂ := (mem_filter.mp hk2).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hk1not <;> refine mem_filter.mpr ⟨hk1G, ?_⟩
    · exact hshare_step hlt (Or.inl (not_not.mpr heq)) hr2
    · exact hshare_step hlt (Or.inr (Or.inl (not_not.mpr heq))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inl (not_not.mpr heq)))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inr (not_not.mpr heq)))) hr2
  have hdead_out_A : ∀ k : Fin (circuitEdges L d).length, k ∈ G_all \ G_term →
      ((circuitEdges L d).get k).1 ∉ A_kept ∧ ((circuitEdges L d).get k).2 ∉ A_kept := by
    intro k hk
    have ⟨hkG, hknot⟩ := mem_sdiff.mp hk
    have hlt := (gateLayer_spec L d k).1
    constructor <;> intro hmem <;> apply hknot <;> refine mem_filter.mpr ⟨hkG, _, hmem, ?_⟩
    · exact Or.inl (causalPath_stay_le (by omega) _)
    · exact Or.inr (causalPath_stay_le (by omega) _)
  have hGt_out_E : ∀ k ∈ G_term,
      ((circuitEdges L d).get k).1 ∉ E_sites ∧ ((circuitEdges L d).get k).2 ∉ E_sites := by
    intro k hk
    rcases (mem_filter.mp (hGt_sub_G hk)).2 with ⟨i, hGi⟩
    exact ⟨fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ i, hGi.1⟩),
           fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ i, hGi.2.1⟩)⟩
  exact ⟨hdisj_AE, hGt_sub_K, hGt_sub_G, hK_closed, hnotK_out, hGt_Kext_disj, hdead_Gt_disj, hdead_out_A, hGt_out_E⟩

private lemma td_ext_props {L d r : ℕ} (M_sites : Finset (Site L))
    (V_rect A_star : Fin r → Finset (Site L)) :
    let E_sites : Finset (Site L) := M_sites \ univ.biUnion V_rect
    let φ_ext := tdPhiExt (d := d) M_sites V_rect A_star
    let p_ext := tdPExt (d := d) M_sites V_rect A_star
    let ψ_cond := tdPsiCond (d := d) M_sites V_rect A_star
    (∀ U_ext, normSqState (φ_ext U_ext) = 1) ∧
    (∀ U_ext z_ext, 0 ≤ p_ext U_ext z_ext) ∧
    (∀ U_ext, ∑ z_ext, p_ext U_ext z_ext = 1) ∧
    (∀ z_ext, Continuous (fun U_ext => p_ext U_ext z_ext)) ∧
    (∀ U_ext z_ext, normSqState (projectState E_sites z_ext (φ_ext U_ext)) = p_ext U_ext z_ext) ∧
    (∀ ξ, normSqState (ψ_cond ξ) = 1) ∧
    (∀ x : Config (Site L), Measurable (fun ξ => ψ_cond ξ x)) := by
  intro E_sites φ_ext p_ext ψ_cond
  let K_ext := tdKExt (d := d) M_sites V_rect A_star
  have hφ_ext_norm : ∀ U_ext, normSqState (φ_ext U_ext) = 1 := fun U_ext =>
    applySub_normSq L d K_ext U_ext (ketZero (Site L)) (ketZero_normSq (Site L))
  have hp_ext_nn : ∀ U_ext z_ext, 0 ≤ p_ext U_ext z_ext := fun _ _ =>
    sum_nonneg fun _ _ => bornProb_nonneg _ _
  have hp_ext_sum : ∀ U_ext, ∑ z_ext, p_ext U_ext z_ext = 1 := fun U_ext => by
    unfold p_ext tdPExt
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset (Site L → Bool)))
      (t := (univ : Finset ({x : Site L // x ∈ E_sites} → Bool)))
      (g := fun (x : Site L → Bool) (v : {x : Site L // x ∈ E_sites}) => x v.1)
      (fun _ _ => mem_univ _) (bornProb (φ_ext U_ext))
    have hfilt : ∀ z_ext,
        univ.filter (fun x : Site L → Bool => (fun v : {x : Site L // x ∈ E_sites} => x v.1) = z_ext) =
        univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ E_sites}, x v.1 = z_ext v) := fun _ => by
      ext x; simp [funext_iff]
    simp_rw [hfilt] at hfib
    rw [hfib, bornProb_sum _ (hφ_ext_norm U_ext)]
  have hp_ext_cont : ∀ z_ext, Continuous (fun U_ext => p_ext U_ext z_ext) := fun z_ext =>
    continuous_finset_sum _ fun x _ => ((continuous_applySub L d K_ext (ketZero (Site L)) _).norm).pow 2
  have hproj_normSq : ∀ U_ext z_ext,
      normSqState (projectState E_sites z_ext (φ_ext U_ext)) = p_ext U_ext z_ext := fun U_ext z_ext => by
    unfold normSqState projectState p_ext tdPExt
    rw [← Equiv.sum_comp (configBoolEquiv (Site L)), Finset.sum_filter]
    apply sum_congr rfl; intro x _
    have hcond : (∀ v : {x : Site L // x ∈ E_sites}, configBoolEquiv (Site L) x v.1 = boolToQubit (z_ext v)) ↔
        (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = z_ext v) :=
      forall_congr' fun v => boolToQubit_eq_iff (x v.1) (z_ext v)
    simp only [hcond, bornProb]
    split_ifs <;> simp [φ_ext]
  have hψ_cond_norm : ∀ ξ, normSqState (ψ_cond ξ) = 1 := fun ⟨U_ext, z_ext⟩ => by
    unfold ψ_cond tdPsiCond
    split_ifs with hpos
    · unfold normSqState
      have hterm : ∀ x, ‖((1 / Real.sqrt (tdPExt (d := d) M_sites V_rect A_star U_ext z_ext) : ℝ) : ℂ) *
            projectState (M_sites \ univ.biUnion V_rect) z_ext
              (tdPhiExt (d := d) M_sites V_rect A_star U_ext) x‖ ^ 2 =
          (1 / tdPExt (d := d) M_sites V_rect A_star U_ext z_ext) *
            ‖projectState (M_sites \ univ.biUnion V_rect) z_ext
              (tdPhiExt (d := d) M_sites V_rect A_star U_ext) x‖ ^ 2 := fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow,
          Real.sq_sqrt hpos.le, one_div]
      simp_rw [hterm, ← Finset.mul_sum]
      change (1 / p_ext U_ext z_ext) * normSqState (projectState E_sites z_ext (φ_ext U_ext)) = 1
      rw [hproj_normSq, one_div, inv_mul_cancel₀ hpos.ne']
    · exact ketZero_normSq (Site L)
  have hψ_cond_meas : ∀ x : Config (Site L), Measurable (fun ξ => ψ_cond ξ x) := fun x => by
    refine measurable_prod_finite_right fun z_ext => ?_
    have hrew : (fun a : ↥K_ext → Gate EdgeSpace => ψ_cond (a, z_ext) x) =
        fun a => if 0 < p_ext a z_ext then
          ((1 / Real.sqrt (p_ext a z_ext) : ℝ) : ℂ) * projectState E_sites z_ext (φ_ext a) x
        else ketZero (Site L) x := by
      funext a; unfold ψ_cond tdPsiCond; split_ifs <;> rfl
    rw [hrew]
    refine Measurable.ite (measurableSet_lt measurable_const (hp_ext_cont z_ext).measurable) ?_ measurable_const
    refine (Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (Real.continuous_sqrt.measurable.comp (hp_ext_cont z_ext).measurable))).mul ?_
    unfold projectState
    split_ifs
    · exact (continuous_applySub L d K_ext (ketZero (Site L)) x).measurable
    · exact measurable_const
  exact ⟨hφ_ext_norm, hp_ext_nn, hp_ext_sum, hp_ext_cont, hproj_normSq, hψ_cond_norm, hψ_cond_meas⟩

private lemma td_quantum_identities {L d r : ℕ} (M_sites : Finset (Site L))
    (V_rect A_star : Fin r → Finset (Site L))
    (hA_sub : ∀ i, A_star i ⊆ V_rect i)
    (hsep : ∀ i j : Fin r, i ≠ j → ∀ x ∈ V_rect i, ∀ y ∈ V_rect j, 2 * d < gridDist x y)
    (keep : Finset {x : Site L // x ∈ (univ.biUnion A_star) ∩ M_sites} → Prop) :
    let V_union : Finset (Site L) := univ.biUnion V_rect
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all := tdGAll (d := d) V_rect A_star
    let G_term := tdGTerm (d := d) M_sites V_rect A_star
    let p_ext := tdPExt (d := d) M_sites V_rect A_star
    let ψ_cond := tdPsiCond (d := d) M_sites V_rect A_star
    let m_in : ((Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff (circuitSignedWalsh L d M_sites) fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    have hGt_sub_G : G_term ⊆ G_all := (td_causal_facts M_sites V_rect A_star hA_sub hsep).2.2.1
    (∀ (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) (S : Finset (Site L)), S ⊆ A_kept →
      (innerState (applySub L d G_all U_G ψ) (applyZ S (applySub L d G_all U_G ψ))).re =
      (innerState (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ)
        (applyZ S (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ))).re) ∧
    (∀ (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (z : {x : Site L // x ∈ M_sites} → Bool),
      series m_in (U, z) =
        (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
        p_ext (fun k => U k.1) (fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩) *
        ∑ S ∈ univ.filter keep,
          (innerState (applySub L d G_term (fun k => U k.1)
              (ψ_cond (fun k => U k.1, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩)))
            (applyZ (S.image Subtype.val)
              (applySub L d G_term (fun k => U k.1)
                (ψ_cond (fun k => U k.1, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩))))).re *
          character (fun v => z ⟨v.1, (mem_inter.mp v.2).2⟩) S) := by
  intro V_union A_kept E_sites G_all G_term p_ext ψ_cond m_in hGt_sub_G
  let K_all := tdKAll (d := d) M_sites V_rect A_star
  let K_ext := tdKExt (d := d) M_sites V_rect A_star
  let φ_ext := tdPhiExt (d := d) M_sites V_rect A_star
  obtain ⟨hdisj_AE, hGt_sub_K, _, hK_closed, hnotK_out, hGt_Kext_disj, hdead_Gt_disj, hdead_out_A, hGt_out_E⟩ :=
    td_causal_facts (d := d) M_sites V_rect A_star hA_sub hsep
  obtain ⟨_, hp_ext_nn, _, _, hproj_normSq, _, _⟩ := td_ext_props (d := d) M_sites V_rect A_star
  have hfactor_K : ∀ U : Fin (circuitEdges L d).length → Gate EdgeSpace,
      applySub L d K_all (fun k => U k.1) (ketZero (Site L)) =
      applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1)) := fun U => by
    rw [applySub_restrict L d K_all, applySub_restrict L d G_term]
    dsimp only [φ_ext, tdPhiExt]
    rw [applySub_restrict L d K_ext]
    let ks := (List.finRange (circuitEdges L d).length).filter fun k => k ∈ K_all
    have hord : ks.Pairwise (· < ·) := List.Pairwise.filter _ (by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
    have hmemK : ∀ k ∈ ks, k ∈ K_all := fun k hk => by simpa [ks] using (List.mem_filter.mp hk).2
    have h := finSublist_commute_partition (circuitEdges L d) U (fun k => decide (k ∈ G_term)) ks hord
      (fun k₁ h1 k₂ h2 hlt hp1 hp2 => hGt_Kext_disj k₁ k₂ hlt (by simpa using hp1)
        (mem_sdiff.mpr ⟨hmemK k₂ h2, by simpa using hp2⟩)) (ketZero (Site L))
    have hf1 : ks.filter (fun k => decide (k ∈ G_term)) =
        (List.finRange (circuitEdges L d).length).filter (fun k => k ∈ G_term) := by
      dsimp only [ks]; rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      by_cases hgt : k ∈ G_term
      · have hkK : k ∈ K_all := hGt_sub_K hgt
        simp [hgt, hkK]
      · simp [hgt]
    have hf2 : ks.filter (fun k => !decide (k ∈ G_term)) =
        (List.finRange (circuitEdges L d).length).filter (fun k => k ∈ K_ext) := by
      dsimp only [ks]; rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      by_cases hk : k ∈ K_all <;> by_cases hgt : k ∈ G_term <;> simp [K_ext, tdKExt, K_all, G_term, hk, hgt]
    rw [hf1, hf2] at h
    exact h
  have hG_eq_Gt_expectZ : ∀ (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L))
      (S : Finset (Site L)), S ⊆ A_kept →
      (innerState (applySub L d G_all U_G ψ) (applyZ S (applySub L d G_all U_G ψ))).re =
      (innerState (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ)
        (applyZ S (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ))).re := by
    intro U_G ψ S hS
    let U_extG : Fin (circuitEdges L d).length → Gate EdgeSpace :=
      fun k => if h : k ∈ G_all then U_G ⟨k, h⟩ else 1
    have h1 : applySub L d G_all U_G ψ = applySub L d G_all (fun k => U_extG k.1) ψ := by
      unfold applySub
      refine congrArg (fun l => applyGateList l ψ) (List.map_congr_left fun k _ => ?_)
      have hk : k.1 ∈ G_all := by simpa using (List.mem_filter.mp k.2).2
      simp [U_extG, hk]
    have h2 : applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ =
        applySub L d G_term (fun k => U_extG k.1) ψ := by
      unfold applySub
      refine congrArg (fun l => applyGateList l ψ) (List.map_congr_left fun k _ => ?_)
      have hk : k.1 ∈ G_all := hGt_sub_G (by simpa using (List.mem_filter.mp k.2).2)
      simp [U_extG, hk]
    rw [h1, h2, applySub_restrict L d G_all, applySub_restrict L d G_term]
    let gs := (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all
    have hord_g : gs.Pairwise (· < ·) := List.Pairwise.filter _ (by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
    have hmemG : ∀ k ∈ gs, k ∈ G_all := fun k hk => by simpa [gs] using (List.mem_filter.mp hk).2
    have hfac := finSublist_commute_partition (circuitEdges L d) U_extG (fun k => decide (k ∉ G_term)) gs hord_g
      (fun k₁ h1 k₂ h2 hlt hp1 hp2 => hdead_Gt_disj k₁ k₂ hlt
        (mem_sdiff.mpr ⟨hmemG k₁ h1, by simpa using hp1⟩) (by simpa using hp2)) ψ
    rw [hfac]
    have hfg : gs.filter (fun k => !decide (k ∉ G_term)) =
        (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_term := by
      dsimp only [gs]; rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      by_cases hgt : k ∈ G_term
      · simp [hgt, hGt_sub_G hgt]
      · simp [hgt]
    rw [hfg]
    refine applyGateList_expectZ_outside _ ?_ ?_ _
    · intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact (circuitEdges_proper (List.get_mem _ k)).1
    · intro g hg
      simp only [List.mem_map, List.mem_filter] at hg
      rcases hg with ⟨k, ⟨hkG, hknot⟩, rfl⟩
      have hd := hdead_out_A k (mem_sdiff.mpr ⟨hmemG k hkG, by simpa using hknot⟩)
      exact ⟨fun h => hd.1 (hS h), fun h => hd.2 (hS h)⟩
  refine ⟨hG_eq_Gt_expectZ, fun U z => ?_⟩
  let splitE (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ E_sites} → Bool :=
    fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩
  let splitA (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ A_kept} → Bool :=
    fun v => z ⟨v.1, (mem_inter.mp v.2).2⟩
  have hK_expectZ : ∀ T : Finset (Site L), T ⊆ E_sites ∪ A_kept →
      walsh (circuitBorn L d U) T =
      walsh (bornProb (applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1)))) T := fun T hT => by
    rw [← hfactor_K U]
    unfold circuitBorn
    rw [walsh_bornProb_eq_expectZ, walsh_bornProb_eq_expectZ]
    unfold circuitState
    rw [zipGates_commute_partition (circuitEdges L d) U (fun k => decide (k ∉ K_all)) hK_closed]
    have hfK : ((List.finRange (circuitEdges L d).length).filter fun k => !decide (k ∉ K_all)) =
        (List.finRange (circuitEdges L d).length).filter fun k => k ∈ K_all := by
      refine List.filter_congr fun k _ => by simp
    rw [hfK, ← applySub_restrict L d K_all]
    refine applyGateList_expectZ_outside _ ?_ ?_ _
    · intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact (circuitEdges_proper (List.get_mem _ k)).1
    · intro g hg
      simp only [List.mem_map, List.mem_filter] at hg
      rcases hg with ⟨k, ⟨_, hnot⟩, rfl⟩
      have hd := hnotK_out k (by simpa using hnot)
      exact ⟨fun h => hd.1 (by have := hT h; rw [union_comm]; exact this),
             fun h => hd.2 (by have := hT h; rw [union_comm]; exact this)⟩
  let embedEA : (Finset {x : Site L // x ∈ E_sites} × Finset {x : Site L // x ∈ A_kept}) →
      Finset {x : Site L // x ∈ M_sites} := fun ⟨SE, SA⟩ =>
    (SE.image fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩) ∪ (SA.image fun v => ⟨v.1, (mem_inter.mp v.2).2⟩)
  have hseries_split : series m_in (U, z) =
      ∑ SA ∈ univ.filter keep, ∑ SE : Finset {x : Site L // x ∈ E_sites},
        walsh (bornProb (applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1))))
          ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
        character (splitE z) SE * character (splitA z) SA := by
    unfold series m_in scaleCoeff
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter (p := fun S : Finset {x : Site L // x ∈ M_sites} =>
      (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
      keep (univ.filter fun a : {x : Site L // x ∈ A_kept} => ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S))]
    rw [Finset.sum_comm, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => embedEA p) ?_ ?_ ?_ ?_
    · rintro ⟨SE, SA⟩ hp
      have hSA : keep SA := (mem_filter.mp (mem_product.mp hp).2).2
      have himg_sub : (embedEA (SE, SA)).image Subtype.val ⊆ E_sites ∪ A_kept := by
        intro x hx
        rcases mem_image.mp hx with ⟨v, hv, rfl⟩
        rcases mem_union.mp hv with hvE | hvA
        · rcases mem_image.mp hvE with ⟨w, _, heq⟩; exact mem_union_left _ (heq ▸ w.2)
        · rcases mem_image.mp hvA with ⟨w, _, heq⟩; exact mem_union_right _ (heq ▸ w.2)
      have hfiltA : (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
          ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ embedEA (SE, SA)) = SA := by
        ext a
        simp only [mem_filter, mem_univ, true_and, embedEA, mem_union, mem_image, Subtype.mk.injEq]
        constructor
        · rintro (⟨w, _, hw⟩ | ⟨w, hw, heq⟩)
          · exact absurd (hw ▸ w.2) (Finset.disjoint_left.mp hdisj_AE a.2)
          · exact (Subtype.ext heq) ▸ hw
        · intro ha; exact Or.inr ⟨a, ha, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, himg_sub, hfiltA.symm ▸ hSA⟩
    · rintro ⟨SE₁, SA₁⟩ _ ⟨SE₂, SA₂⟩ _ heq
      dsimp only at heq
      apply Prod.ext
      · ext e
        have hm : (⟨e.1, (mem_sdiff.mp e.2).1⟩ : {x : Site L // x ∈ M_sites}) ∈ embedEA (SE₁, SA₁) ↔
            ⟨e.1, (mem_sdiff.mp e.2).1⟩ ∈ embedEA (SE₂, SA₂) := by rw [heq]
        simp only [embedEA, mem_union, mem_image, Subtype.mk.injEq] at hm
        have hnoA : ∀ (SA : Finset {x : Site L // x ∈ A_kept}),
            ¬ ∃ w ∈ SA, w.1 = e.1 := fun SA ⟨w, _, hw⟩ =>
          Finset.disjoint_left.mp hdisj_AE w.2 (hw ▸ e.2)
        simp only [hnoA, or_false] at hm
        exact ⟨fun h => by rcases hm.mp ⟨e, h, rfl⟩ with ⟨w, hw, hwe⟩; exact (Subtype.ext hwe) ▸ hw,
               fun h => by rcases hm.mpr ⟨e, h, rfl⟩ with ⟨w, hw, hwe⟩; exact (Subtype.ext hwe) ▸ hw⟩
      · ext a
        have hm : (⟨a.1, (mem_inter.mp a.2).2⟩ : {x : Site L // x ∈ M_sites}) ∈ embedEA (SE₁, SA₁) ↔
            ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ embedEA (SE₂, SA₂) := by rw [heq]
        simp only [embedEA, mem_union, mem_image, Subtype.mk.injEq] at hm
        have hnoE : ∀ (SE : Finset {x : Site L // x ∈ E_sites}),
            ¬ ∃ w ∈ SE, w.1 = a.1 := fun SE ⟨w, _, hw⟩ =>
          Finset.disjoint_left.mp hdisj_AE a.2 (hw ▸ w.2)
        simp only [hnoE, false_or] at hm
        exact ⟨fun h => by rcases hm.mp ⟨a, h, rfl⟩ with ⟨w, hw, hwa⟩; exact (Subtype.ext hwa) ▸ hw,
               fun h => by rcases hm.mpr ⟨a, h, rfl⟩ with ⟨w, hw, hwa⟩; exact (Subtype.ext hwa) ▸ hw⟩
    · intro S hS
      have ⟨hsub, hkeep⟩ := (mem_filter.mp hS).2
      let SE : Finset {x : Site L // x ∈ E_sites} := univ.filter fun e => ⟨e.1, (mem_sdiff.mp e.2).1⟩ ∈ S
      let SA : Finset {x : Site L // x ∈ A_kept} := univ.filter fun a => ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S
      refine ⟨(SE, SA), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hkeep⟩⟩, ?_⟩
      ext v
      simp only [embedEA, SE, SA, mem_union, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩) <;> assumption
      · intro hv
        rcases mem_union.mp (hsub (mem_image_of_mem _ hv)) with hvE | hvA
        · exact Or.inl ⟨⟨v.1, hvE⟩, hv, rfl⟩
        · exact Or.inr ⟨⟨v.1, hvA⟩, hv, rfl⟩
    · rintro ⟨SE, SA⟩ _
      unfold circuitSignedWalsh signedWalsh
      rw [walsh_marginalDist]
      have himg : (embedEA (SE, SA)).image Subtype.val = (SE.image Subtype.val) ∪ (SA.image Subtype.val) := by
        ext x
        simp only [embedEA, mem_image, mem_union]
        constructor
        · rintro ⟨v, ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
          · exact Or.inl ⟨e, he, rfl⟩
          · exact Or.inr ⟨a, ha, rfl⟩
        · rintro (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩)
          · exact ⟨⟨e.1, (mem_sdiff.mp e.2).1⟩, Or.inl ⟨e, he, rfl⟩, rfl⟩
          · exact ⟨⟨a.1, (mem_inter.mp a.2).2⟩, Or.inr ⟨a, ha, rfl⟩, rfl⟩
      rw [himg, hK_expectZ _ (union_subset (fun x hx => by
          rcases mem_image.mp hx with ⟨w, _, rfl⟩; exact mem_union_left _ w.2)
        (fun x hx => by
          rcases mem_image.mp hx with ⟨w, _, rfl⟩; exact mem_union_right _ w.2))]
      have hdisj_img : Disjoint (SE.image fun v : {x : Site L // x ∈ E_sites} =>
            (⟨v.1, (mem_sdiff.mp v.2).1⟩ : {x : Site L // x ∈ M_sites}))
          (SA.image fun v : {x : Site L // x ∈ A_kept} =>
            (⟨v.1, (mem_inter.mp v.2).2⟩ : {x : Site L // x ∈ M_sites})) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases mem_image.mp hv1 with ⟨e, _, rfl⟩
        rcases mem_image.mp hv2 with ⟨a, _, ha⟩
        exact Finset.disjoint_left.mp hdisj_AE a.2 ((congrArg Subtype.val ha) ▸ e.2)
      have hch : character z (embedEA (SE, SA)) = character (splitE z) SE * character (splitA z) SA := by
        unfold embedEA character
        rw [Finset.prod_union hdisj_img]
        congr 1
        · exact Finset.prod_image (f := fun x : {x : Site L // x ∈ M_sites} => signBit (z x))
            fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∈ M_sites} → Site L) h)
        · exact Finset.prod_image (f := fun x : {x : Site L // x ∈ M_sites} => signBit (z x))
            fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∈ M_sites} → Site L) h)
      rw [hch, mul_assoc]
  rw [hseries_split, Finset.mul_sum]
  apply sum_congr rfl; intro SA _
  let φG : State (Site L) := applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1))
  have hsum_SE : (∑ SE : Finset {x : Site L // x ∈ E_sites},
      walsh (bornProb φG) ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
        character (splitE z) SE) =
      (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
      (innerState (projectState E_sites (splitE z) φG)
        (applyZ (SA.image Subtype.val) (projectState E_sites (splitE z) φG))).re := by
    unfold walsh
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ x : Site L → Bool,
        (∑ SE : Finset {x : Site L // x ∈ E_sites},
          bornProb φG x * (character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
            character (splitE z) SE)) =
        (if ∀ v : {x : Site L // x ∈ E_sites}, x v.1 = splitE z v then
          (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
            (bornProb φG x * character x (SA.image Subtype.val)) else 0) := fun x => by
      have hdisj_SA : ∀ SE : Finset {x : Site L // x ∈ E_sites},
          Disjoint (SE.image Subtype.val) (SA.image Subtype.val) := fun SE => by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rcases mem_image.mp hw1 with ⟨e, _, rfl⟩
        rcases mem_image.mp hw2 with ⟨a, _, ha⟩
        exact Finset.disjoint_left.mp hdisj_AE a.2 (ha ▸ e.2)
      have hch_split : ∀ SE : Finset {x : Site L // x ∈ E_sites},
          character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) =
          character (fun v : {x : Site L // x ∈ E_sites} => x v.1) SE *
            character x (SA.image Subtype.val) := fun SE => by
        unfold character
        rw [Finset.prod_union (hdisj_SA SE),
          Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
      have hrew : ∀ SE : Finset {x : Site L // x ∈ E_sites},
          bornProb φG x * (character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
            character (splitE z) SE) =
          (bornProb φG x * character x (SA.image Subtype.val)) *
            (character (fun v : {x : Site L // x ∈ E_sites} => x v.1) SE *
              character (splitE z) SE) := fun SE => by rw [hch_split SE]; ring
      simp_rw [hrew, ← Finset.mul_sum, walsh_orthogonal]
      have hfun : ((fun v : {x : Site L // x ∈ E_sites} => x v.1) = splitE z) ↔
          (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = splitE z v) := funext_iff
      simp only [hfun]
      split_ifs <;> ring
    simp_rw [hterm, ← walsh_bornProb_eq_expectZ]
    unfold walsh
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro x _
    unfold bornProb projectState
    have hcond : (∀ v : {x : Site L // x ∈ E_sites},
          configBoolEquiv (Site L) x v.1 = boolToQubit (splitE z v)) ↔
        (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = splitE z v) :=
      forall_congr' fun v => boolToQubit_eq_iff (x v.1) (splitE z v)
    simp only [hcond]
    split_ifs <;> simp
  rw [← Finset.sum_mul, hsum_SE]
  have hcomm_proj : projectState E_sites (splitE z) φG =
      applySub L d G_term (fun k => U k.1) (projectState E_sites (splitE z) (φ_ext (fun k => U k.1))) := by
    dsimp only [φG, applySub]
    symm
    refine applyGateList_projectState_comm _ ?_ _ _
    intro g hg
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
    rcases hg with ⟨k, hk, rfl⟩
    exact hGt_out_E k (by simpa using (List.mem_filter.mp hk).2)
  rw [hcomm_proj]
  by_cases hpos : 0 < p_ext (fun k => U k.1) (splitE z)
  · have hscale : applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE z)) =
        fun x => ((1 / Real.sqrt (p_ext (fun k => U k.1) (splitE z)) : ℝ) : ℂ) *
          applySub L d G_term (fun k => U k.1) (projectState E_sites (splitE z) (φ_ext (fun k => U k.1))) x := by
      unfold ψ_cond tdPsiCond
      rw [if_pos hpos]
      exact applyGateList_smul _ _ _
    rw [hscale, innerState_applyZ_smul_real]
    have hc2 : (1 / Real.sqrt (p_ext (fun k => U k.1) (splitE z))) *
        (1 / Real.sqrt (p_ext (fun k => U k.1) (splitE z))) =
        1 / p_ext (fun k => U k.1) (splitE z) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    rw [hc2]
    have hpne : p_ext (fun k => U k.1) (splitE z) ≠ 0 := hpos.ne'
    field_simp [hpne]; ring
  · have hp0 : p_ext (fun k => U k.1) (splitE z) = 0 :=
      le_antisymm (not_lt.mp hpos) (hp_ext_nn _ _)
    have hproj0 : projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) = fun _ => 0 := by
      have hn0 : normSqState (projectState E_sites (splitE z) (φ_ext (fun k => U k.1))) = 0 := by
        rw [hproj_normSq]; exact hp0
      funext x
      have hsq : ‖projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) x‖ ^ 2 = 0 := by
        have hle := single_le_sum (f := fun y => ‖projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) y‖ ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ x)
        dsimp only at hle
        unfold normSqState at hn0
        linarith [sq_nonneg ‖projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) x‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hzero_st : applySub L d G_term (fun k => U k.1) (fun _ => (0 : ℂ)) = fun _ => 0 := by
      have h := applyGateList_smul
        (((List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_term).attach.map fun k =>
          let e := (circuitEdges L d).get k.1
          (e.1, e.2, U k.1)) 0 (fun _ => 0)
      simpa [applySub] using h
    rw [hp0, hproj0, hzero_st]
    simp [innerState, applyZ]

private lemma td_flipLaw {L d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (G_all : Finset (Fin (circuitEdges L d).length)) (A_kept : Finset (Site L))
    (keep : Finset {x : Site L // x ∈ A_kept} → Prop)
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ_cond : Ξ → State (Site L))
    (hψ_cond_norm : ∀ ξ, normSqState (ψ_cond ξ) = 1)
    (hψ_cond_meas : ∀ x : Config (Site L), Measurable (fun ξ => ψ_cond ξ x)) :
    FlipLaw (μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept})))
      (fun u S =>
        if keep S then
          (innerState (applySub L d G_all u.2.1 (ψ_cond u.1))
            (applyZ (S.image Subtype.val) (applySub L d G_all u.2.1 (ψ_cond u.1)))).re *
          character u.2.2 S
        else 0) := by
  let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
      Finset {x : Site L // x ∈ A_kept} → ℝ :=
    fun u S =>
      if keep S then
        (innerState (applySub L d G_all u.2.1 (ψ_cond u.1))
          (applyZ (S.image Subtype.val) (applySub L d G_all u.2.1 (ψ_cond u.1)))).re *
        character u.2.2 S
      else 0
  have hstat_b : ∀ S, Statistic (fun u => b u S) := fun S => by
    refine ⟨?_, 1, fun ⟨ξ, U_G, z_in⟩ => ?_⟩
    · dsimp only [b]
      by_cases hk : keep S
      · simp only [hk, ↓reduceIte]
        have h1 : Measurable (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            (innerState (applySub L d G_all u.2.1 (ψ_cond u.1))
              (applyZ (S.image Subtype.val) (applySub L d G_all u.2.1 (ψ_cond u.1)))).re) :=
          measurable_innerState_applyZ_applySub
            (Ω := Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool))
            L d G_all (S.image Subtype.val)
            (fun u => u.2.1) (measurable_fst.comp measurable_snd)
            (fun u => ψ_cond u.1) (fun y => (hψ_cond_meas y).comp measurable_fst)
        have h2 : Measurable (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            character u.2.2 S) :=
          (measurable_of_finite (fun z : {x : Site L // x ∈ A_kept} → Bool => character z S)).comp
            (measurable_snd.comp measurable_snd)
        exact h1.mul h2
      · simp only [hk, ↓reduceIte]; exact measurable_const
    · dsimp only [b]
      split_ifs
      · rw [abs_mul]
        have hch : |character z_in S| = 1 := by
          unfold character; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun v _ => by cases z_in v <;> simp [signBit]
        rw [hch, mul_one]
        exact innerState_applyZ_abs_le_one (applySub L d G_all U_G (ψ_cond ξ))
          (applySub_normSq L d G_all U_G (ψ_cond ξ) (hψ_cond_norm ξ)) (S.image Subtype.val)
      · norm_num
  refine ⟨hstat_b, fun i => ⟨fun ⟨ξ, U_G, z_in⟩ => (ξ, U_G, invertBit z_in i),
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_invertBit i)),
    fun ⟨ξ, U_G, z_in⟩ S => ?_⟩⟩
  dsimp only [b]
  split_ifs
  · rw [character_flip, mul_assoc]
  · simp

/-- **Concrete Disintegration of `m_in` across `r` Separated Terminal Rectangles (SM Eq. S10):**
Given `r` pairwise separated physical rectangles `V_0, ..., V_{r-1}` (at `gridDist > 2 d`) with
occupied physical sites `A_star_i ⊆ V_i`, let `m_in` be `circuitSignedWalsh` restricted to
`S ⊆ E_sites ∪ A_kept` satisfying a predicate `keep : Finset A_kept → Prop`.
Then there exists:
- a concrete probability space `(Ξ, μ₀)` of exterior gates and Born-weighted exterior records,
- a concrete measurable family of normalized states `ψ_cond : Ξ → State (Site L)`,
- the concrete terminal subcircuit gate index set `G_all : Finset (Fin (circuitEdges L d).length)`,
- the product probability space `U_dis := Ξ × (↥G_all → Gate EdgeSpace) × (↥A_kept → Bool)`
  with measure `μ := μ₀ × circuitHaar ↥G_all × unifBool ↥A_kept`,
- and the conditional Walsh table `b : U_dis → Finset ↥A_kept → ℝ` evaluated on `U_{G_all} (ψ_cond ξ)`,
such that:
1. `FlipLaw μ b`,
2. `avgNorm ν_M m_in = avgNorm μ b` (exact SM Eq. S10!),
3. `∑ S, ∫ u, (b u S)^2 ∂μ = ∑ S ∈ univ.filter keep, ∫ ξ, ∫ U_G, ⟨U_{G_all} ψ_cond ξ | Z_S | U_{G_all} ψ_cond ξ⟩^2`! -/
theorem terminal_disintegration {L d r : ℕ}
    (M_sites : Finset (Site L))
    (V_rect A_star : Fin r → Finset (Site L))
    (hA_sub : ∀ i, A_star i ⊆ V_rect i)
    (hsep : ∀ i j : Fin r, i ≠ j → ∀ x ∈ V_rect i, ∀ y ∈ V_rect j, 2 * d < gridDist x y)
    (keep : Finset {x : Site L // x ∈ (univ.biUnion A_star) ∩ M_sites} → Prop) :
    let V_union : Finset (Site L) := univ.biUnion V_rect
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all : Finset (Fin (circuitEdges L d).length) :=
      univ.filter fun k => ∃ i : Fin r,
        inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
          (gateLayer L d k) ((circuitEdges L d).get k)
    let gList_all : List (Fin (circuitEdges L d).length) :=
      (List.finRange (circuitEdges L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (circuitEdges L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    let m_in : ((Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff (circuitSignedWalsh L d M_sites) fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ₀ : Measure Ξ) (_ : IsProbabilityMeasure μ₀)
      (ψ_cond : Ξ → State (Site L)),
      (∀ ξ, normSqState (ψ_cond ξ) = 1) ∧
      (∀ x, Measurable (fun ξ => ψ_cond ξ x)) ∧
      let μ : Measure (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) :=
        μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
      let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
          Finset {x : Site L // x ∈ A_kept} → ℝ :=
        fun u S =>
          if keep S then
            (innerState (applyG u.2.1 (ψ_cond u.1))
              (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
          else 0
      FlipLaw μ b ∧
      avgNorm (circuitFlipMeasure L d M_sites) m_in = avgNorm μ b ∧
      (∑ S : Finset {x : Site L // x ∈ A_kept}, ∫ u, (b u S) ^ 2 ∂μ) =
        ∑ S ∈ univ.filter keep,
          ∫ ξ, (∫ U_G,
            ((innerState (applyG U_G (ψ_cond ξ))
              (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
            ∂circuitHaar ↥G_all) ∂μ₀ := by
  intro V_union A_kept E_sites G_all gList_all applyG m_in
  -- Pull causal decomposition, exterior kernel properties, and exact quantum identities!
  let G_term := tdGTerm (d := d) M_sites V_rect A_star
  let K_ext := tdKExt (d := d) M_sites V_rect A_star
  let p_ext := tdPExt (d := d) M_sites V_rect A_star
  let ψ_cond := tdPsiCond (d := d) M_sites V_rect A_star
  have happlyG_eq : applyG = applySub L d G_all := rfl
  obtain ⟨hdisj_AE, _, hGt_sub_G, _, _, _, _, _, _⟩ :=
    td_causal_facts (d := d) M_sites V_rect A_star hA_sub hsep
  obtain ⟨_, hp_ext_nn, hp_ext_sum, hp_ext_cont, _, hψ_cond_norm, hψ_cond_meas⟩ :=
    td_ext_props (d := d) M_sites V_rect A_star
  obtain ⟨hG_eq_Gt_expectZ, hseries_eq⟩ :=
    td_quantum_identities (d := d) M_sites V_rect A_star hA_sub hsep keep
  let Ξ := (↥K_ext → Gate EdgeSpace) × ({x : Site L // x ∈ E_sites} → Bool)
  let μ₀ : Measure Ξ := kernelMeasure (circuitHaar ↥K_ext) p_ext
  haveI hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_kernelMeasure (circuitHaar ↥K_ext) p_ext
      (fun z => (hp_ext_cont z).measurable) hp_ext_nn hp_ext_sum
  let splitE (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ E_sites} → Bool :=
    fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩
  let splitA (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ A_kept} → Bool :=
    fun v => z ⟨v.1, (mem_inter.mp v.2).2⟩
  -- Step 4: Package `(Ξ, μ₀, ψ_cond)` and verify `FlipLaw μ b`, `avgNorm ν_M m_in = avgNorm μ b`,
  -- and the squared-coefficient sum identity!
  refine ⟨Ξ, inferInstance, μ₀, hprob_μ₀, ψ_cond, hψ_cond_norm, hψ_cond_meas, ?_, ?_, ?_⟩
  · -- (1) `FlipLaw μ b`!
    dsimp only
    rw [happlyG_eq]
    exact td_flipLaw G_all A_kept keep μ₀ ψ_cond hψ_cond_norm hψ_cond_meas
  · -- (2) `avgNorm (circuitFlipMeasure L d M_sites) m_in = avgNorm μ b`!
    dsimp only
    let μ := μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
    let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
        Finset {x : Site L // x ∈ A_kept} → ℝ :=
      fun u S =>
        if keep S then
          (innerState (applyG u.2.1 (ψ_cond u.1))
            (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
        else 0
    -- Write both sides as the SAME iterated integral over `U_ext ~ circuitHaar K_ext`,
    -- `z_ext : E_sites → Bool`, `U_Gt ~ circuitHaar G_term`, `z_in ~ unifBool A_kept`!
    let innerVal (U_ext : ↥K_ext → Gate EdgeSpace) (z_ext : {x : Site L // x ∈ E_sites} → Bool)
        (U_Gt : ↥G_term → Gate EdgeSpace) (z_in : {x : Site L // x ∈ A_kept} → Bool) : ℝ :=
      |∑ S ∈ univ.filter keep,
        (innerState (applySub L d G_term U_Gt (ψ_cond (U_ext, z_ext)))
          (applyZ (S.image Subtype.val) (applySub L d G_term U_Gt (ψ_cond (U_ext, z_ext))))).re *
        character z_in S|
    have hinnerVal_bd : ∀ U_ext z_ext U_Gt z_in,
        |innerVal U_ext z_ext U_Gt z_in| ≤ (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} :=
      fun U_ext z_ext U_Gt z_in => by
        unfold innerVal; rw [abs_abs]
        exact abs_sum_expectZ_char_le keep _
          (applySub_normSq L d G_term U_Gt (ψ_cond (U_ext, z_ext)) (hψ_cond_norm _)) z_in
    -- Express LHS (`avgNorm ν_M m_in`) in terms of `innerVal`:
    have hlhs : avgNorm (circuitFlipMeasure L d M_sites) m_in =
        ∫ U_ext, (∑ z_ext, p_ext U_ext z_ext *
          ∫ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept})
            ∂circuitHaar ↥G_term) ∂circuitHaar ↥K_ext := by
      unfold avgNorm circuitFlipMeasure
      have hflip_in : FlipLaw (circuitFlipMeasure L d M_sites) m_in :=
        flip_scaled (circuitSignedWalsh_flipLaw L d M_sites) _
      have hint_lhs : Integrable (fun u => |series m_in u|)
          ((circuitHaar _).prod (unifBool _)) := (stat_int (flip_stat hflip_in)).abs
      rw [integral_prod _ hint_lhs]
      -- First integrate over `z : M_sites → Bool` using `E_sites ⊔ A_kept ⊔ (M_sites \ (E_sites ∪ A_kept))`!
      have hinner_z : ∀ U : Fin (circuitEdges L d).length → Gate EdgeSpace,
          (∫ z, |series m_in (U, z)| ∂unifBool {x : Site L // x ∈ M_sites}) =
          ∑ z_ext : {x : Site L // x ∈ E_sites} → Bool,
            p_ext (fun k => U k.1) z_ext *
            ∫ z_in, innerVal (fun k => U k.1) z_ext (fun k => U k.1) z_in
              ∂unifBool {x : Site L // x ∈ A_kept} := fun U => by
        rw [integral_unifBool]
        have hserU : ∀ z : {x : Site L // x ∈ M_sites} → Bool,
            series m_in (U, z) =
              (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
              p_ext (fun k => U k.1) (splitE z) *
              ∑ S ∈ univ.filter keep,
                (innerState (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE z)))
                  (applyZ (S.image Subtype.val)
                    (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE z))))).re *
                character (splitA z) S := hseries_eq U
        simp_rw [hserU]
        -- Partition `M_sites` into `E_sites`, `A_kept`, and `R_sites := M_sites \ (E_sites ∪ A_kept)`!
        let R_sites : Finset (Site L) := M_sites \ (E_sites ∪ A_kept)
        have hdisj_EA_R : Disjoint (E_sites ∪ A_kept) R_sites := disjoint_sdiff_self_right
        have hunion_M : E_sites ∪ A_kept ∪ R_sites = M_sites := by
          ext x
          simp only [R_sites, E_sites, A_kept, mem_union, mem_sdiff, mem_inter]
          tauto
        let eqvM : ({x : Site L // x ∈ M_sites} → Bool) ≃
            (({x : Site L // x ∈ E_sites} → Bool) × ({x : Site L // x ∈ A_kept} → Bool) ×
             ({x : Site L // x ∈ R_sites} → Bool)) := {
          toFun := fun z => (splitE z, splitA z, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩)
          invFun := fun ⟨zE, zA, zR⟩ v =>
            if hE : v.1 ∈ E_sites then zE ⟨v.1, hE⟩
            else if hA : v.1 ∈ A_kept then zA ⟨v.1, hA⟩
            else zR ⟨v.1, mem_sdiff.mpr ⟨v.2, by simp [hE, hA]⟩⟩
          left_inv := fun z => by
            funext v
            by_cases hE : v.1 ∈ E_sites
            · simp [splitE, hE]
            · by_cases hA : v.1 ∈ A_kept
              · simp [splitA, hE, hA]
              · simp [hE, hA]
          right_inv := fun ⟨zE, zA, zR⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext v; simp [splitE, v.2]
            · funext v
              have hnotE : v.1 ∉ E_sites := Finset.disjoint_left.mp hdisj_AE v.2
              simp [splitA, hnotE, v.2]
            · funext v
              have hnotEA := (mem_sdiff.mp v.2).2
              have hnotE : v.1 ∉ E_sites := fun h => hnotEA (mem_union_left _ h)
              have hnotA : v.1 ∉ A_kept := fun h => hnotEA (mem_union_right _ h)
              simp [hnotE, hnotA]
        }
        have hcard_M : Fintype.card {x : Site L // x ∈ M_sites} =
            Fintype.card {x : Site L // x ∈ E_sites} +
            Fintype.card {x : Site L // x ∈ A_kept} +
            Fintype.card {x : Site L // x ∈ R_sites} := by
          simp only [Fintype.card_coe]
          rw [← hunion_M, card_union_of_disjoint hdisj_EA_R, card_union_of_disjoint hdisj_AE.symm]
        rw [← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hsimpl : ∀ zE zA zR,
            |(2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
              p_ext (fun k => U k.1) (splitE (eqvM.symm (zE, zA, zR))) *
              ∑ S ∈ univ.filter keep,
                (innerState (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE (eqvM.symm (zE, zA, zR)))))
                  (applyZ (S.image Subtype.val)
                    (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE (eqvM.symm (zE, zA, zR))))))).re *
                character (splitA (eqvM.symm (zE, zA, zR))) S| =
            (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
              p_ext (fun k => U k.1) zE * innerVal (fun k => U k.1) zE (fun k => U k.1) zA := fun zE zA zR => by
          have hE_eq : splitE (eqvM.symm (zE, zA, zR)) = zE := by
            have := eqvM.apply_symm_apply (zE, zA, zR); exact congrArg Prod.fst this
          have hA_eq : splitA (eqvM.symm (zE, zA, zR)) = zA := by
            have := eqvM.apply_symm_apply (zE, zA, zR); exact congrArg (Prod.fst ∘ Prod.snd) this
          rw [hE_eq, hA_eq, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (hp_ext_nn _ _))]
        simp_rw [hsimpl, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul, ← Finset.mul_sum, integral_unifBool]
        conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun zE _ => ?_
        rw [hcard_M, pow_add, pow_add]
        push_cast
        have h2E : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} ≠ 0 := by positivity
        have h2A : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} ≠ 0 := by positivity
        have h2R : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ R_sites} ≠ 0 := by positivity
        field_simp [h2E, h2A, h2R]; ring
      simp_rw [hinner_z]
      -- Now split `circuitHaar (Fin (circuitEdges L d).length)` into `K_ext`, `G_term`, and the rest!
      have hdisj_KG : Disjoint K_ext G_term := disjoint_sdiff_self_left
      let RestG : Finset (Fin (circuitEdges L d).length) := univ \ (K_ext ∪ G_term)
      let eqvU : Fin (circuitEdges L d).length ≃ (↥K_ext ⊕ (↥G_term ⊕ ↥RestG)) := {
        toFun := fun k =>
          if h1 : k ∈ K_ext then Sum.inl ⟨k, h1⟩
          else if h2 : k ∈ G_term then Sum.inr (Sum.inl ⟨k, h2⟩)
          else Sum.inr (Sum.inr ⟨k, mem_sdiff.mpr ⟨mem_univ k, by simp [h1, h2]⟩⟩)
        invFun := fun s => match s with
          | Sum.inl k => k.1
          | Sum.inr (Sum.inl k) => k.1
          | Sum.inr (Sum.inr k) => k.1
        left_inv := fun k => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with k | (k | k)
          · simp [k.2]
          · have hnot : k.1 ∉ K_ext := Finset.disjoint_right.mp hdisj_KG k.2
            simp [hnot, k.2]
          · have hnot := (mem_sdiff.mp k.2).2
            have h1 : k.1 ∉ K_ext := fun h => hnot (mem_union_left _ h)
            have h2 : k.1 ∉ G_term := fun h => hnot (mem_union_right _ h)
            simp [h1, h2]
      }
      have hmp1 := measurePreserving_circuitHaar_equiv eqvU
      have hmp2 := measurePreserving_circuitHaar_sum (α := ↥K_ext) (β := ↥G_term ⊕ ↥RestG)
      have hmp3 := (MeasurePreserving.id (circuitHaar ↥K_ext)).prod (measurePreserving_circuitHaar_sum (α := ↥G_term) (β := ↥RestG))
      have hmp : MeasurePreserving
          (fun U : Fin (circuitEdges L d).length → Gate EdgeSpace =>
            ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1))))
          (circuitHaar (Fin (circuitEdges L d).length))
          ((circuitHaar ↥K_ext).prod ((circuitHaar ↥G_term).prod (circuitHaar ↥RestG))) := by
        have hcomp := hmp3.comp (hmp2.comp hmp1)
        have hfun : (fun U : Fin (circuitEdges L d).length → Gate EdgeSpace =>
            ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1)))) =
            (Prod.map id (fun U : (↥G_term ⊕ ↥RestG) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr))) ∘
            (fun U : (↥K_ext ⊕ (↥G_term ⊕ ↥RestG)) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr)) ∘
            (fun U b => U (eqvU.symm b)) := by
          funext U; apply Prod.ext; · funext k; rfl
          apply Prod.ext <;> funext k <;> rfl
        rw [hfun]; exact hcomp
      let F3 : ((↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace))) → ℝ :=
        fun p =>
          ∑ z_ext, p_ext p.1 z_ext *
            ∫ z_in, innerVal p.1 z_ext p.2.1 z_in ∂unifBool {x : Site L // x ∈ A_kept}
      have hF3_meas : Measurable F3 := by
        refine Finset.measurable_sum _ fun z_ext _ => ?_
        have hm1 : Measurable (fun p : (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)) =>
            p_ext p.1 z_ext) := (hp_ext_cont z_ext).measurable.comp measurable_fst
        have hst : ∀ x : Config (Site L), Measurable (fun p : (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)) =>
            applySub L d G_term p.2.1 (ψ_cond (p.1, z_ext)) x) := fun x =>
          measurable_applySub_comp
            (Ω := (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)))
            L d G_term (fun p => p.2.1) (measurable_fst.comp measurable_snd)
            (fun p => ψ_cond (p.1, z_ext))
            (fun y => ((hψ_cond_meas y).comp (measurable_id.prodMk measurable_const)).comp measurable_fst) x
        have hm2 : ∀ z_in, Measurable (fun p : (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)) =>
            innerVal p.1 z_ext p.2.1 z_in) := fun z_in => by
          unfold innerVal innerState applyZ
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
              (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).mul
              measurable_const)
        refine hm1.mul ?_
        simp_rw [integral_unifBool]
        exact measurable_const.mul (Finset.measurable_sum _ fun z_in _ => hm2 z_in)
      have hF3_bd : ∀ p, |F3 p| ≤ (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := fun ⟨U_ext, U_Gt, _⟩ => by
        dsimp only [F3]
        calc |∑ z_ext, p_ext U_ext z_ext * ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _|
            ≤ ∑ z_ext, |p_ext U_ext z_ext * ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ z_ext, p_ext U_ext z_ext * (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} :=
              sum_le_sum fun z_ext _ => by
                rw [abs_mul, abs_of_nonneg (hp_ext_nn _ _)]
                exact mul_le_mul_of_nonneg_left
                  (integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt))
                  (hp_ext_nn _ _)
          _ = (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by
              rw [← Finset.sum_mul, hp_ext_sum, one_mul]
      have hF3_int : Integrable F3 ((circuitHaar ↥K_ext).prod ((circuitHaar ↥G_term).prod (circuitHaar ↥RestG))) :=
        integrable_of_bounded_measurable hF3_meas hF3_bd
      have hmap_eq : (∫ U, F3 ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1)))
          ∂circuitHaar (Fin (circuitEdges L d).length)) =
          ∫ p, F3 p ∂((circuitHaar ↥K_ext).prod ((circuitHaar ↥G_term).prod (circuitHaar ↥RestG))) :=
        mp_integral_comp hmp hF3_meas
      have hrew_F3 : (∫ U, (∑ z_ext, p_ext (fun k => U k.1) z_ext *
          ∫ z_in, innerVal (fun k => U k.1) z_ext (fun k => U k.1) z_in ∂unifBool {x : Site L // x ∈ A_kept})
          ∂circuitHaar (Fin (circuitEdges L d).length)) =
          ∫ U, F3 ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1)))
          ∂circuitHaar (Fin (circuitEdges L d).length) := rfl
      rw [hrew_F3, hmap_eq, integral_prod _ hF3_int]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun U_ext => ?_
      have hm_Ugt : ∀ z_ext, Measurable (fun U_Gt : ↥G_term → Gate EdgeSpace =>
          p_ext U_ext z_ext * ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept}) :=
        fun z_ext => by
          refine measurable_const.mul ?_
          simp_rw [integral_unifBool]
          refine measurable_const.mul (Finset.measurable_sum _ fun z_in _ => ?_)
          unfold innerVal innerState applyZ
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
              (Complex.continuous_conj.comp (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x)).measurable.mul
                (measurable_const.mul (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x).measurable))).mul
              measurable_const)
      have h_fst := integral_prod_fst (μ := circuitHaar ↥G_term) (ν := circuitHaar ↥RestG)
        (Finset.measurable_sum univ fun z_ext _ => hm_Ugt z_ext)
      change (∫ q : (↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace), _ ∂_) = _
      rw [h_fst]
      rw [integral_finset_sum _ fun z_ext _ => ?_]
      · apply sum_congr rfl; intro z_ext _
        rw [integral_const_mul]
      · refine integrable_of_bounded_measurable (hm_Ugt z_ext) (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept}) ?_
        intro U_Gt
        have hle1 : p_ext U_ext z_ext ≤ 1 := by
          rw [← hp_ext_sum U_ext]
          exact single_le_sum (f := p_ext U_ext) (fun y _ => hp_ext_nn U_ext y) (mem_univ z_ext)
        rw [abs_mul, abs_of_nonneg (hp_ext_nn _ _)]
        calc p_ext U_ext z_ext * |∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _|
            ≤ 1 * (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} :=
              mul_le_mul hle1 (integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt))
                (abs_nonneg _) zero_le_one
          _ = (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := one_mul _
    -- Express RHS (`avgNorm μ b`) in terms of the EXACT SAME integral over `innerVal` using `hG_eq_Gt_expectZ`!
    have hrhs : avgNorm μ b =
        ∫ U_ext, (∑ z_ext, p_ext U_ext z_ext *
          ∫ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept})
            ∂circuitHaar ↥G_term) ∂circuitHaar ↥K_ext := by
      unfold avgNorm
      -- First rewrite `|series b (ξ, U_G, z_in)|` using `hG_eq_Gt_expectZ`!
      have hser_b : ∀ ξ U_G z_in,
          |series b (ξ, U_G, z_in)| =
          innerVal ξ.1 ξ.2 (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) z_in := fun ξ U_G z_in => by
        unfold series b innerVal
        rw [← Finset.sum_filter]
        refine congrArg abs (sum_congr rfl fun S _ => ?_)
        refine congrArg (· * character z_in S) ?_
        rw [happlyG_eq]
        exact hG_eq_Gt_expectZ U_G (ψ_cond ξ) (S.image Subtype.val) fun x hx => by
          rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
      simp_rw [hser_b]
      -- Split `μ = μ₀ × (circuitHaar G_all × unifBool A_kept)`, then split `G_all` into `G_term ⊔ (G_all \ G_term)`!
      let hG_split := measurePreserving_circuitHaar_partition (ι := ↥G_all) (fun k => k.1 ∈ G_term)
      let eGt : {k : ↥G_all // k.1 ∈ G_term} ≃ ↥G_term := {
        toFun := fun k => ⟨k.1.1, k.2⟩
        invFun := fun k => ⟨⟨k.1, hGt_sub_G k.2⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      have hmp_Gt : MeasurePreserving
          (fun U_G : ↥G_all → Gate EdgeSpace => (fun k : ↥G_term => U_G ⟨k.1, hGt_sub_G k.2⟩))
          (circuitHaar ↥G_all) (circuitHaar ↥G_term) := by
        have h1 := (measurePreserving_circuitHaar_equiv eGt).comp
          ((mp_fst_prob _ _).comp hG_split)
        have hfun : (fun U_G : ↥G_all → Gate EdgeSpace => (fun k : ↥G_term => U_G ⟨k.1, hGt_sub_G k.2⟩)) =
            (fun (f : {k : ↥G_all // k.1 ∈ G_term} → Gate EdgeSpace) k => f (eGt.symm k)) ∘
            Prod.fst ∘
            (fun U : ↥G_all → Gate EdgeSpace =>
              ((fun k : {k : ↥G_all // k.1 ∈ G_term} => U k.1),
               (fun k : {k : ↥G_all // ¬ k.1 ∈ G_term} => U k.1))) := by
          funext U_G k; rfl
        rw [hfun]; exact h1
      have hint_rhs : Integrable
          (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            innerVal u.1.1 u.1.2 (fun k => u.2.1 ⟨k.1, hGt_sub_G k.2⟩) u.2.2) μ := by
        refine integrable_of_bounded_measurable ?_ (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept})
          (fun ⟨ξ, U_G, z_in⟩ => hinnerVal_bd ξ.1 ξ.2 _ z_in)
        have hst : ∀ x : Config (Site L), Measurable
            (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
              applySub L d G_term (fun k => u.2.1 ⟨k.1, hGt_sub_G k.2⟩) (ψ_cond u.1) x) := fun x =>
          measurable_applySub_comp
            (Ω := Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool))
            L d G_term (fun u k => u.2.1 ⟨k.1, hGt_sub_G k.2⟩)
            (hmp_Gt.measurable.comp (measurable_fst.comp measurable_snd))
            (fun u => ψ_cond u.1) (fun y => (hψ_cond_meas y).comp measurable_fst) x
        unfold innerVal innerState applyZ
        refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
          (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
            (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).mul
            ((measurable_of_finite (fun z : {x : Site L // x ∈ A_kept} → Bool => character z S)).comp
              (measurable_snd.comp measurable_snd)))
      rw [integral_prod _ hint_rhs]
      have hinner_G : ∀ ξ : Ξ,
          (∫ q : (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool),
            innerVal ξ.1 ξ.2 (fun k => q.1 ⟨k.1, hGt_sub_G k.2⟩) q.2
            ∂((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))) =
          ∫ U_Gt, (∫ z_in, innerVal ξ.1 ξ.2 U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept})
            ∂circuitHaar ↥G_term := fun ξ => by
        have hcont_Gt : ∀ z_in, Continuous (fun U_Gt : ↥G_term → Gate EdgeSpace =>
            innerVal ξ.1 ξ.2 U_Gt z_in) := fun z_in => by
          unfold innerVal innerState applyZ
          refine continuous_abs.comp (continuous_finset_sum _ fun S _ =>
            (Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
              (Complex.continuous_conj.comp (continuous_applySub L d G_term (ψ_cond ξ) x)).mul
                (continuous_const.mul (continuous_applySub L d G_term (ψ_cond ξ) x)))).mul continuous_const)
        have hint_q : Integrable (fun q : (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            innerVal ξ.1 ξ.2 (fun k => q.1 ⟨k.1, hGt_sub_G k.2⟩) q.2)
            ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept})) :=
          integrable_of_bounded_measurable
            (measurable_prod_finite_right fun z_in => ((hcont_Gt z_in).measurable).comp hmp_Gt.measurable)
            (fun ⟨U_G, z_in⟩ => hinnerVal_bd ξ.1 ξ.2 _ z_in)
        rw [integral_prod _ hint_q]
        have hcont_int : Continuous (fun U_Gt : ↥G_term → Gate EdgeSpace =>
            ∫ z_in, innerVal ξ.1 ξ.2 U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept}) := by
          simp_rw [integral_unifBool]
          exact continuous_const.mul (continuous_finset_sum _ fun z_in _ => hcont_Gt z_in)
        exact mp_integral_comp hmp_Gt hcont_int.measurable
      simp_rw [hinner_G]
      -- Expand `∫ ξ, ... ∂μ₀` via `integral_kernelMeasure`!
      refine integral_kernelMeasure (circuitHaar ↥K_ext) p_ext
        (fun z => (hp_ext_cont z).measurable) hp_ext_nn hp_ext_sum ?_
        (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept}) ?_
      · intro z_ext
        have hst : ∀ x : Config (Site L), Measurable
            (fun p : (↥K_ext → Gate EdgeSpace) × (↥G_term → Gate EdgeSpace) =>
              applySub L d G_term p.2 (ψ_cond (p.1, z_ext)) x) := fun x =>
          measurable_applySub_comp
            (Ω := (↥K_ext → Gate EdgeSpace) × (↥G_term → Gate EdgeSpace))
            L d G_term Prod.snd measurable_snd
            (fun p => ψ_cond (p.1, z_ext))
            (fun y => ((hψ_cond_meas y).comp (measurable_id.prodMk measurable_const)).comp measurable_fst) x
        have hm_pair : Measurable (fun p : (↥K_ext → Gate EdgeSpace) × (↥G_term → Gate EdgeSpace) =>
            ∫ z_in, innerVal p.1 z_ext p.2 z_in ∂unifBool {x : Site L // x ∈ A_kept}) := by
          simp_rw [integral_unifBool]
          refine measurable_const.mul (Finset.measurable_sum _ fun z_in _ => ?_)
          unfold innerVal innerState applyZ
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
              (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).mul
              measurable_const)
        exact MeasureTheory.StronglyMeasurable.integral_prod_right hm_pair.stronglyMeasurable |>.measurable
      · intro U_ext z_ext
        have hnn : ∀ U_Gt, 0 ≤ ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept} :=
          fun _ => integral_nonneg fun _ => abs_nonneg _
        have hle_c : ∀ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept}) ≤
            (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := fun U_Gt => by
          have := integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt)
          rwa [abs_of_nonneg (hnn U_Gt)] at this
        rw [abs_of_nonneg (integral_nonneg hnn)]
        calc ∫ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _) ∂circuitHaar ↥G_term
            ≤ ∫ _U_Gt, ((2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept}) ∂circuitHaar ↥G_term := by
              refine integral_mono ?_ (integrable_const _) hle_c
              refine integrable_of_bounded_measurable ?_
                (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept})
                (fun U_Gt => integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt))
              simp_rw [integral_unifBool]
              refine measurable_const.mul (Finset.measurable_sum _ fun z_in _ => ?_)
              unfold innerVal innerState applyZ
              refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
                (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
                  (Complex.continuous_conj.comp (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x)).measurable.mul
                    (measurable_const.mul (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x).measurable))).mul
                  measurable_const)
          _ = (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by simp
    rw [hlhs, hrhs]
  · -- (3) `∑ S, ∫ u, (b u S)^2 ∂μ = ∑ S ∈ univ.filter keep, ∫ ξ, ∫ U_G, ⟨U_G ψ_cond ξ | Z_S | U_G ψ_cond ξ⟩^2`!
    dsimp only
    let μ := μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
    let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
        Finset {x : Site L // x ∈ A_kept} → ℝ :=
      fun u S =>
        if keep S then
          (innerState (applyG u.2.1 (ψ_cond u.1))
            (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
        else 0
    have hzero : ∀ S : Finset {x : Site L // x ∈ A_kept}, ¬ keep S → ∫ u, (b u S) ^ 2 ∂μ = 0 := fun S hS => by
      have : ∀ u, (b u S) ^ 2 = 0 := fun ⟨_, _, _⟩ => by simp [b, hS]
      simp [this]
    rw [← Finset.sum_subset (filter_subset _ _) (fun S _ hS => hzero S (fun hk => hS (mem_filter.mpr ⟨mem_univ S, hk⟩)))]
    apply sum_congr rfl; intro S hS
    have hk : keep S := (mem_filter.mp hS).2
    have hsq_eq : ∀ u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool),
        (b u S) ^ 2 =
        ((innerState (applyG u.2.1 (ψ_cond u.1))
          (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re) ^ 2 := fun ⟨ξ, U_G, z_in⟩ => by
      dsimp only [b]; rw [if_pos hk, mul_pow]
      have hch2 : character z_in S ^ 2 = 1 := by
        unfold character; rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun v _ => by cases z_in v <;> norm_num [signBit]
      rw [hch2, mul_one]
    simp_rw [hsq_eq]
    have hint_sq : Integrable (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
        ((innerState (applyG u.2.1 (ψ_cond u.1))
          (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re) ^ 2) μ := by
      refine integrable_of_bounded_measurable ?_ (C := 1) ?_
      · have hst : ∀ x : Config (Site L), Measurable
            (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
              applyG u.2.1 (ψ_cond u.1) x) := fun x => by
          rw [happlyG_eq]
          exact measurable_applySub_comp
            (Ω := Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool))
            L d G_all (fun u => u.2.1) (measurable_fst.comp measurable_snd)
            (fun u => ψ_cond u.1) (fun y => (hψ_cond_meas y).comp measurable_fst) x
        unfold innerState applyZ
        exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
          (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).pow_const 2
      · intro ⟨ξ, U_G, _⟩
        dsimp only
        rw [abs_of_nonneg (sq_nonneg _)]
        have hle1 := innerState_applyZ_abs_le_one (applyG U_G (ψ_cond ξ))
          (applySub_normSq L d G_all U_G (ψ_cond ξ) (hψ_cond_norm ξ)) (S.image Subtype.val)
        exact (sq_le_one_iff_abs_le_one _).mpr hle1
    rw [integral_prod _ hint_sq]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp only
    refine integral_prod_fst (μ := circuitHaar ↥G_all) (ν := unifBool {x : Site L // x ∈ A_kept})
      (f := fun U_G : ↥G_all → Gate EdgeSpace =>
        ((innerState (applyG U_G (ψ_cond ξ))
          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2) ?_
    unfold innerState applyZ
    exact (Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
      (Complex.continuous_conj.comp (continuous_applySub L d G_all (ψ_cond ξ) x)).mul
        (continuous_const.mul (continuous_applySub L d G_all (ψ_cond ξ) x)))).pow 2 |>.measurable

/-! ## 4. Concrete Heisenberg `HaarPass` and Single-Qubit Output Twirl on a Register `V` -/

/-- Action of a 2-qubit gate `U` on edge `e` of register `V`, tensored with identity on auxiliary `A`. -/
def applyGateAux {V A : Type} [DecidableEq V] (e : V × V) (U : Gate EdgeSpace)
    (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyGate e U (fun y => ψ y a) x

/-- Action of a list of 2-qubit gates on register `V` with auxiliary register `A`. -/
def applyGateListAux {V A : Type} [DecidableEq V] (gs : List (V × V × Gate EdgeSpace))
    (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyGateList gs (fun y => ψ y a) x

/-- Action of single-qubit unitaries `W : V → Gate Qubit` on register `V` with auxiliary `A`. -/
def applyAllSinglesAux {V A : Type} [DecidableEq V] [Fintype V] (W : V → Gate Qubit)
    (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyAllSingles W (fun y => ψ y a) x

theorem applyGateListAux_normSq {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (gs : List (V × V × Gate EdgeSpace)) (hprop : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (ψ : Config V → A → ℂ) :
    (∑ x, ∑ a, ‖applyGateListAux gs ψ x a‖ ^ 2) = ∑ x, ∑ a, ‖ψ x a‖ ^ 2 := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl; intro a _
  exact applyGateList_normSq gs hprop (fun y => ψ y a)

/-- Two-copy contraction on edge `e` (`e.1 ≠ e.2`) for an arbitrary test matrix
`M : Mat (EdgeSpace × EdgeSpace)` against `ρ = reduced ψ z` and Pauli string `p` off `e`! -/
def edgeTrace2 {V : Type} [DecidableEq V] [Fintype V]
    (ρ : Mat (Config V)) (p : Word V) (e : V × V) (M : Mat (EdgeSpace × EdgeSpace)) : ℂ :=
  ∑ x₁ : Config V, ∑ y₁ : Config V, ∑ x₂ : Config V, ∑ y₂ : Config V,
    ρ x₁ y₁ * ρ x₂ y₂ *
    (∏ v ∈ (univ.erase e.1).erase e.2,
      pauli (p v) (x₁ v) (y₁ v) * pauli (p v) (x₂ v) (y₂ v)) *
    M ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))

theorem edgeTrace2_add {V : Type} [DecidableEq V] [Fintype V]
    (ρ : Mat (Config V)) (p : Word V) (e : V × V) (M₁ M₂ : Mat (EdgeSpace × EdgeSpace)) :
    edgeTrace2 ρ p e (M₁ + M₂) = edgeTrace2 ρ p e M₁ + edgeTrace2 ρ p e M₂ := by
  unfold edgeTrace2
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem edgeTrace2_zero {V : Type} [DecidableEq V] [Fintype V]
    (ρ : Mat (Config V)) (p : Word V) (e : V × V) :
    edgeTrace2 ρ p e 0 = 0 := by
  unfold edgeTrace2; simp

/-- When `M = P ⊗ₖ P`, `edgeTrace2 ρ p e (P ⊗ₖ P)` factors as a square! -/
theorem edgeTrace2_kron_sq {V : Type} [DecidableEq V] [Fintype V]
    (ρ : Mat (Config V)) (p : Word V) (e : V × V) (P : Mat EdgeSpace) :
    edgeTrace2 ρ p e (P ⊗ₖ P) =
      (∑ x : Config V, ∑ y : Config V,
        ρ x y * (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (x v) (y v)) *
          P (x e.1, x e.2) (y e.1, y e.2)) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  unfold edgeTrace2
  simp only [Matrix.kroneckerMap_apply, Finset.prod_mul_distrib]
  apply sum_congr rfl; intro x₁ _
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro x₂ _
  rw [Finset.sum_mul_sum]
  apply sum_congr rfl; intro y₁ _
  apply sum_congr rfl; intro y₂ _
  ring

/-- Evaluating `edgeTrace2` on `pauli2 a ⊗ₖ pauli2 a` gives `(form ρ (writePair p e a)) ^ 2`! -/
theorem edgeTrace2_pauli2 {V : Type} [DecidableEq V] [Fintype V]
    (ρ : Mat (Config V)) (p : Word V) {e : V × V} (he : e.1 ≠ e.2) (a : PairLabel) :
    edgeTrace2 ρ p e (pauli2 a ⊗ₖ pauli2 a) = (form ρ (writePair p e a)) ^ 2 := by
  rw [edgeTrace2_kron_sq]
  congr 1
  unfold form stringEntry
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  have h1 : e.1 ∈ (univ : Finset V) := mem_univ e.1
  have h2 : e.2 ∈ (univ : Finset V).erase e.1 := mem_erase.mpr ⟨he.symm, mem_univ e.2⟩
  rw [← Finset.mul_prod_erase univ _ h1, ← Finset.mul_prod_erase (univ.erase e.1) _ h2]
  have hrest : (∏ v ∈ (univ.erase e.1).erase e.2, pauli (writePair p e a v) (x v) (y v)) =
      ∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (x v) (y v) :=
    prod_congr rfl fun v hv => by
      have hv2 := (mem_erase.mp hv).1
      have hv1 := (mem_erase.mp (mem_erase.mp hv).2).1
      simp [writePair, hv1, hv2]
  rw [hrest]
  simp only [writePair, ↓reduceIte, he.symm, pauli2, Matrix.kroneckerMap_apply]
  ring

/-- Evaluating `edgeTrace2 (reduced ψ z) p e` on `rotateCopies U (pauli2 (readPair p e) ⊗ₖ pauli2 (readPair p e))`
gives `(form (reduced (applyGateAux e U ψ) z) p) ^ 2`! -/
theorem edgeTrace2_rotateCopies {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (ψ : Config V → A → ℂ) (z : A → ℝ) (p : Word V) {e : V × V} (he : e.1 ≠ e.2)
    (U : Gate EdgeSpace) :
    edgeTrace2 (reduced ψ z) p e (rotateCopies U (pauli2 (readPair p e) ⊗ₖ pauli2 (readPair p e))) =
      (form (reduced (applyGateAux e U ψ) z) p) ^ 2 := by
  rw [copies_tensor, edgeTrace2_kron_sq]
  congr 1
  -- Show `form (reduced (applyGateAux e U ψ) z) p` equals the Heisenberg-conjugated expression!
  let Rest := {v : V // v ≠ e.1 ∧ v ≠ e.2}
  let embed (r : Rest → Qubit) (ab : EdgeSpace) : Config V :=
    fun v => if h1 : v = e.1 then ab.1 else if h2 : v = e.2 then ab.2 else r ⟨v, h1, h2⟩
  let eqv : ((Rest → Qubit) × EdgeSpace) ≃ Config V := {
    toFun := fun q => embed q.1 q.2
    invFun := fun x => (fun v => x v.1, (x e.1, x e.2))
    left_inv := fun ⟨r, a, b⟩ => by
      apply Prod.ext
      · funext v; simp [embed, v.2.1, v.2.2]
      · simp [embed, he.symm]
    right_inv := fun x => by
      funext v
      by_cases h1 : v = e.1
      · subst h1; simp [embed]
      · by_cases h2 : v = e.2
        · subst h2; simp [embed, h1]
        · simp [embed, h1, h2]
  }
  have hemb_upd : ∀ r ab c,
      Function.update (Function.update (embed r ab) e.2 c.2) e.1 c.1 = embed r c := fun r ab c => by
    funext v
    by_cases h1 : v = e.1
    · subst h1; simp [embed]
    · by_cases h2 : v = e.2
      · subst h2; simp [embed, h1]
      · simp [embed, h1, h2]
  have hemb_rest : ∀ r₁ r₂ ab₁ ab₂,
      (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (embed r₁ ab₁ v) (embed r₂ ab₂ v)) =
      ∏ v ∈ (univ.erase e.1).erase e.2,
        pauli (p v) (embed r₁ (0, 0) v) (embed r₂ (0, 0) v) := fun r₁ r₂ ab₁ ab₂ =>
    prod_congr rfl fun v hv => by
      have hv2 := (mem_erase.mp hv).1
      have hv1 := (mem_erase.mp (mem_erase.mp hv).2).1
      simp [embed, hv1, hv2]
  have hstr : ∀ x y : Config V,
      stringEntry p x y =
      (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (x v) (y v)) *
        pauli2 (readPair p e) (x e.1, x e.2) (y e.1, y e.2) := fun x y => by
    unfold stringEntry pauli2 readPair
    have h1 : e.1 ∈ (univ : Finset V) := mem_univ e.1
    have h2 : e.2 ∈ (univ : Finset V).erase e.1 := mem_erase.mpr ⟨he.symm, mem_univ e.2⟩
    rw [← Finset.mul_prod_erase univ _ h1, ← Finset.mul_prod_erase (univ.erase e.1) _ h2]
    simp only [Matrix.kroneckerMap_apply]; ring
  -- Reindex both sides over `((r₁, ab₁), (r₂, ab₂))` without splitting `EdgeSpace`!
  rw [← Equiv.sum_comp eqv]
  conv_lhs => arg 2; ext q₁; rw [← Equiv.sum_comp eqv]
  unfold form
  rw [← Equiv.sum_comp eqv]
  conv_rhs => arg 2; ext q₁; rw [← Equiv.sum_comp eqv]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext r₁; arg 2; ext ab₁; rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_rhs => arg 2; ext r₁; arg 2; ext ab₁; rw [Fintype.sum_prod_type]
  simp only [eqv, Equiv.coe_fn_mk]
  -- Swap sums so `r₁, r₂` are on the outside on both sides!
  conv_lhs => arg 2; ext r₁; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext r₁; arg 2; ext r₂; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext r₁; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext r₁; arg 2; ext r₂; rw [Finset.sum_comm]
  apply sum_congr rfl; intro r₁ _
  apply sum_congr rfl; intro r₂ _
  -- Now compare the inner double sums over `EdgeSpace × EdgeSpace` for fixed `r₁, r₂`!
  have he1 : ∀ r ab, embed r ab e.1 = ab.1 := fun _ _ => by simp [embed]
  have he2 : ∀ r ab, embed r ab e.2 = ab.2 := fun _ _ => by simp [embed, he.symm]
  simp_rw [hstr, hemb_rest, he1, he2]
  -- Pull out the common `∏ v ∉ {e.1, e.2}` factor on both sides!
  have hl_pull :
      (∑ c₂ : EdgeSpace, ∑ c₁ : EdgeSpace,
        reduced ψ z (embed r₁ c₁) (embed r₂ c₂) *
        (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (embed r₁ (0, 0) v) (embed r₂ (0, 0) v)) *
        conjugate U (pauli2 (readPair p e)) c₁ c₂) =
      (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (embed r₁ (0, 0) v) (embed r₂ (0, 0) v)) *
      ∑ c₁ : EdgeSpace, ∑ c₂ : EdgeSpace,
        reduced ψ z (embed r₁ c₁) (embed r₂ c₂) * conjugate U (pauli2 (readPair p e)) c₁ c₂ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_congr rfl; intro c₁ _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro c₂ _; ring
  have hr_pull :
      (∑ ab₂ : EdgeSpace, ∑ ab₁ : EdgeSpace,
        reduced (applyGateAux e U ψ) z (embed r₁ ab₁) (embed r₂ ab₂) *
        ((∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (embed r₁ (0, 0) v) (embed r₂ (0, 0) v)) *
          pauli2 (readPair p e) ab₁ ab₂)) =
      (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (embed r₁ (0, 0) v) (embed r₂ (0, 0) v)) *
      ∑ ab₁ : EdgeSpace, ∑ ab₂ : EdgeSpace,
        reduced (applyGateAux e U ψ) z (embed r₁ ab₁) (embed r₂ ab₂) *
          pauli2 (readPair p e) ab₁ ab₂ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_congr rfl; intro ab₁ _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro ab₂ _; ring
  rw [hl_pull, hr_pull]
  congr 1
  -- Pure 4×4 matrix algebra: `∑ c₁ c₂, ρ(c₁, c₂) * (U† P U)(c₁, c₂) = ∑ ab₁ ab₂, (U† ρ' ... )`!
  simp only [reduced, Matrix.of_apply, applyGateAux, applyGate, he1, he2, hemb_upd,
    conjugate, Matrix.mul_apply, Matrix.star_apply, star_sum, StarMul.star_mul]
  -- Expand both sides into the 5-fold sum over `(c₁, c₂, ab₁, ab₂, a)`!
  trans (∑ c₁ : EdgeSpace, ∑ c₂ : EdgeSpace, ∑ ab₁ : EdgeSpace, ∑ ab₂ : EdgeSpace, ∑ a : A,
    star (ψ (embed r₁ c₁) a) * ψ (embed r₂ c₂) a * (z a : ℂ) *
      star (U.val ab₁ c₁) * pauli2 (readPair p e) ab₁ ab₂ * U.val ab₂ c₂)
  · apply sum_congr rfl; intro c₁ _
    apply sum_congr rfl; intro c₂ _
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro ab₁ _
    apply sum_congr rfl; intro ab₂ _
    apply sum_congr rfl; intro a _
    ring
  · symm
    trans (∑ ab₁ : EdgeSpace, ∑ ab₂ : EdgeSpace, ∑ c₁ : EdgeSpace, ∑ c₂ : EdgeSpace, ∑ a : A,
      star (ψ (embed r₁ c₁) a) * ψ (embed r₂ c₂) a * (z a : ℂ) *
        star (U.val ab₁ c₁) * pauli2 (readPair p e) ab₁ ab₂ * U.val ab₂ c₂)
    · apply sum_congr rfl; intro ab₁ _
      apply sum_congr rfl; intro ab₂ _
      rcases ab₁ with ⟨a1, b1⟩; rcases ab₂ with ⟨a2, b2⟩
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro c₁ _
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro c₂ _
      apply sum_congr rfl; intro a _
      ring
    · conv_lhs => arg 2; ext ab₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro c₁ _
      conv_lhs => arg 2; ext ab₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]

/-- Apply the first `m ≤ gList.length` gates of `gList` with gate tuple `U : Fin m → Gate EdgeSpace`. -/
def applyPrefixAux {V A : Type} [DecidableEq V] (gList : List (V × V)) (m : ℕ) (hm : m ≤ gList.length)
    (U : Fin m → Gate EdgeSpace) (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  applyGateListAux ((List.finRange m).map fun j =>
    let ed := gList.get ⟨j.1, lt_of_lt_of_le j.2 hm⟩
    (ed.1, ed.2, U j)) ψ

theorem applyPrefixAux_succ {V A : Type} [DecidableEq V] (gList : List (V × V)) (m : ℕ)
    (hm : m + 1 ≤ gList.length) (U : Fin (m + 1) → Gate EdgeSpace) (ψ : Config V → A → ℂ) :
    applyPrefixAux gList (m + 1) hm U ψ =
      applyGateAux (gList.get ⟨m, hm⟩) (U (Fin.last m))
        (applyPrefixAux gList m (Nat.le_of_succ_le hm) (fun j => U j.castSucc) ψ) := by
  funext x a
  unfold applyPrefixAux applyGateListAux applyGateAux
  have hlist : ((List.finRange (m + 1)).map fun j =>
        let ed := gList.get ⟨j.1, lt_of_lt_of_le j.2 hm⟩
        (ed.1, ed.2, U j)) =
      ((List.finRange m).map fun j =>
        let ed := gList.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩
        (ed.1, ed.2, U j.castSucc)) ++
      [(gList.get ⟨m, hm⟩ |>.1, gList.get ⟨m, hm⟩ |>.2, U (Fin.last m))] := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp; exact him)]
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    · have hi_eq : i = m := by simp at hi1; omega
      subst hi_eq
      rw [List.getElem_append_right (by simp)]
      simp [Fin.last]
  rw [hlist, applyGateList, List.foldl_append]
  rfl

/-- **Concrete `HaarPass` Construction for a Serialized Heisenberg Gate List!**
Given a list `gList : List (V × V)` of proper edges (Schrödinger order) of length `t`,
let `e j` (`j < t`) be the reversed (Heisenberg) edge list `gList.reverse`, and define
`heisAvg ψ z gList k p` as the expectation of `(form (reduced (U_{gList.take (t - k)} ψ) z) p).re ^ 2`
over `ξ ~ μ₀` and `U ~ circuitHaar (Fin (t - k))`.
Then:
1. At `k = t`: `heisAvg ψ z gList t p = ∫ ξ, measuredSquare ψ z p ξ ∂μ₀`.
2. For every `k < t`: `HaarPass {e k} (heisAvg ψ z gList k) (heisAvg ψ z gList (k + 1))`! -/
def heisAvg {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    (ψ : Ξ → Config V → A → ℂ) (z : A → ℝ)
    (gList : List (V × V)) (k : ℕ) (p : Word V) : ℝ :=
  ∫ ξ, (∫ U : Fin (gList.length - k) → Gate EdgeSpace,
    (form (reduced (applyPrefixAux gList (gList.length - k) (Nat.sub_le _ _) U (ψ ξ)) z) p).re ^ 2
    ∂circuitHaar (Fin (gList.length - k))) ∂μ₀

theorem heisAvg_end {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (z : A → ℝ) (gList : List (V × V)) (p : Word V) :
    heisAvg μ₀ ψ z gList gList.length p = ∫ ξ, measuredSquare ψ z p ξ ∂μ₀ := by
  unfold heisAvg measuredSquare applyPrefixAux
  have h0 : gList.length - gList.length = 0 := Nat.sub_self _
  have hident : ∀ ξ, (fun U : Fin (gList.length - gList.length) → Gate EdgeSpace =>
      (form (reduced (applyGateListAux ((List.finRange (gList.length - gList.length)).map fun j =>
        let ed := gList.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
        (ed.1, ed.2, U j)) (ψ ξ)) z) p).re ^ 2) =
      fun _ => (form (reduced (ψ ξ) z) p).re ^ 2 := fun ξ => by
    funext U
    have hnil : ((List.finRange (gList.length - gList.length)).map fun j =>
        let ed := gList.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
        (ed.1, ed.2, U j)) = [] := by
      simp [h0]
    rw [hnil]; rfl
  simp_rw [hident]
  simp

private lemma pauli_norm_le_one (a : PLabel) (i j : Qubit) : ‖pauli a i j‖ ≤ 1 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]

private lemma measurable_applyPrefixAux {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (ψ : Ξ → Config V → A → ℂ)
    (hψ_meas : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (gList : List (V × V)) (m : ℕ) (hm : m ≤ gList.length) (x : Config V) (a : A) :
    Measurable (fun q : Ξ × (Fin m → Gate EdgeSpace) =>
      applyPrefixAux gList m hm q.2 (ψ q.1) x a) := by
  suffices ∀ (js : List (Fin m)) (x : Config V),
      Measurable (fun q : Ξ × (Fin m → Gate EdgeSpace) =>
        applyGateList (js.map fun j =>
          let ed := gList.get ⟨j.1, lt_of_lt_of_le j.2 hm⟩
          (ed.1, ed.2, q.2 j)) (fun y => ψ q.1 y a) x) by
    exact this (List.finRange m) x
  intro js
  induction js using List.reverseRecOn with
  | nil => intro x; exact (hψ_meas x a).comp measurable_fst
  | append_singleton js j ih =>
    intro x
    have hfold : ∀ q : Ξ × (Fin m → Gate EdgeSpace),
        applyGateList ((js ++ [j]).map fun i =>
          let ed := gList.get ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          (ed.1, ed.2, q.2 i)) (fun y => ψ q.1 y a) x =
        applyGate (gList.get ⟨j.1, lt_of_lt_of_le j.2 hm⟩) (q.2 j)
          (applyGateList (js.map fun i =>
            let ed := gList.get ⟨i.1, lt_of_lt_of_le i.2 hm⟩
            (ed.1, ed.2, q.2 i)) (fun y => ψ q.1 y a)) x := fun q => by
      simp [applyGateList, List.map_append, List.foldl_append]
    simp_rw [hfold]
    unfold applyGate
    refine Finset.measurable_sum _ fun c _ => ?_
    exact ((measurable_gateEntry j _ c).comp measurable_snd).mul (ih _)

private lemma normSq_applyPrefixAux {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (gList : List (V × V)) (hprop : ∀ e ∈ gList, e.1 ≠ e.2)
    (m : ℕ) (hm : m ≤ gList.length) (U : Fin m → Gate EdgeSpace)
    (φ : Config V → A → ℂ) (hn : ∑ x, ∑ a, ‖φ x a‖ ^ 2 = 1) :
    ∑ x, ∑ a, ‖applyPrefixAux gList m hm U φ x a‖ ^ 2 = 1 := by
  unfold applyPrefixAux
  rw [applyGateListAux_normSq _ _ φ, hn]
  intro g hg
  simp only [List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨j, rfl⟩
  exact hprop _ (List.get_mem _ _)

private lemma reduced_norm_le_one {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (φ : Config V → A → ℂ) (hn : ∑ x, ∑ a, ‖φ x a‖ ^ 2 = 1)
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1) (x y : Config V) :
    ‖reduced φ z x y‖ ≤ 1 := by
  have h1 := reduced_bound φ z hz x y
  have hmn : ∀ w : Config V, marginalNorm φ w ≤ 1 := fun w => by
    unfold marginalNorm; rw [Real.sqrt_le_one, ← hn]
    exact single_le_sum (f := fun w' : Config V => ∑ a : A, ‖φ w' a‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ w)
  exact h1.trans (mul_le_one₀ (hmn x) (Real.sqrt_nonneg _) (hmn y))

private lemma form_sq_bound {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (φ : Config V → A → ℂ) (hn : ∑ x, ∑ a, ‖φ x a‖ ^ 2 = 1)
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1) (q : Word V) :
    |(form (reduced φ z) q).re ^ 2| ≤ ((Fintype.card (Config V) : ℝ) ^ 2) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : |(form (reduced φ z) q).re| ≤ (Fintype.card (Config V) : ℝ) ^ 2 := by
    calc |(form (reduced φ z) q).re| ≤ ‖form (reduced φ z) q‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ x : Config V, ∑ y : Config V, ‖reduced φ z x y * stringEntry q x y‖ := by
          unfold form; exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _x : Config V, ∑ _y : Config V, (1 : ℝ) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
          rw [norm_mul]
          have hs : ‖stringEntry q x y‖ ≤ 1 := by
            unfold stringEntry; rw [norm_prod]
            exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun v _ => pauli_norm_le_one _ _ _
          exact mul_le_one₀ (reduced_norm_le_one φ hn z hz x y) (norm_nonneg _) hs
      _ = (Fintype.card (Config V) : ℝ) ^ 2 := by simp [sq]
  nlinarith [sq_abs (form (reduced φ z) q).re, abs_nonneg (form (reduced φ z) q).re]

private lemma edgeTrace2_re_integrable {V A Ω : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (st : Ω → Config V → A → ℂ) (hst_meas : ∀ x a, Measurable (fun ω => st ω x a))
    (hst_norm : ∀ ω, ∑ x, ∑ a, ‖st ω x a‖ ^ 2 = 1)
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1) (p : Word V) (e : V × V) (M : Mat (EdgeSpace × EdgeSpace)) :
    Integrable (fun ω => (edgeTrace2 (reduced (st ω) z) p e M).re) ν := by
  have hred_m : ∀ x y, Measurable (fun ω => reduced (st ω) z x y) := fun x y => by
    unfold reduced
    exact Finset.measurable_sum _ fun a _ =>
      ((Complex.continuous_conj.measurable.comp (hst_meas x a)).mul (hst_meas y a)).mul measurable_const
  have hmeas : Measurable (fun ω => (edgeTrace2 (reduced (st ω) z) p e M).re) := by
    unfold edgeTrace2
    exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x₁ _ =>
      Finset.measurable_sum _ fun y₁ _ => Finset.measurable_sum _ fun x₂ _ =>
      Finset.measurable_sum _ fun y₂ _ =>
        (((hred_m x₁ y₁).mul (hred_m x₂ y₂)).mul measurable_const).mul measurable_const)
  let C_M : ℝ := ∑ x₁ : Config V, ∑ y₁ : Config V, ∑ x₂ : Config V, ∑ y₂ : Config V,
    ‖M ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))‖
  refine integrable_of_bounded_measurable hmeas (C := C_M) fun ω => ?_
  calc |(edgeTrace2 (reduced (st ω) z) p e M).re|
      ≤ ‖edgeTrace2 (reduced (st ω) z) p e M‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ x₁ : Config V, ∑ y₁ : Config V, ∑ x₂ : Config V, ∑ y₂ : Config V,
        ‖reduced (st ω) z x₁ y₁ * reduced (st ω) z x₂ y₂ *
          (∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (x₁ v) (y₁ v) * pauli (p v) (x₂ v) (y₂ v)) *
          M ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))‖ := by
        unfold edgeTrace2
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)))
    _ ≤ C_M := sum_le_sum fun x₁ _ => sum_le_sum fun y₁ _ => sum_le_sum fun x₂ _ => sum_le_sum fun y₂ _ => by
        rw [norm_mul, norm_mul, norm_mul, norm_prod]
        have hpr : ∏ v ∈ (univ.erase e.1).erase e.2,
            ‖pauli (p v) (x₁ v) (y₁ v) * pauli (p v) (x₂ v) (y₂ v)‖ ≤ 1 :=
          Finset.prod_le_one (fun _ _ => norm_nonneg _) fun v _ => by
            rw [norm_mul]; exact mul_le_one₀ (pauli_norm_le_one _ _ _) (norm_nonneg _) (pauli_norm_le_one _ _ _)
        exact mul_le_of_le_one_left (norm_nonneg _)
          (mul_le_one₀ (mul_le_one₀ (reduced_norm_le_one (st ω) (hst_norm ω) z hz x₁ y₁) (norm_nonneg _)
            (reduced_norm_le_one (st ω) (hst_norm ω) z hz x₂ y₂))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hpr)

private lemma continuous_probe_edgeTrace2 {V A Ω : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (st : Ω → Config V → A → ℂ) (hst_meas : ∀ x a, Measurable (fun ω => st ω x a))
    (hst_norm : ∀ ω, ∑ x, ∑ a, ‖st ω x a‖ ^ 2 = 1)
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1) (p : Word V) (e : V × V) (a : PairLabel) :
    Continuous (fun U : Gate EdgeSpace =>
      ∫ ω, (edgeTrace2 (reduced (st ω) z) p e (rotateCopies U (pauli2 a ⊗ₖ pauli2 a))).re ∂ν) := by
  have hred_m : ∀ x y, Measurable (fun ω => reduced (st ω) z x y) := fun x y => by
    unfold reduced
    exact Finset.measurable_sum _ fun c _ =>
      ((Complex.continuous_conj.measurable.comp (hst_meas x c)).mul (hst_meas y c)).mul measurable_const
  have hrot_cont : ∀ i j : EdgeSpace × EdgeSpace,
      Continuous (fun U : Gate EdgeSpace => rotateCopies U (pauli2 a ⊗ₖ pauli2 a) i j) := fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ => by
    simp_rw [copies_tensor, Matrix.kroneckerMap_apply, conjugate, Matrix.mul_apply, Matrix.star_apply]
    have hent : ∀ r s : EdgeSpace, Continuous (fun U : Gate EdgeSpace => U.val r s) := fun r s =>
      (continuous_apply s).comp ((continuous_apply r).comp continuous_subtype_val)
    exact (continuous_finset_sum _ fun c _ => (continuous_finset_sum _ fun d _ =>
      (Complex.continuous_conj.comp (hent d i₁)).mul continuous_const).mul (hent c j₁)).mul
      (continuous_finset_sum _ fun c _ => (continuous_finset_sum _ fun d _ =>
        (Complex.continuous_conj.comp (hent d i₂)).mul continuous_const).mul (hent c j₂))
  let coeff (x₁ y₁ x₂ y₂ : Config V) (ω : Ω) : ℂ :=
    reduced (st ω) z x₁ y₁ * reduced (st ω) z x₂ y₂ *
    ∏ v ∈ (univ.erase e.1).erase e.2, pauli (p v) (x₁ v) (y₁ v) * pauli (p v) (x₂ v) (y₂ v)
  have hcoeff_bd : ∀ x₁ y₁ x₂ y₂ ω, ‖coeff x₁ y₁ x₂ y₂ ω‖ ≤ 1 := fun x₁ y₁ x₂ y₂ ω => by
    dsimp only [coeff]; rw [norm_mul, norm_mul, norm_prod]
    exact mul_le_one₀ (mul_le_one₀ (reduced_norm_le_one (st ω) (hst_norm ω) z hz x₁ y₁) (norm_nonneg _)
      (reduced_norm_le_one (st ω) (hst_norm ω) z hz x₂ y₂))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun v _ => by
        rw [norm_mul]; exact mul_le_one₀ (pauli_norm_le_one _ _ _) (norm_nonneg _) (pauli_norm_le_one _ _ _))
  have hcoeff_m : ∀ x₁ y₁ x₂ y₂, Measurable (coeff x₁ y₁ x₂ y₂) := fun x₁ y₁ x₂ y₂ =>
    ((hred_m x₁ y₁).mul (hred_m x₂ y₂)).mul measurable_const
  have hexp : ∀ U : Gate EdgeSpace,
      (∫ ω, (edgeTrace2 (reduced (st ω) z) p e (rotateCopies U (pauli2 a ⊗ₖ pauli2 a))).re ∂ν) =
      ∑ x₁ : Config V, ∑ y₁ : Config V, ∑ x₂ : Config V, ∑ y₂ : Config V,
        ((∫ ω, (coeff x₁ y₁ x₂ y₂ ω).re ∂ν) *
          (rotateCopies U (pauli2 a ⊗ₖ pauli2 a)
            ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))).re -
         (∫ ω, (coeff x₁ y₁ x₂ y₂ ω).im ∂ν) *
          (rotateCopies U (pauli2 a ⊗ₖ pauli2 a)
            ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))).im) := fun U => by
    set M := rotateCopies U (pauli2 a ⊗ₖ pauli2 a)
    have hterm_int : ∀ x₁ y₁ x₂ y₂ : Config V,
        Integrable (fun ω => (coeff x₁ y₁ x₂ y₂ ω *
          M ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))).re) ν :=
      fun x₁ y₁ x₂ y₂ => integrable_of_bounded_measurable
        (Complex.continuous_re.measurable.comp ((hcoeff_m x₁ y₁ x₂ y₂).mul measurable_const))
        (C := ‖M ((x₁ e.1, x₁ e.2), (x₂ e.1, x₂ e.2)) ((y₁ e.1, y₁ e.2), (y₂ e.1, y₂ e.2))‖) fun ω => by
          calc |(coeff x₁ y₁ x₂ y₂ ω * M _ _).re| ≤ ‖coeff x₁ y₁ x₂ y₂ ω * M _ _‖ := Complex.abs_re_le_norm _
            _ = ‖coeff x₁ y₁ x₂ y₂ ω‖ * ‖M _ _‖ := norm_mul _ _
            _ ≤ ‖M _ _‖ := mul_le_of_le_one_left (norm_nonneg _) (hcoeff_bd x₁ y₁ x₂ y₂ ω)
    unfold edgeTrace2
    simp_rw [Complex.re_sum]
    rw [integral_finset_sum _ fun x₁ _ => integrable_finset_sum _ fun y₁ _ =>
      integrable_finset_sum _ fun x₂ _ => integrable_finset_sum _ fun y₂ _ => hterm_int x₁ y₁ x₂ y₂]
    apply sum_congr rfl; intro x₁ _
    rw [integral_finset_sum _ fun y₁ _ => integrable_finset_sum _ fun x₂ _ =>
      integrable_finset_sum _ fun y₂ _ => hterm_int x₁ y₁ x₂ y₂]
    apply sum_congr rfl; intro y₁ _
    rw [integral_finset_sum _ fun x₂ _ => integrable_finset_sum _ fun y₂ _ => hterm_int x₁ y₁ x₂ y₂]
    apply sum_congr rfl; intro x₂ _
    rw [integral_finset_sum _ fun y₂ _ => hterm_int x₁ y₁ x₂ y₂]
    apply sum_congr rfl; intro y₂ _
    have hre_int : Integrable (fun ω => (coeff x₁ y₁ x₂ y₂ ω).re) ν :=
      integrable_of_bounded_measurable (Complex.continuous_re.measurable.comp (hcoeff_m x₁ y₁ x₂ y₂))
        (C := 1) fun ω => (Complex.abs_re_le_norm _).trans (hcoeff_bd x₁ y₁ x₂ y₂ ω)
    have him_int : Integrable (fun ω => (coeff x₁ y₁ x₂ y₂ ω).im) ν :=
      integrable_of_bounded_measurable (Complex.continuous_im.measurable.comp (hcoeff_m x₁ y₁ x₂ y₂))
        (C := 1) fun ω => (Complex.abs_im_le_norm _).trans (hcoeff_bd x₁ y₁ x₂ y₂ ω)
    simp_rw [Complex.mul_re]
    rw [integral_sub (hre_int.mul_const _) (him_int.mul_const _), integral_mul_const, integral_mul_const]
  simp_rw [hexp]
  exact continuous_finset_sum _ fun x₁ _ => continuous_finset_sum _ fun y₁ _ =>
    continuous_finset_sum _ fun x₂ _ => continuous_finset_sum _ fun y₂ _ =>
      (continuous_const.mul (Complex.continuous_re.comp (hrot_cont _ _))).sub
        (continuous_const.mul (Complex.continuous_im.comp (hrot_cont _ _)))

theorem heisAvg_haarPass {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1)
    (hψ_meas : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (gList : List (V × V)) (hprop : ∀ e ∈ gList, e.1 ≠ e.2)
    (k : ℕ) (hk : k < gList.length) :
    let e_k : V × V := gList.get ⟨gList.length - 1 - k, by omega⟩
    HaarPass {e_k} (heisAvg μ₀ ψ z gList k) (heisAvg μ₀ ψ z gList (k + 1)) := by
  intro e_k
  let m : ℕ := gList.length - (k + 1)
  have hm_succ : gList.length - k = m + 1 := by dsimp only [m]; omega
  have hm_le : m ≤ gList.length := Nat.sub_le _ _
  have hm1_le : m + 1 ≤ gList.length := by dsimp only [m]; omega
  have he_k_eq : e_k = gList.get ⟨m, hm1_le⟩ := by
    dsimp only [e_k]; congr 1; exact Fin.ext (by dsimp only [m]; omega)
  have he_k_prop : e_k.1 ≠ e_k.2 := hprop e_k (List.get_mem _ _)
  let st : Ξ × (Fin m → Gate EdgeSpace) → Config V → A → ℂ :=
    fun q => applyPrefixAux gList m hm_le q.2 (ψ q.1)
  have hst_meas : ∀ x a, Measurable (fun q => st q x a) :=
    measurable_applyPrefixAux ψ hψ_meas gList m hm_le
  have hst_norm : ∀ q, ∑ x, ∑ a, ‖st q x a‖ ^ 2 = 1 := fun q =>
    normSq_applyPrefixAux gList hprop m hm_le q.2 (ψ q.1) (hn q.1)
  have htr_int : ∀ (p : Word V) (M : Mat (EdgeSpace × EdgeSpace)),
      Integrable (fun q => (edgeTrace2 (reduced (st q) z) p e_k M).re)
        (μ₀.prod (circuitHaar (Fin m))) :=
    fun p M => edgeTrace2_re_integrable (μ₀.prod (circuitHaar (Fin m))) st hst_meas hst_norm z hz p e_k M
  let F (p : Word V) : MatrixTest EdgeSpace := {
    toFun := fun M => ∫ q, (edgeTrace2 (reduced (st q) z) p e_k M).re ∂(μ₀.prod (circuitHaar (Fin m)))
    map_zero' := by simp [edgeTrace2_zero]
    map_add' := fun M₁ M₂ => by
      simp_rw [edgeTrace2_add, Complex.add_re]
      exact integral_add (htr_int p M₁) (htr_int p M₂)
  }
  have hsq_re : ∀ (φ : Config V → A → ℂ) (q : Word V),
      (form (reduced φ z) q ^ 2).re = (form (reduced φ z) q).re ^ 2 := fun φ q => by
    conv_lhs => rw [form_real φ z q, ← Complex.ofReal_pow, Complex.ofReal_re]
  refine HaarPass.gate haarU4 e_k he_k_prop rfl F
    (fun p a => continuous_integrable_gateHaar
      (continuous_probe_edgeTrace2 (μ₀.prod (circuitHaar (Fin m))) st hst_meas hst_norm z hz p e_k a)) ?_ ?_
  · intro p
    let G : (Ξ × (Fin m → Gate EdgeSpace)) × Gate EdgeSpace → ℝ := fun r =>
      (form (reduced (applyGateAux e_k r.2 (st r.1)) z) p).re ^ 2
    have hG_eq_tr : ∀ q Ulast,
        G (q, Ulast) =
        (edgeTrace2 (reduced (st q) z) p e_k
          (rotateCopies Ulast (pauli2 (readPair p e_k) ⊗ₖ pauli2 (readPair p e_k)))).re := fun q Ulast => by
      dsimp only [G]
      rw [edgeTrace2_rotateCopies (st q) z p he_k_prop Ulast, hsq_re]
    have hG_meas : Measurable G := by
      have hent : ∀ a b : EdgeSpace, Measurable (fun U : Gate EdgeSpace => U.val a b) := fun a b => by
        have hc : Continuous (fun U : Gate EdgeSpace => U.val a b) :=
          (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
        exact hc.measurable
      have hst_app : ∀ x a, Measurable (fun r : (Ξ × (Fin m → Gate EdgeSpace)) × Gate EdgeSpace =>
          applyGateAux e_k r.2 (st r.1) x a) := fun x a => by
        unfold applyGateAux applyGate
        exact Finset.measurable_sum _ fun c _ =>
          ((hent (x e_k.1, x e_k.2) c).comp measurable_snd).mul ((hst_meas _ a).comp measurable_fst)
      unfold G form reduced
      exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
        Finset.measurable_sum _ fun y _ =>
          (Finset.measurable_sum _ fun a _ =>
            ((Complex.continuous_conj.measurable.comp (hst_app x a)).mul (hst_app y a)).mul measurable_const).mul
            measurable_const)).pow_const 2
    have hG_bd : ∀ q Ulast, |G (q, Ulast)| ≤ ((Fintype.card (Config V) : ℝ) ^ 2) ^ 2 := fun q Ulast => by
      refine form_sq_bound (applyGateAux e_k Ulast (st q)) ?_ z hz p
      have hn1 : ∑ x, ∑ a, ‖applyGateAux e_k Ulast (st q) x a‖ ^ 2 = ∑ x, ∑ a, ‖st q x a‖ ^ 2 := by
        rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        exact sum_congr rfl fun a _ => applyGate_normSq he_k_prop Ulast (fun y => st q y a)
      rw [hn1, hst_norm q]
    have hG_int : Integrable G ((μ₀.prod (circuitHaar (Fin m))).prod haarU4) :=
      integrable_of_bounded_measurable hG_meas fun ⟨q, Ulast⟩ => hG_bd q Ulast
    have hlhs : heisAvg μ₀ ψ z gList k p =
        ∫ ξ, (∫ Uprev, (∫ Ulast, G ((ξ, Uprev), Ulast) ∂haarU4) ∂circuitHaar (Fin m)) ∂μ₀ := by
      unfold heisAvg
      apply integral_congr_ae; refine Filter.Eventually.of_forall fun ξ => ?_
      let eCast : Fin (gList.length - k) ≃ Fin (m + 1) := finCongr hm_succ
      have hmp := (measurePreserving_circuitHaar_finSucc m).comp (measurePreserving_circuitHaar_equiv eCast)
      have hcomp_eq : ∀ U : Fin (gList.length - k) → Gate EdgeSpace,
          (form (reduced (applyPrefixAux gList (gList.length - k) (Nat.sub_le _ _) U (ψ ξ)) z) p).re ^ 2 =
          G ((ξ, (fun j : Fin m => U (eCast.symm j.castSucc))), U (eCast.symm (Fin.last m))) := fun U => by
        dsimp only [G, st]
        have h1 : applyPrefixAux gList (gList.length - k) (Nat.sub_le _ _) U (ψ ξ) =
            applyPrefixAux gList (m + 1) hm1_le (fun j => U (eCast.symm j)) (ψ ξ) := by
          funext x a; unfold applyPrefixAux applyGateListAux; congr 1
          refine List.ext_getElem (by simp [hm_succ]) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          have hidx : eCast.symm ⟨i, by simp at hi2; exact hi2⟩ = ⟨i, by simp at hi1; exact hi1⟩ := by
            ext; simp [eCast]
          rw [hidx]
        rw [h1, applyPrefixAux_succ, he_k_eq]
      simp_rw [hcomp_eq]
      have hpair_meas : Measurable (fun r : (Fin m → Gate EdgeSpace) × Gate EdgeSpace =>
          (((ξ, r.1), r.2) : (Ξ × (Fin m → Gate EdgeSpace)) × Gate EdgeSpace)) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      have hgSlice_meas : Measurable (fun r : (Fin m → Gate EdgeSpace) × Gate EdgeSpace =>
          G ((ξ, r.1), r.2)) := hG_meas.comp hpair_meas
      have hinner_int : Integrable (fun r : (Fin m → Gate EdgeSpace) × Gate EdgeSpace =>
          G ((ξ, r.1), r.2)) ((circuitHaar (Fin m)).prod haarU4) :=
        integrable_of_bounded_measurable hgSlice_meas fun ⟨Uprev, Ulast⟩ => hG_bd (ξ, Uprev) Ulast
      exact (mp_integral_comp hmp hgSlice_meas).trans (integral_prod _ hinner_int)
    rw [hlhs]
    have h1 : (∫ ξ, (∫ Uprev, (∫ Ulast, G ((ξ, Uprev), Ulast) ∂haarU4) ∂circuitHaar (Fin m)) ∂μ₀) =
        ∫ q, (∫ Ulast, G (q, Ulast) ∂haarU4) ∂(μ₀.prod (circuitHaar (Fin m))) :=
      (integral_prod _ hG_int.integral_prod_left).symm
    rw [h1, integral_integral_swap hG_int]
    apply integral_congr_ae; refine Filter.Eventually.of_forall fun Ulast => ?_
    dsimp only [probe, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply integral_congr_ae; refine Filter.Eventually.of_forall fun q => ?_
    exact hG_eq_tr q Ulast
  · intro p a
    dsimp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hrew : ∀ q, (edgeTrace2 (reduced (st q) z) p e_k (pauli2 a ⊗ₖ pauli2 a)).re =
        (form (reduced (st q) z) (writePair p e_k a)).re ^ 2 := fun q => by
      rw [edgeTrace2_pauli2 _ p he_k_prop a, hsq_re]
    simp_rw [hrew]
    have hint_m : Integrable (fun q => (form (reduced (st q) z) (writePair p e_k a)).re ^ 2)
        (μ₀.prod (circuitHaar (Fin m))) := by
      simpa only [← hrew] using htr_int p (pauli2 a ⊗ₖ pauli2 a)
    rw [integral_prod _ hint_m]
    rfl

theorem measuredSquare_integrable {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1)
    (hψ_meas : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1) (p : Word V) :
    Integrable (measuredSquare ψ z p) μ₀ := by
  refine integrable_of_bounded_measurable ?_ (C := ((Fintype.card (Config V) : ℝ) ^ 2) ^ 2) ?_
  · unfold measuredSquare form reduced
    refine (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => ?_)).pow_const 2
    refine (Finset.measurable_sum _ fun a _ => ?_).mul measurable_const
    exact ((Complex.continuous_conj.measurable.comp (hψ_meas x a)).mul (hψ_meas y a)).mul measurable_const
  · intro ξ
    unfold measuredSquare
    rw [abs_of_nonneg (sq_nonneg _)]
    have hmn : ∀ w : Config V, marginalNorm (ψ ξ) w ≤ 1 := fun w => by
      unfold marginalNorm; rw [Real.sqrt_le_one, ← hn ξ]
      exact single_le_sum (f := fun w' : Config V => ∑ a : A, ‖ψ ξ w' a‖ ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ w)
    have hpauli_bd : ∀ (a : PLabel) (i j : Qubit), ‖pauli a i j‖ ≤ 1 := fun a i j => by
      fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
    have h1 : |(form (reduced (ψ ξ) z) p).re| ≤ (Fintype.card (Config V) : ℝ) ^ 2 := by
      calc |(form (reduced (ψ ξ) z) p).re| ≤ ‖form (reduced (ψ ξ) z) p‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ x : Config V, ∑ y : Config V, ‖reduced (ψ ξ) z x y * stringEntry p x y‖ := by
            unfold form
            exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _x : Config V, ∑ _y : Config V, (1 : ℝ) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [norm_mul]
            have hr := (reduced_bound (ψ ξ) z hz x y).trans (mul_le_one₀ (hmn x) (Real.sqrt_nonneg _) (hmn y))
            have hs : ‖stringEntry p x y‖ ≤ 1 := by
              unfold stringEntry; rw [norm_prod]
              exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun v _ => hpauli_bd _ _ _
            exact mul_le_one₀ hr (norm_nonneg _) hs
        _ = (Fintype.card (Config V) : ℝ) ^ 2 := by simp [sq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Config V) : ℝ) ^ 2)]; exact h1)

/-! ## 5. Single-Qubit Output Twirl (`output_twirl_selected`) -/

/-- Canonical Pauli-`Z` word supported on `S : Finset V`: `3` (`Z`) on `S`, `0` (`I`) outside `S`. -/
def wordZ {V : Type} [DecidableEq V] (S : Finset V) : Word V :=
  fun v => if v ∈ S then 3 else 0

/-- Symmetry of unitary conjugation `FinalLayer.related`. -/
theorem related_symm {D : Type} [Fintype D] [DecidableEq D] {P Q : Mat D}
    (h : related P Q) : related Q P := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨U⁻¹, ?_⟩
  change star (U⁻¹ : Gate D).val * (star U.val * P * U.val) * (U⁻¹ : Gate D).val = P
  have h1 : (U⁻¹ : Gate D).val = star U.val := rfl
  rw [h1, star_star, ← mul_assoc, ← mul_assoc, (unitary.mem_iff.mp U.prop).2, one_mul,
    mul_assoc, (unitary.mem_iff.mp U.prop).2, mul_one]

/-- Every non-identity single-qubit Pauli `a ≠ 0` is unitarily conjugate to `Z = pauli 3`! -/
theorem exists_pauli3_to (a : PLabel) (ha : a ≠ 0) :
    ∃ W : Gate Qubit, conjugate W (pauli 3) = pauli a :=
  related_trans (pauli_orbit 3 (by decide)) (related_symm (pauli_orbit a ha))

/-- Applying `applyAllSinglesAux W` conjugates a Pauli word `q` in `form (reduced · z)`! -/
theorem form_reduced_applyAllSinglesAux {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (W : V → Gate Qubit) (ψ : Config V → A → ℂ) (z : A → ℝ) (q p : Word V)
    (hconj : ∀ v : V, conjugate (W v) (pauli (q v)) = pauli (p v)) :
    form (reduced (applyAllSinglesAux W ψ) z) q = form (reduced ψ z) p := by
  unfold form reduced
  simp only [Matrix.of_apply, applyAllSinglesAux, applyAllSingles_apply, star_sum, StarMul.star_mul,
    star_prod, Finset.sum_mul, Finset.mul_sum]
  -- Expand into a 5-fold sum over `(x, y, a, b, c)` and perform the `(x, y)` sum first!
  have hlhs :
      (∑ x : Config V, ∑ y : Config V, ∑ a : A,
        ∑ b : Config V, ∑ c : Config V,
          (∏ v : V, star ((W v).val (x v) (b v))) * star (ψ b a) *
          ((∏ v : V, (W v).val (y v) (c v)) * ψ c a) * (z a : ℂ) * stringEntry q x y) =
      ∑ b : Config V, ∑ c : Config V, ∑ a : A,
        star (ψ b a) * ψ c a * (z a : ℂ) *
        (∑ x : Config V, ∑ y : Config V,
          ∏ v : V, star ((W v).val (x v) (b v)) * pauli (q v) (x v) (y v) * (W v).val (y v) (c v)) := by
    have hrearr : ∀ x y a b c,
        (∏ v : V, star ((W v).val (x v) (b v))) * star (ψ b a) *
          ((∏ v : V, (W v).val (y v) (c v)) * ψ c a) * (z a : ℂ) * stringEntry q x y =
        (star (ψ b a) * ψ c a * (z a : ℂ)) *
          (∏ v : V, star ((W v).val (x v) (b v)) * pauli (q v) (x v) (y v) * (W v).val (y v) (c v)) := by
      intro x y a b c
      unfold stringEntry
      simp only [Finset.prod_mul_distrib]
      ring
    simp_rw [hrearr]
    -- Commute `(x, y)` inside `(b, c, a)`!
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext x; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext x; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro x _
    rw [Finset.mul_sum]
  -- Match LHS directly to the 5-fold sum with `star (ψ b a) * ∏ ...`:
  have hl_expand :
      (∑ x : Config V, ∑ y : Config V, ∑ a : A, ∑ c : Config V, ∑ b : Config V,
        (star (ψ b a) * ∏ v : V, star ((W v).val (x v) (b v))) *
          ((∏ v : V, (W v).val (y v) (c v)) * ψ c a) * (z a : ℂ) * stringEntry q x y) =
      (∑ x : Config V, ∑ y : Config V, ∑ a : A, ∑ b : Config V, ∑ c : Config V,
        (∏ v : V, star ((W v).val (x v) (b v))) * star (ψ b a) *
          ((∏ v : V, (W v).val (y v) (c v)) * ψ c a) * (z a : ℂ) * stringEntry q x y) := by
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    ring
  rw [hl_expand, hlhs]
  -- Now evaluate the inner `(x, y)` sum via `Fintype.prod_sum`!
  have hxy : ∀ b c : Config V,
      (∑ x : Config V, ∑ y : Config V,
        ∏ v : V, star ((W v).val (x v) (b v)) * pauli (q v) (x v) (y v) * (W v).val (y v) (c v)) =
      stringEntry p b c := fun b c => by
    have hprod : ∀ v : V,
        (∑ i : Qubit, ∑ j : Qubit, star ((W v).val i (b v)) * pauli (q v) i j * (W v).val j (c v)) =
        pauli (p v) (b v) (c v) := fun v => by
      rw [← hconj v]
      unfold conjugate
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    unfold stringEntry
    simp_rw [← hprod]
    rw [Fintype.prod_sum]
    apply sum_congr rfl; intro x _
    rw [Fintype.prod_sum]
  simp_rw [hxy]

/-- Exact cardinality of `{p : Word V | wordSupport p = S}` is `3 ^ S.card`! -/
theorem card_words_with_support {V : Type} [DecidableEq V] [Fintype V] (S : Finset V) :
    (univ.filter fun p : Word V => wordSupport p = S).card = 3 ^ S.card := by
  let NZ := {a : PLabel // a ≠ 0}
  have hcard_NZ : Fintype.card NZ = 3 := by decide
  let toW (f : ↥S → NZ) : Word V := fun v => if h : v ∈ S then (f ⟨v, h⟩).1 else 0
  have hbij : (univ.filter fun p : Word V => wordSupport p = S).card = Fintype.card (↥S → NZ) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun f _ => toW f) ?_ ?_ ?_
    · intro f _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext v; simp only [wordSupport, mem_filter, mem_univ, true_and, toW]
      by_cases hv : v ∈ S
      · simp [hv, (f ⟨v, hv⟩).2]
      · simp [hv]
    · intro f₁ _ f₂ _ heq
      funext v
      have := congrFun heq v.1
      simp only [toW, v.2, ↓reduceDIte] at this
      exact Subtype.ext this
    · intro p hp
      have hsupp := (mem_filter.mp hp).2
      refine ⟨fun v => ⟨p v.1, by
        have hv : v.1 ∈ wordSupport p := by rw [hsupp]; exact v.2
        exact (mem_filter.mp hv).2⟩, mem_univ _, ?_⟩
      funext v; dsimp only [toW]
      by_cases hv : v ∈ S
      · simp [hv]
      · simp only [hv, ↓reduceDIte]
        exact Classical.byContradiction fun hne => hv (hsupp ▸ mem_filter.mpr ⟨mem_univ v, Ne.symm hne⟩)
  rw [hbij, Fintype.card_fun, hcard_NZ, Fintype.card_coe]

/-- Value of `relaxed U p` when `wordSupport p ⊆ U`: `(1 / 3) ^ (wordSupport p).card`! -/
theorem relaxed_eq_pow_of_sub {V : Type} [DecidableEq V] [Fintype V]
    {U : Finset V} {p : Word V} (hsub : wordSupport p ⊆ U) :
    relaxed U p = (1 / 3 : ℝ) ^ (wordSupport p).card := by
  unfold relaxed
  have hterm : ∀ v : V, relaxedSite (color U v) (p v) = if v ∈ wordSupport p then (1 / 3 : ℝ) else 1 := fun v => by
    by_cases hv : v ∈ wordSupport p
    · have hpne : p v ≠ 0 := (mem_filter.mp hv).2
      have hvU : v ∈ U := hsub hv
      simp [relaxedSite, color, hv, hpne, hvU]
    · have hp0 : p v = 0 := Classical.byContradiction fun hne => hv (mem_filter.mpr ⟨mem_univ v, hne⟩)
      simp [relaxedSite, hv, hp0]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **Concrete Single-Qubit Output Twirl Identity:**
If every wire `v : V` is touched by at least one proper gate in `gList : List (V × V)`,
then for any `family ⊆ U.powerset` whose members all satisfy `hitsAll marks`,
`∑ S ∈ family, heisAvg μ₀ ψ z gList 0 (wordZ S) = ∑ p, selected U marks family p * heisAvg μ₀ ψ z gList 0 p`! -/
theorem output_twirl_selected {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (z : A → ℝ)
    (gList : List (V × V)) (hprop : ∀ e ∈ gList, e.1 ≠ e.2)
    (htouch : ∀ v : V, (touchingIndices gList v).Nonempty)
    {r : ℕ} (U : Finset V) (marks : Fin r → Set (Set V))
    (family : Finset (Finset V))
    (hfam_sub : ∀ S ∈ family, S ⊆ U)
    (hfam_hits : ∀ S ∈ family, hitsAll marks S) :
    (∑ S ∈ family, heisAvg μ₀ ψ z gList 0 (wordZ S)) =
      ∑ p : Word V, selected U marks family p * heisAvg μ₀ ψ z gList 0 p := by
  -- Step 1: By `absorb_all_singles` + `measurePreserving_circuitHaar_leftMul`,
  -- `heisAvg μ₀ ψ z gList 0 p = heisAvg μ₀ ψ z gList 0 (wordZ (wordSupport p))` for EVERY `p : Word V`!
  have htwirl : ∀ p : Word V,
      heisAvg μ₀ ψ z gList 0 p = heisAvg μ₀ ψ z gList 0 (wordZ (wordSupport p)) := fun p => by
    -- Choose `W v : Gate Qubit` such that `conjugate (W v) (pauli (wordZ (wordSupport p) v)) = pauli (p v)`!
    have hexW : ∀ v : V, ∃ W : Gate Qubit, conjugate W (pauli (wordZ (wordSupport p) v)) = pauli (p v) := fun v => by
      by_cases hv : p v = 0
      · refine ⟨1, ?_⟩
        have hnot : v ∉ wordSupport p := fun h => (mem_filter.mp h).2 hv
        simp [wordZ, hnot, hv, conjugate, pauli_zero]
      · have hmem : v ∈ wordSupport p := mem_filter.mpr ⟨mem_univ v, hv⟩
        simpa only [wordZ, hmem, ↓reduceIte] using exists_pauli3_to (p v) hv
    choose W hW using hexW
    unfold heisAvg
    simp only [Nat.sub_zero]
    apply integral_congr_ae; refine Filter.Eventually.of_forall fun ξ => ?_
    let L : Fin gList.length → Gate EdgeSpace := absorbFactor gList htouch W
    have hmp := measurePreserving_circuitHaar_leftMul L
    have habsorb : ∀ U : Fin gList.length → Gate EdgeSpace,
        applyAllSinglesAux W (applyPrefixAux gList gList.length le_rfl U (ψ ξ)) =
        applyPrefixAux gList gList.length le_rfl (fun k => L k * U k) (ψ ξ) := fun U => by
      funext x a
      have h := absorb_all_singles gList hprop htouch W U (fun y => ψ ξ y a)
      exact congrFun h x
    have heq_integrand : ∀ U : Fin gList.length → Gate EdgeSpace,
        (form (reduced (applyPrefixAux gList gList.length le_rfl U (ψ ξ)) z) p).re ^ 2 =
        (form (reduced (applyPrefixAux gList gList.length le_rfl (fun k => L k * U k) (ψ ξ)) z)
          (wordZ (wordSupport p))).re ^ 2 := fun U => by
      rw [← habsorb U, form_reduced_applyAllSinglesAux W _ z (wordZ (wordSupport p)) p hW]
    simp_rw [heq_integrand]
    have hcont_U : Continuous (fun U : Fin gList.length → Gate EdgeSpace =>
        (form (reduced (applyPrefixAux gList gList.length le_rfl U (ψ ξ)) z) (wordZ (wordSupport p))).re ^ 2) := by
      have hst_cont : ∀ x a, Continuous (fun U : Fin gList.length → Gate EdgeSpace =>
          applyPrefixAux gList gList.length le_rfl U (ψ ξ) x a) := by
        suffices ∀ (js : List (Fin gList.length)) (x : Config V) (a : A),
            Continuous (fun U : Fin gList.length → Gate EdgeSpace =>
              applyGateList (js.map fun j => ((gList.get j).1, (gList.get j).2, U j))
                (fun y => ψ ξ y a) x) by
          intro x a; exact this (List.finRange gList.length) x a
        intro js
        induction js using List.reverseRecOn with
        | nil => intro x a; simpa [applyGateList] using continuous_const
        | append_singleton js j ih =>
          intro x a
          have hfold : ∀ U : Fin gList.length → Gate EdgeSpace,
              applyGateList ((js ++ [j]).map fun i => ((gList.get i).1, (gList.get i).2, U i))
                (fun y => ψ ξ y a) x =
              applyGate (gList.get j) (U j)
                (applyGateList (js.map fun i => ((gList.get i).1, (gList.get i).2, U i))
                  (fun y => ψ ξ y a)) x := fun U => by
            simp [applyGateList, List.map_append, List.foldl_append]
          simp_rw [hfold]
          exact continuous_applyGate _ (continuous_apply j) (ih · a) x
      unfold form reduced
      refine (Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
        continuous_finset_sum _ fun y _ => ?_)).pow 2
      exact (continuous_finset_sum _ fun a _ =>
        ((Complex.continuous_conj.comp (hst_cont x a)).mul (hst_cont y a)).mul continuous_const).mul
        continuous_const
    exact mp_integral_comp hmp hcont_U.measurable
  -- Step 2: Group the RHS sum by `S = wordSupport p ∈ family` and cancel `3^|S| * (1/3)^|S| = 1`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordSupport) (t := (univ : Finset (Finset V)))
    (fun _ _ => mem_univ _)]
  symm
  rw [← Finset.sum_subset (subset_univ family)]
  · apply sum_congr rfl; intro S hS
    have hterm : ∀ p ∈ univ.filter (fun p : Word V => wordSupport p = S),
        selected U marks family p * heisAvg μ₀ ψ z gList 0 p =
        (1 / 3 : ℝ) ^ S.card * heisAvg μ₀ ψ z gList 0 (wordZ S) := fun p hp => by
      have hsupp : wordSupport p = S := (mem_filter.mp hp).2
      unfold selected
      rw [hsupp, if_pos ⟨hS, hfam_hits S hS⟩, ← hsupp,
        relaxed_eq_pow_of_sub (hsupp.symm ▸ hfam_sub S hS), htwirl p, hsupp]
    rw [sum_congr rfl hterm, sum_const, card_words_with_support, nsmul_eq_mul, ← mul_assoc]
    have h1 : ((3 ^ S.card : ℕ) : ℝ) * (1 / 3 : ℝ) ^ S.card = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    rw [h1, one_mul]
  · intro S _ hnot
    refine sum_eq_zero fun p hp => ?_
    have hsupp : wordSupport p = S := (mem_filter.mp hp).2
    unfold selected
    rw [hsupp, if_neg (fun h => hnot h.1), zero_mul]

end
end Paper.Seeded.CircuitDisintegration
