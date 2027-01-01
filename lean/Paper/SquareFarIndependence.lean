import Paper.SquareFarGeometry
import Paper.SpecialUnitary
import Mathlib.Probability.Independence.Basic

/-!
# Independence over the gates

The two products in the proof of S8 have different origins. Here the
sample space consists of actual SU(4) gate assignments. We partition its
coordinates by gate index, prove independence for arbitrary measurable
functions of disjoint coordinate sets, and instantiate it with the
single-site noisy Born probabilities.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset MeasureTheory ProbabilityTheory FinalLayer Paper.Circuit Paper.SpecialUnitary
noncomputable section

section Pi

variable {ι α β : Type} [Fintype ι] [MeasurableSpace α] [Nonempty α]

/-- A function on a gate assignment depends only on a specified set of indices. -/
def OnKeys (S : Finset ι) (f : (ι → α) → β) : Prop :=
  ∀ x y, (∀ k ∈ S, x k = y k) → f x = f y

theorem integral_disjoint_pair (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Finset ι) {f g : (ι → α) → ℝ} (hf : OnKeys S f)
    (hg : ∀ x y, (∀ k ∉ S, x k = y k) → g x = g y) :
    (∫ x, f x * g x ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x ∂Measure.pi (fun _ => μ)) * ∫ x, g x ∂Measure.pi (fun _ => μ) := by
  classical
  let A := ↥S → α
  let B := {k : ι // k ∉ S} → α
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (fun k => k ∈ S)
  let F (a : A) := f (e.symm (a, fun _ => Classical.arbitrary α))
  let G (b : B) := g (e.symm (fun _ => Classical.arbitrary α, b))
  have hF (z : A × B) : f (e.symm z) = F z.1 := by
    apply hf
    intro k hk
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hk]
  have hG (z : A × B) : g (e.symm z) = G z.2 := by
    apply hg
    intro k hk
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hk]
  have mp := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (fun k => k ∈ S)).symm
  rw [← mp.integral_comp' (fun x => f x * g x), ← mp.integral_comp' f, ← mp.integral_comp' g]
  unfold e at hF hG
  simp_rw [hF, hG]
  rw [integral_prod_mul F G, integral_fun_fst F, integral_fun_snd G,
    measureReal_univ_eq_one, measureReal_univ_eq_one, one_smul, one_smul]

variable {τ : Type}

/-- Product of expectations for functions of pairwise disjoint gate sets. -/
theorem integral_prod_local (μ : Measure α) [IsProbabilityMeasure μ]
    (S : τ → Finset ι) (f : τ → (ι → α) → ℝ) (J : Finset τ)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ J, OnKeys (S i) (f i)) :
    (∫ x, ∏ i ∈ J, f i x ∂Measure.pi (fun _ => μ)) =
      ∏ i ∈ J, ∫ x, f i x ∂Measure.pi (fun _ => μ) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have hd' (a) (ha : a ∈ J) (b) (hb : b ∈ J) (hne : a ≠ b) :=
      hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hne
    have hf' (a) (ha : a ∈ J) := hf a (mem_insert_of_mem ha)
    have hg : ∀ x y, (∀ k ∉ S i, x k = y k) → (∏ j ∈ J, f j x) = ∏ j ∈ J, f j y := by
      intro x y he
      apply prod_congr rfl
      intro j hj
      apply hf' j hj
      intro k hk
      have h := hd i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))
      exact he _ (disjoint_right.mp h hk)
    simp_rw [prod_insert hi]
    rw [integral_disjoint_pair μ _ (hf i (mem_insert_self _ _)) hg, ih hd' hf']

/-- The measurable random variables themselves are mutually independent. -/
theorem independent_local [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : τ → Finset ι) (f : τ → (ι → α) → β)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i, OnKeys (S i) (f i)) (hm : ∀ i, Measurable (f i)) :
    iIndepFun f (Measure.pi fun _ => μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J sets hs
  let E (i : τ) := f i ⁻¹' sets i
  let X (i : τ) := (E i).indicator (1 : (ι → α) → ℝ)
  have he (i : τ) (hi : i ∈ J) : MeasurableSet (E i) := hm i (hs i hi)
  have hx (i : τ) : OnKeys (S i) (X i) := by
    intro x y h
    simp [X, E, Set.indicator, hf i x y h]
  have hp (x : ι → α) : (∏ i ∈ J, X i x) =
      (⋂ i ∈ J, E i).indicator (1 : (ι → α) → ℝ) x := by
    by_cases h : ∀ i ∈ J, x ∈ E i
    · rw [Set.indicator_of_mem (by simpa using h : x ∈ ⋂ i ∈ J, E i)]
      exact prod_eq_one fun i hi => Set.indicator_of_mem (h i hi) _
    · rw [Set.indicator_of_not_mem (by simpa using h : x ∉ ⋂ i ∈ J, E i)]
      push_neg at h
      obtain ⟨i,hi,hxi⟩ := h
      exact prod_eq_zero hi (Set.indicator_of_not_mem hxi _)
  have hi := integral_prod_local μ S X J (fun i _ j _ => hd i j) (fun i _ => hx i)
  simp_rw [hp] at hi
  have hmeas : MeasurableSet (⋂ i ∈ J, E i) := MeasurableSet.biInter J.countable_toSet he
  rw [integral_indicator_one hmeas] at hi
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)).mp
  rw [ENNReal.toReal_prod]
  refine hi.trans (prod_congr rfl fun i h => ?_)
  exact integral_indicator_one (he i h)

end Pi

scoped instance secondCountableSU4 : SecondCountableTopology SU4 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

variable {L d : ℕ}
abbrev Assignments (L d : ℕ) := Key L d → SU4

namespace Scheduled

abbrev Ensemble (σ : ℕ → Fin 4) (L d : ℕ) := CycleCircuit.Index σ L d → SU4

/-- Single-site zero probability for the actual SU(4) product ensemble. -/
def zeroProb (σ : ℕ → Fin 4) (d : ℕ) (γ : ℝ) (i : Site L) (U : Ensemble σ L d) : ℝ :=
  single (depol γ (CycleCircuit.born σ L d (embed U))) i false

theorem zeroProb_local (σ : ℕ → Fin 4) (d : ℕ) (γ : ℝ) (i : Site L) :
    OnKeys (keys σ d i) (zeroProb σ d γ i) := by
  intro U W h
  unfold zeroProb
  rw [single_depol (CycleCircuit.born_sum σ L d (embed U)),
    single_depol (CycleCircuit.born_sum σ L d (embed W))]
  rw [single_congr (U := embed U) (W := embed W) (i := i)
    (fun k hk => congrArg Subtype.val (h k hk))]

theorem continuous_zeroProb (σ : ℕ → Fin 4) (d : ℕ) (γ : ℝ) (i : Site L) :
    Continuous (zeroProb σ d γ i) := by
  have he : Continuous (embed (ι := CycleCircuit.Index σ L d)) :=
    continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)
  unfold zeroProb single depol push
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_finset_sum _ fun x _ =>
      ((CycleCircuit.born_continuous σ L d x).comp he).mul continuous_const).mul continuous_const

/-- Disjoint light cones give independent single-site probabilities over
the random circuit, separately from conditional independence at fixed U. -/
theorem zeroProb_independent (σ : ℕ → Fin 4) (γ : ℝ) {J : Finset (Site L)} (hj : Separated d J) :
    iIndepFun (fun i : ↥J => zeroProb σ d γ i.val) (productHaar (CycleCircuit.Index σ L d)) := by
  apply independent_local haarSU4 (fun i : ↥J => keys σ d i.val)
  · intro i j hne
    exact keys_disjoint (hj i i.property j j.property (fun e => hne (Subtype.ext e)))
  · intro i
    exact zeroProb_local _ _ _ _
  · intro i
    exact (continuous_zeroProb _ _ _ _).measurable

end Scheduled
end
end Paper.SquareFar
