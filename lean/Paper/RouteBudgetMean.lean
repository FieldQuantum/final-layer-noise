import Paper.RouteBudgetRecords
import Paper.CycleCircuitHaar

/-!
# Integration of the five implementation errors

Each numerical charge is integrated against exact circuits. Only the window
term requires an average estimate. The other four allowances hold individually
for each circuit with legal replies.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.OracleInput (bits gateBits rule)
open Paper.ReadoutSeeds (Table)

section Integration
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {F B W C D J : X → ℝ} {a ε : ℝ}

theorem tv_nonnegative {I : Type} [Fintype I] (p q : I → ℝ) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_measurable {I : Type} [Fintype I] {p q : X → I → ℝ}
    (hp : ∀ i, Measurable fun x => p x i) (hq : ∀ i, Measurable fun x => q x i) :
    Measurable fun x => tv (p x) (q x) :=
  (Finset.measurable_sum _ fun i _ =>
    continuous_abs.measurable.comp ((hp i).sub (hq i))).div measurable_const

/-- The order is basis, window, contraction, transition and local labels.
The basis allowance is zero for the specialized depolarizing program. -/
structure Allocation (μ : Measure X) (F B W C D J : X → ℝ) (a ε : ℝ) : Prop where
  pointwise : ∀ x, F x ≤ B x + W x + C x + D x + J x
  total : Integrable F μ
  basis : Integrable B μ ∧ (∫ x, B x ∂μ) ≤ a
  window : Integrable W μ ∧ (∫ x, W x ∂μ) ≤ ε/2
  contraction : Integrable C μ ∧ (∫ x, C x ∂μ) ≤ ε/4
  transition : Integrable D μ ∧ (∫ x, D x ∂μ) ≤ ε/8
  choices : Integrable J μ ∧ (∫ x, J x ∂μ) ≤ ε/16
  basis_le : a ≤ ε/16
  sum : (∫ x, F x ∂μ) ≤ (∫ x, B x ∂μ) + (∫ x, W x ∂μ) +
    (∫ x, C x ∂μ) + (∫ x, D x ∂μ) + (∫ x, J x ∂μ)

private theorem bounded_mean (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable F) (h : ∀ x, F x ∈ Set.Icc (0:ℝ) a) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ a := by
  have hi : Integrable F μ := by
    refine (integrable_const a).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (h x).1]
    exact (h x).2
  refine ⟨hi,(integral_mono hi (integrable_const a) (fun x => (h x).2)).trans_eq ?_⟩
  simp

theorem allocate
    (hf : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (hb : Measurable B) (hw : Integrable W μ) (hc : Measurable C)
    (hd : Measurable D) (hj : Measurable J)
    (ha : a ≤ ε/16) (hW : (∫ x, W x ∂μ) ≤ ε/2)
    (h : ∀ x, F x ≤ B x + W x + C x + D x + J x ∧
      B x ∈ Set.Icc (0:ℝ) a ∧ C x ∈ Set.Icc (0:ℝ) (ε/4) ∧
      D x ∈ Set.Icc (0:ℝ) (ε/8) ∧ J x ∈ Set.Icc (0:ℝ) (ε/16)) :
    Allocation μ F B W C D J a ε := by
  have hB := bounded_mean μ hb (fun x => (h x).2.1)
  have hC := bounded_mean μ hc (fun x => (h x).2.2.1)
  have hD := bounded_mean μ hd (fun x => (h x).2.2.2.1)
  have hJ := bounded_mean μ hj (fun x => (h x).2.2.2.2)
  have hi := (((hB.1.add hw).add hC.1).add hD.1).add hJ.1
  have hf' : Integrable F μ := by
    refine hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hp x)]
    exact (h x).1
  refine ⟨fun x => (h x).1,hf',hB,⟨hw,hW⟩,hC,hD,hJ,ha,?_⟩
  refine (integral_mono hf' hi (fun x => (h x).1)).trans_eq ?_
  rw [integral_add' (((hB.1.add hw).add hC.1).add hD.1) hJ.1,
    integral_add' ((hB.1.add hw).add hC.1) hD.1,integral_add' (hB.1.add hw) hC.1,
    integral_add' hB.1 hw]

omit [IsProbabilityMeasure μ] in
theorem Allocation.estimate (h : Allocation μ F B W C D J a ε) :
    (∫ x, F x ∂μ) ≤ a + ε/2 + ε/4 + ε/8 + ε/16 ∧
    a + ε/2 + ε/4 + ε/8 + ε/16 ≤ ε :=
  ⟨h.sum.trans (add_le_add (add_le_add (add_le_add (add_le_add h.basis.2 h.window.2)
    h.contraction.2) h.transition.2) h.choices.2),
    by linarith [h.basis_le,ReviewTensor.allocation ε]⟩

end Integration


section Charges
variable {L d : ℕ} {σ : ℕ → Fin 4} {g : ℝ}

theorem charges_nonneg (hg : g ∈ Set.Icc (0:ℝ) 1)
    (U : Gates σ L d) (ls : Table L) (r b w : ℕ) :
    let p := born σ L d U
    0 ≤ average g (contraction p ls r w) ∧
    0 ≤ average g (truncation p ls r b w) := by
  intro p
  have h (S : Finset (Site L)) : 0 ≤ maskWeight g S :=
    mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg (sub_nonneg.mpr hg.2) _)
  constructor <;> exact sum_nonneg fun S _ => mul_nonneg (h S)
    (sum_nonneg fun _ _ => sum_nonneg fun x _ =>
      mul_nonneg (born_nonneg σ L d U x) (tv_nonnegative _ _))

/-- Countable input words may be chosen measurably as a function of
the original gates. The exact measurement basis is held fixed. -/
theorem charges_measurable {X R : Type} [MeasurableSpace X] [MeasurableSpace R]
    [Countable R] [MeasurableSingletonClass R] {f : X → R} {U : X → Gates σ L d}
    (hf : Measurable f) (hu : Measurable U) (ls : R → Table L) (r b w : ℕ) (g : ℝ) :
    let p := fun s => born σ L d (U s)
    (Measurable fun s => average g (contraction (p s) (ls (f s)) r w)) ∧
    (Measurable fun s => average g (truncation (p s) (ls (f s)) r b w)) := by
  intro p
  have ht (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :
      Measurable fun s => transition (ls (f s)) r A i x :=
    (measurable_of_countable (fun z => transition (ls z) r A i x)).comp hf
  have hb {a : X → ℝ} (ha : Measurable a) (u : Bool) :
      Measurable fun s => bit (a s) u := by
    cases u
    · exact ha
    · exact measurable_const.sub ha
  constructor
  · refine Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun x _ =>
        ((born_continuous σ L d x).measurable.comp hu).mul ?_)
    exact tv_measurable (hb ((measurable_condFalseOn _ i x).comp hu)) (hb (ht _ i x))
  · refine Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun x _ =>
        ((born_continuous σ L d x).measurable.comp hu).mul ?_)
    exact tv_measurable (hb (ht _ i x))
      (hb ((measurable_of_countable (fun z => (rule (ls z) b).prob
        (retainedWindow (univ \ S) w i) i x)).comp hf))

end Charges
end
end Paper.RouteBudget
