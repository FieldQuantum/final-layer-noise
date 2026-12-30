import Paper.CyclePrecisionAccess
import Paper.CyclePrecisionFixed

/-!
# Measurable worst-case oracle error

Numerical inputs are countable, even allowing any dyadic denominator
and any encoding width. At each exact circuit take the supremum over
all legal answers. Its expectation controls the mean error without
assuming a measurable rule for resolving ties or choosing answers.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.OracleInput Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K M A : ℕ} {γ ε : ℝ}

theorem Supplied.iff {U : Gates σ L d} {z : Raw σ L d} {a : Dyad} :
    Supplied U γ A M z a ↔
    (∀ k, ValidCode (gateBits L d M+2) (U k) (z k)) ∧
    (∀ k, EncodedCode A (z k)) ∧ Valid (bits (L*L) M+1) γ a ∧ Encoded A a :=
  ⟨fun h => ⟨h.entries,h.lengths,h.noise,h.scalar⟩, fun h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem supplied_measurable (γ : ℝ) (A M : ℕ) (z : Raw σ L d) (a : Dyad) :
    MeasurableSet {S : Ensemble σ L d | Supplied (embed S) γ A M z a} := by
  simp only [Supplied.iff]
  rw [Set.setOf_and]
  exact (entries_measurable _ z).inter (MeasurableSet.const _)

abbrev Transcript (σ : ℕ → Fin 4) (L d : ℕ) := ℕ × Raw σ L d × Dyad

def contribution (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ)
    (u : Transcript σ L d) (S : Ensemble σ L d) := by
  classical
  exact if Supplied (embed S) γ u.1 M u.2.1 u.2.2
    then actualError hγ hγ' u.1 K M S u.2.1 u.2.2 else (0:ℝ)

/-- Supremum over every legal dyadic transcript, counting an illegal
one as zero. Only this scalar envelope is used for integration. -/
def worst (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) (S : Ensemble σ L d) :=
  ⨆ u, contribution hγ hγ' K M u S

theorem worst_measurable (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) :
    Measurable (worst (σ := σ) (L := L) (d := d) hγ hγ' K M) := by
  refine Measurable.iSup fun u => ?_
  classical
  exact Measurable.ite (supplied_measurable _ _ _ _ _)
    (actualError_measurable hγ hγ' _ _ _ measurable_const measurable_const) measurable_const

theorem majorant_nonneg (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) (S : Ensemble σ L d) :
    0 ≤ majorant σ L d K M γ S :=
  add_nonneg (sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
    (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))) (by positivity)

theorem contribution_bounds (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ)
    (u : Transcript σ L d) (S : Ensemble σ L d) :
    0 ≤ contribution hγ hγ' K M u S ∧
      contribution hγ hγ' K M u S ≤ majorant σ L d K M γ S := by
  unfold contribution
  split
  · exact ⟨actualError_nonneg hγ hγ' _ _ _ S _ _, actualError_le hγ hγ' K ‹_›⟩
  · exact ⟨le_rfl,majorant_nonneg hγ hγ' K M S⟩

theorem contribution_le_worst (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ)
    (u : Transcript σ L d) (S : Ensemble σ L d) :
    contribution hγ hγ' K M u S ≤ worst hγ hγ' K M S := by
  apply le_ciSup _ u
  refine ⟨majorant σ L d K M γ S, ?_⟩
  rintro _ ⟨v,rfl⟩
  exact (contribution_bounds hγ hγ' K M v S).2

theorem actualError_le_worst (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K : ℕ)
    {S : Ensemble σ L d} {z : Raw σ L d} {a : Dyad}
    (h : Supplied (embed S) γ A M z a) :
    actualError hγ hγ' A K M S z a ≤ worst hγ hγ' K M S := by
  apply le_trans _ (contribution_le_worst hγ hγ' K M (A,z,a) S)
  simp only [contribution,if_pos h,le_refl]

theorem Accuracy.worst_mean {hγ : 0 ≤ γ} {hγ' : γ ≤ 1}
    (h : Accuracy σ L d K M ε hγ hγ') :
    let μ := productHaar (Index σ L d)
    let W : Ensemble σ L d → ℝ := worst hγ hγ' K M
    Integrable W μ ∧ (∫ S, W S ∂μ) ≤ ε := by
  intro μ W
  have hu : W ≤ majorant σ L d K M γ := fun S =>
    Real.iSup_le (fun u => (contribution_bounds hγ hγ' K M u S).2)
      (majorant_nonneg hγ hγ' K M S)
  have hi : Integrable W μ := by
    refine h.1.1.mono' (worst_measurable hγ hγ' K M).aestronglyMeasurable
      (Filter.Eventually.of_forall fun S => ?_)
    have hp : 0 ≤ W S := (contribution_bounds hγ hγ' K M default S).1.trans
      (contribution_le_worst hγ hγ' K M default S)
    rw [Real.norm_of_nonneg hp]
    exact hu S
  exact ⟨hi,(integral_mono hi h.1.1 hu).trans h.1.2⟩

theorem Service.Model.error_le {S : Ensemble σ L d} {o : Service σ L d} {T j : ℕ}
    (h : o.Model (embed S) γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) :
    tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
      (o.distribution K M) ≤ worst hγ hγ' K M S := by
  rw [h.distribution_eq hγ hγ']
  exact actualError_le_worst hγ hγ' K (h.supplied M)

/-- A sufficient regularity condition for ordinary expectation of
the selected output error. Timing and field padding may still be
nonmeasurable, since neither affects this distribution. -/
structure Service.Regular (o : Ensemble σ L d → Service σ L d) : Prop where
  entries : ∀ k a b q p, Measurable (fun S => ((o S).entry k a b q p).data)
  rates : ∀ p, Measurable (fun S => ((o S).rate p).data)

theorem Service.Regular.transcript {o : Ensemble σ L d → Service σ L d}
    (h : Service.Regular o) (M : ℕ) :
    Measurable (fun S => (o S).transcript M) := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun a =>
    measurable_pi_lambda _ fun b => ?_
  exact (h.entries k a b false _).prodMk (h.entries k a b true _)

theorem Accuracy.service_mean {hγ : 0 ≤ γ} {hγ' : γ ≤ 1} {T j : ℕ}
    (h : Accuracy σ L d K M ε hγ hγ') {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hs : ∀ S, (o S).Model (embed S) γ T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
      ((o S).distribution K M)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε := by
  intro μ F
  have he : F = fun S => actualError hγ hγ' (allowance d T j (L*L) M) K M S
      ((o S).transcript M) ((o S).scalar M) := by
    funext S
    simp only [F,(hs S).distribution_eq hγ hγ',actualError]
  rw [he]
  exact h.2.2 _ _ (fun S => (o S).scalar M) (ho.transcript M)
    (ho.rates (bits (L*L) M+1)) (fun S => (hs S).supplied M)

end
end Paper.CyclePrecision
