import Paper.ReviewSlideCyclicProjection
import Paper.SquareFarBias

/-!
# When the S3 projection has positive Haar mean

For a cyclic order and any fixed output bases, the only obstruction is
an occupied cell missed by the measured set.  In the unitary ensemble
the identity gives strictly positive projected norm when a support
passes all the tests.  Continuity and full Haar support give positive
mean, which transfers to the physical special-unitary ensemble.
-/

set_option autoImplicit false

namespace Paper.OperationalWitness
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.CircuitDisintegration
open Paper.CycleCircuit Paper.SpecialUnitary
open Paper.ReviewSlide Paper.ReviewSlideCyclic
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

def Covered (P : Plan L d K r) (M : Finset (Site L)) : Prop :=
  ∀ i, ∀ u ∈ (P.box i).occupied, ∃ x : ↥M, siteCell L d K x.1 = u

theorem accepted_iff (P : Plan L d K r) (M : Finset (Site L)) :
    (∃ T : Finset ↥M, ∀ i, P.accepts M T i) ↔ Covered P M := by
  constructor
  · rintro ⟨T,hT⟩ i u hu
    obtain ⟨x,_,hx⟩ := (hT i u ((P.box i).sub hu)).mpr hu
    exact ⟨x,hx⟩
  · intro h
    refine ⟨univ.filter (fun x : ↥M => x.1 ∈ P.allowed), ?_⟩
    intro i u hu
    constructor
    · rintro ⟨x,hx,he⟩
      have hv : x.1 ∈ (P.box i).sites := by
        unfold Box.sites
        rw [physRect_eq_biUnion_cells (le_trans (by decide) P.regime.hd) P.regime.hK P.regime.hN]
        exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx).2
      have hij := P.unique hv ((P.box j).allowed_sub P.regime hj)
      subst j
      obtain ⟨v,ho,hv⟩ := mem_biUnion.mp hj
      exact ((mem_filter.mp hv).2.symm.trans he) ▸ ho
    · intro ho
      obtain ⟨x,hx⟩ := h i u ho
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,
        mem_biUnion.mpr ⟨u,ho,mem_filter.mpr ⟨mem_univ _,hx⟩⟩⟩⟩,hx⟩

private theorem zero_walsh (σ : ℕ → Fin 4) (d : ℕ) (M : Finset (Site L))
    (T : Finset ↥M) :
    signedWalsh (Plan.subLaw M (born σ L d 1)) (fun _ => false) T = 1 := by
  have hl (y : ↥M → Bool) :
      Plan.subLaw M (born σ L d 1) y = if y = (fun _ => false) then 1 else 0 := by
    unfold Plan.subLaw
    simp_rw [SquareFar.Scheduled.identity_probability]
    simp only [sum_ite_eq', mem_filter, mem_univ, true_and]
    apply if_congr _ rfl rfl
    exact ⟨fun h => funext (fun v => (h v).symm), fun h v => (congrFun h v).symm⟩
  unfold signedWalsh walsh
  simp [hl, character, signBit]

private theorem continuous_projection (σ : ℕ → Fin 4)
    (P : Plan L d K r) (M : Finset (Site L)) :
    Continuous (fun U => P.projectionL1 M (born σ L d U)) := by
  simp only [P.projectionL1_eq, familyL1, integral_unifBool]
  refine continuous_const.mul (continuous_finset_sum _ fun z _ => Continuous.abs ?_)
  refine continuous_finset_sum _ fun T _ => ?_
  split
  · unfold signedWalsh walsh Plan.subLaw
    refine Continuous.mul (continuous_finset_sum _ fun y _ => ?_) continuous_const
    exact Continuous.mul (continuous_finset_sum _ fun x _ => born_continuous σ L d x)
      continuous_const
  · exact continuous_const

private theorem identity_pos (σ : ℕ → Fin 4) (P : Plan L d K r)
    (M : Finset (Site L)) (h : Covered P M) :
    0 < P.projectionL1 M (born σ L d 1) := by
  obtain ⟨T,hT⟩ := (accepted_iff P M).mpr h
  rw [P.projectionL1_eq, familyL1, integral_unifBool]
  apply mul_pos (by positivity)
  refine sum_pos' (fun _ _ => abs_nonneg _) ⟨fun _ => false, mem_univ _, ?_⟩
  refine abs_pos.mpr (ne_of_gt (sum_pos' ?_ ⟨T, mem_univ _, ?_⟩))
  · intro R _
    rw [zero_walsh]
    split <;> norm_num
  · unfold Plan.accepts at hT
    rw [if_pos hT, zero_walsh]
    norm_num

/-- Exact nonvanishing criterion for the physical joint projection. -/
theorem positive_iff (S : Setup σ L d K r) (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    0 < (∫ U, familyL1 S.plan.box M (measurement σ L d W U) ∂productHaar (Index σ L d)) ↔
      Covered S.plan M := by
  constructor
  · intro hp
    by_contra hn
    have hzero (T : Finset ↥M) : ¬ ∀ i, S.plan.accepts M T i :=
      fun hT => hn ((accepted_iff S.plan M).mp ⟨T,hT⟩)
    unfold Plan.accepts at hzero
    simp only [familyL1, if_neg (hzero _), sum_const_zero, abs_zero, integral_zero,
      lt_self_iff_false] at hp
  · intro h
    haveI : (circuitHaar (Index σ L d)).IsOpenPosMeasure :=
      Measure.pi.isOpenPosMeasure (fun _ : Index σ L d => haarU4)
    obtain ⟨hi,he⟩ := S.averaged_projection M
    have hf := (S.physical_projection M W).2
    simp only [S.plan.projectionL1_eq] at hf
    rw [hf, ← he]
    refine integral_pos_of_integrable_nonneg_nonzero
      (continuous_projection σ S.plan M) hi ?_ (identity_pos σ S.plan M h).ne'
    exact fun _ => integral_nonneg (fun _ => abs_nonneg _)

/-- In particular no realizable rectangle family projects to zero on
average under measurement of the whole physical grid. -/
theorem full_positive (S : Setup σ L d K r) (W : Site L → Gate Qubit) :
    0 < (∫ U, familyL1 S.plan.box univ (measurement σ L d W U) ∂productHaar (Index σ L d)) := by
  apply (positive_iff S univ W).mpr
  intro i u hu
  let B := S.plan.box i
  have hc := mem_product.mp (B.sub hu)
  have hg := grid_mem.mpr ⟨(mem_Icc.mp hc.1).2.trans_lt B.hrM,
    (mem_Icc.mp hc.2).2.trans_lt B.hcM⟩
  have hd := S.plan.regime.hd
  have hn : 0 < (cellSites L d K u).card := lt_of_lt_of_le (by positivity)
    (cellSites_card_bounds (by omega) S.plan.regime.hK S.plan.regime.hN hg).1
  obtain ⟨x,hx⟩ := card_pos.mp hn
  exact ⟨⟨x,mem_univ _⟩,(mem_filter.mp hx).2⟩

end
end Paper.OperationalWitness
