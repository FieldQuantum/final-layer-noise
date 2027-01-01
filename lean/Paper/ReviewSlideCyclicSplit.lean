import Paper.ReviewSlideCyclicSeries

/-!
# Uniform projection and the physical exterior Born weights
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

open Paper.ReviewSlide.Cut (weight joint joint_le weight_nonneg)

namespace Record

variable (P : Plan L d K r) (M : Finset (Site L))

theorem uniform_parts (f : (↥(M \ P.region) → Bool) → (↥(P.kept M) → Bool) → ℝ) :
    (∫ z, f (exterior P M z) (inside P M z) ∂unifBool ↥M) =
      ∫ e, ∫ x, f e x ∂unifBool ↥(P.kept M) ∂unifBool ↥(M \ P.region) := by
  let E_sites := M \ P.region
  let A_kept := P.kept M
  have hdisj_AE := disjoint_parts P M
  simp only [integral_unifBool]
  let R_sites : Finset (Site L) := M \ (E_sites ∪ A_kept)
  have hdisj_EA_R : Disjoint (E_sites ∪ A_kept) R_sites := disjoint_sdiff_self_right
  have hunion_M : E_sites ∪ A_kept ∪ R_sites = M := by
    ext x
    simp only [R_sites, E_sites, A_kept, mem_union, mem_sdiff, mem_inter]
    tauto
  let eqvM : ({x : Site L // x ∈ M} → Bool) ≃
      (({x : Site L // x ∈ E_sites} → Bool) × ({x : Site L // x ∈ A_kept} → Bool) ×
       ({x : Site L // x ∈ R_sites} → Bool)) := {
    toFun := fun z => (exterior P M z, inside P M z, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩)
    invFun := fun ⟨zE, zA, zR⟩ v =>
      if hE : v.1 ∈ E_sites then zE ⟨v.1, hE⟩
      else if hA : v.1 ∈ A_kept then zA ⟨v.1, hA⟩
      else zR ⟨v.1, mem_sdiff.mpr ⟨v.2, by simp [hE, hA]⟩⟩
    left_inv := fun z => by
      funext v
      by_cases hE : v.1 ∈ E_sites
      · simp [exterior, hE]
      · by_cases hA : v.1 ∈ A_kept
        · simp [inside, hE, hA]
        · simp [hE, hA]
    right_inv := fun ⟨zE, zA, zR⟩ => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext v; simp [exterior, v.2]
      · funext v
        have hnotE : v.1 ∉ E_sites := Finset.disjoint_left.mp hdisj_AE v.2
        simp [inside, hnotE, v.2]
      · funext v
        have hnotEA := (mem_sdiff.mp v.2).2
        have hnotE : v.1 ∉ E_sites := fun h => hnotEA (mem_union_left _ h)
        have hnotA : v.1 ∉ A_kept := fun h => hnotEA (mem_union_right _ h)
        simp [hnotE, hnotA]
  }
  have hcard_M : Fintype.card {x : Site L // x ∈ M} =
      Fintype.card {x : Site L // x ∈ E_sites} +
      Fintype.card {x : Site L // x ∈ A_kept} +
      Fintype.card {x : Site L // x ∈ R_sites} := by
    simp only [Fintype.card_coe]
    rw [← hunion_M, card_union_of_disjoint hdisj_EA_R, card_union_of_disjoint hdisj_AE.symm]
  rw [← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsimpl (zE zA zR) :
      f (exterior P M (eqvM.symm (zE, zA, zR))) (inside P M (eqvM.symm (zE, zA, zR))) = f zE zA := by
    have h := eqvM.apply_symm_apply (zE, zA, zR)
    exact congrArg₂ f (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
  simp_rw [hsimpl, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [hcard_M, pow_add, pow_add]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have he : Fintype.card {x // x ∈ M ∧ x ∉ P.region} = E_sites.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => mem_sdiff.symm)
  have ha : Fintype.card {x // x ∈ P.allowed ∧ x ∈ M} = A_kept.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => mem_inter.symm)
  field_simp
  rw [he,ha]
  ring


theorem projection_score (φ : State (Site L)) :
    P.projectionL1 M (bornProb φ) =
      Paper.ReviewSlide.Cut.score (M \ P.region) (P.kept M) (univ.filter (P.keep M)) φ := by
  unfold Plan.projectionL1
  rw [P.project_eq M _ (List.finRange r) (fun i => List.mem_finRange i),
    ←Paper.ReviewSlide.Cut.score_uniform]
  simp_rw [series_eq]
  exact uniform_parts P M (fun e x => |Slice.project (univ.filter (P.keep M))
    (fun y => (2:ℝ)^Fintype.card ↥(M \ P.region) *
      joint (M \ P.region) e (P.kept M) y φ) x|)

/-- This is an equality for each physical state. A zero-probability
record contributes zero on both sides. -/
theorem born_weights (φ : State (Site L)) :
    P.projectionL1 M (bornProb φ) =
      ∑ e, weight (M \ P.region) e φ * Slice.mean (univ.filter (P.keep M))
        (fun y => joint (M \ P.region) e (P.kept M) y φ / weight (M \ P.region) e φ) := by
  rw [projection_score]
  refine sum_congr rfl fun e _ => ?_
  let E := M \ P.region
  have hw := weight_nonneg E e φ
  rw [←Slice.mean_scale _ _ hw]
  congr 1
  funext y
  rcases hw.eq_or_lt with hz|hp
  · rw [←hz,zero_mul]
    exact le_antisymm ((joint_le _ _ _ _ _).trans_eq hz.symm)
      (sum_nonneg fun _ _ => bornProb_nonneg _ _)
  exact (mul_div_cancel₀ _ hp.ne').symm

end Record

end
end Paper.ReviewSlideCyclic
