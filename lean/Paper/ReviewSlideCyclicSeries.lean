import Paper.ReviewSlideCyclicExpansion

/-!
# Reassembling the actual projected density from retained and exterior spins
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

open Paper.ReviewSlide.Cut (weight joint weight_born joint_born bit_match)

namespace Record
variable (P : Plan L d K r) (M : Finset (Site L))

theorem series_eq (φ : State (Site L)) (z : ↥M → Bool) :
    series (scaleCoeff (signedWalsh (Plan.subLaw M (bornProb φ))) (P.selector M)) z =
      Slice.project (univ.filter (P.keep M))
        (fun y => (2:ℝ)^Fintype.card ↥(M \ P.region) *
          joint (M \ P.region) (exterior P M z) (P.kept M) y φ) (inside P M z) := by
  let E_sites := M \ P.region
  let A_kept := P.kept M
  have hdisj_AE := disjoint_parts P M
  rw [character_split,Slice.project_scale,Slice.project,mul_sum]
  apply sum_congr rfl; intro SA _
  have hsum_SE : (∑ SE : Finset {x : Site L // x ∈ E_sites},
      walsh (bornProb φ) ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
        character (exterior P M z) SE) =
      (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
      (innerState (projectState E_sites (exterior P M z) φ)
        (applyZ (SA.image Subtype.val) (projectState E_sites (exterior P M z) φ))).re := by
    unfold walsh
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ x : Site L → Bool,
        (∑ SE : Finset {x : Site L // x ∈ E_sites},
          bornProb φ x * (character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
            character (exterior P M z) SE)) =
        (if ∀ v : {x : Site L // x ∈ E_sites}, x v.1 = exterior P M z v then
          (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
            (bornProb φ x * character x (SA.image Subtype.val)) else 0) := fun x => by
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
          bornProb φ x * (character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
            character (exterior P M z) SE) =
          (bornProb φ x * character x (SA.image Subtype.val)) *
            (character (fun v : {x : Site L // x ∈ E_sites} => x v.1) SE *
              character (exterior P M z) SE) := fun SE => by rw [hch_split SE]; ring
      simp_rw [hrew, ← Finset.mul_sum, walsh_orthogonal]
      have hfun : ((fun v : {x : Site L // x ∈ E_sites} => x v.1) = exterior P M z) ↔
          (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = exterior P M z v) := funext_iff
      simp only [hfun]
      split_ifs <;> ring
    simp_rw [hterm, ← walsh_bornProb_eq_expectZ]
    unfold walsh
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro x _
    unfold bornProb projectState
    have hcond : (∀ v : {x : Site L // x ∈ E_sites},
          configBoolEquiv (Site L) x v.1 = boolToQubit (exterior P M z v)) ↔
        (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = exterior P M z v) :=
      forall_congr' fun v => bit_match (x v.1) (exterior P M z v)
    simp only [hcond]
    split_ifs <;> simp
  rw [←sum_mul,hsum_SE,signedWalsh]
  have hj : (fun y => joint E_sites (exterior P M z) A_kept y φ) =
      fun y => weight A_kept y (projectState E_sites (exterior P M z) φ) :=
    funext fun y => joint_born _ _ _ _ _
  rw [hj,Projector.walsh_weight,mul_assoc]

end Record

end
end Paper.ReviewSlideCyclic
