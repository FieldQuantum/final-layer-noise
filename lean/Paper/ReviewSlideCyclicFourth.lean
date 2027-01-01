import Paper.ReviewSlideCyclicPath
import Paper.ReviewS8squareCyclic

/-!
# Suppression for all grid sizes, including an empty family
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


open Paper.SpecialUnitary

/-- With no tests, inversion returns the entire marginal. Its density is
nonnegative and has uniform average one, even with no measured sites. -/
theorem empty_family (B : Fin 0 → Box L d K) (M : Finset (Site L))
    (p : (Site L → Bool) → ℝ) (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) :
    familyL1 B M p = 1 := by
  have hsum : ∑ z, Plan.subLaw M p z = 1 := by
    simp_rw [Plan.subLaw,sum_filter]
    rw [sum_comm,←hp]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (fun v : ↥M => x v.val) (mem_univ _)]
    · simp
    exact fun b _ hb => if_neg fun he => hb (funext he).symm
  have hnn (z : ↥M → Bool) : 0 ≤ Plan.subLaw M p z :=
    sum_nonneg fun x _ => hn x
  unfold familyL1
  rw [integral_unifBool]
  simp only [IsEmpty.forall_iff, if_true, walsh_invert]
  simp_rw [abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2^Fintype.card ↥M) (hnn _))]
  rw [←mul_sum,hsum,mul_one]
  field_simp

theorem empty_physical (σ : ℕ → Fin 4) (B : Fin 0 → Box L d K)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) (G : Index σ L d → SU4) :
    familyL1 B M (measurement σ L d W G) = 1 := by
  have hfold (vs : List (Site L)) (ψ : State (Site L)) :
      normSqState (vs.foldl (fun s v => applySingle v (W v) s) ψ) = normSqState ψ := by
    induction vs generalizing ψ with
    | nil => rfl
    | cons v vs ih => exact (ih _).trans (applySingle_normSq v (W v) ψ)
  exact empty_family B M _ (bornProb_nonneg _) (bornProb_sum _
    ((hfold univ.toList _).trans (state_normalized σ L d (embed G))))

/-- No lower bound on the number of tiles is needed. A nonempty family
exhibits an occupied row interval. With no boxes the inequality is exact. -/
theorem all_sizes (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hK : 1 ≤ K) (hs : 9*K^2 ≤ d) (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement σ L d W S))
      (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      ∏ i, (B i).scheduledAmplitude σ ∧
    (∏ i, (B i).scheduledAmplitude σ) ≤ ∏ i, boxCost (B i) := by
  rcases Nat.eq_zero_or_pos r with hr|hr
  · subst r
    simp_rw [empty_physical]
    exact ⟨integrable_const _, by simp⟩
  have hN : 1 ≤ Paper.ReviewSlide.count L d K := by
    have hh := (B ⟨0,hr⟩).hrM
    by_contra hn
    rw [show Paper.ReviewSlide.count L d K = 0 by omega,zero_mul] at hh
    omega
  exact physical_family hσ hd hK hs hN B hsep M W

/-- The original choice of width, with no small-grid exception. -/
theorem fourth_root_all_sizes (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (B : Fin r → Box L d (K_of_d d))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement σ L d W S))
      (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      ∏ i, (B i).scheduledAmplitude σ ∧
    (∏ i, (B i).scheduledAmplitude σ) ≤ ∏ i, boxCost (B i) :=
  all_sizes hσ hd (K_of_d_pos (le_trans (by decide) (depth_large hd)))
    (ReviewS8squareCyclic.quarter_sized hd) B hsep M W

end
end Paper.ReviewSlideCyclic
