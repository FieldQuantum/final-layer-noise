import Paper.ArxivDefect
import Paper.RoutePrior
import Paper.WholeCostShell
import Paper.RouteRevealOrder

/-!
# S4. Whole unread blocks with the physical retained window

The reveal set may be empty. The unread blocks are fixed before the
telescoping sum and remain unread at every intermediate conditioning.
-/
set_option autoImplicit false
namespace Paper.NewSingle
open Finset Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.Sampler Paper.CoarseGrid Paper.GroupCost
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {L d w : ℕ} {σ : ℕ → Fin 4}
  {B E C : Finset (Site L)} {i j : Site L} {P : Labels}

def decay (d : ℕ) : ℝ := log 2 / (40 * (d:ℝ) * K_of_d d)

def beta (d : ℕ) : ℝ := ((1/4608000:ℝ)*d - log 2)/24

theorem beta_ge_two (hd : Local.threshold ≤ d) : 2 ≤ beta d :=
  le_trans (ArxivDefect.activity hd).2.2.2 (ArxivDefect.activity hd).2.2.1.le

theorem decay_pos (hd : Local.threshold ≤ d) : 0 < decay d := by
  have hd' : 1 ≤ d := by have := Local.depth_large hd; omega
  have hK := K_of_d_pos hd'
  exact div_pos (log_pos (by norm_num)) (by positivity)

theorem row_gap (hd : 1 ≤ d) (hj : j ∈ oldOf w i) :
    w + 1 ≤ (40 * d * K_of_d d) *
      (blockGap (coarseBlock L d i) (coarseBlock L d j) + 1) := by
  have hg := oldOf_row_gap hj
  by_cases hN : 2 ≤ N_of_Ld L d
  · simp only [coarseBlock, if_pos hN]
    refine le_trans ?_ (WholeCost.radius_le hd (by omega : 1 ≤ N_of_Ld L d) i j)
    unfold WholeCost.radius natDist
    omega
  · have hK := K_of_d_pos hd
    have hsmall : L < 2 * (20 * d * K_of_d d) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_of_not_ge hN)
    have he : 2 * (20 * d * K_of_d d) = 40 * d * K_of_d d := by ring
    rw [he] at hsmall
    simp [coarseBlock, hN, blockGap, natDist]
    omega

theorem telescope {H : ℝ} (hBC : Disjoint B C)
    (hpt : ∀ j ∈ C, ∀ A : Finset (Site L), A ⊆ B ∪ C → j ∉ A →
      meanResidual σ L d A {j} i ≤ H) :
    meanResidual σ L d B C i ≤ (C.card:ℝ) * H := by
  induction C using Finset.induction_on generalizing B with
  | empty => simp [meanResidual_empty]
  | @insert j C hj ih =>
    rw [disjoint_insert_right] at hBC
    have ht := ih (B := insert j B) (disjoint_insert_left.mpr ⟨hj,hBC.2⟩)
      (fun k hk A hA => hpt k (mem_insert_of_mem hk) A (by simpa using hA))
    have hu := meanResidual_union_le_add (σ := σ) (d := d) i
      (disjoint_singleton_right.mpr hBC.1) hBC.2 (disjoint_singleton_left.mpr hj)
    simp only [← insert_empty_eq,insert_union,empty_union,union_insert,union_empty] at hu
    have hp := hpt j (mem_insert_self _ _) B subset_union_left hBC.1
    rw [card_insert_of_not_mem hj,Nat.cast_add,Nat.cast_one]
    exact hu.trans ((add_le_add hp ht).trans_eq (by ring))

theorem exponential_gap {D R : ℕ} {c : ℝ} (hD : 0 < D) (hc : 0 ≤ c)
    (hw : w + 1 ≤ D * (R+1)) :
    exp (-c * R) ≤ exp c * exp (-(c / D) * w) := by
  have h : (w:ℝ) ≤ D * ((R:ℝ)+1) := by exact_mod_cast (Nat.le_succ w).trans hw
  have h₁ : c / D * w ≤ c * ((R:ℝ)+1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h hc]
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [h₁])

/-- Any grid with maximum side D, N² ≤ n and the two-point bound.
Only the estimates for subhistories of the chosen reveal set are used. -/
theorem whole_grid {D N s : ℕ} {b c K : ℝ} {R : Site L → ℕ}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (W : Site L → Gate Qubit)
    (hB : B ⊆ windowOf w i) (hD : 0 < D) (hN : N ≤ L) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hR : ∀ j ∈ oldOf w i, w + 1 ≤ D * (R j+1))
    (hh : ∀ j ∈ oldOf w i \ E, ∀ A : Finset (Site L), A ⊆ B ∪ (oldOf w i \ E) →
      i ≠ j → i ∉ A → j ∉ A →
      specialCov σ L d W A i j ≤ K * ((N:ℝ)^2 * exp (-c * R j) + exp (-b * s))) :
    RoutePrior.F σ d W B (oldOf w i) i E ≤ K * exp c * (↑(L*L):ℝ)^2 *
      (exp (-(c / D) * w) + exp (-b * s)) := by
  have hBY : Disjoint B (oldOf w i) :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (hB hx))
  rw [(RoutePrior.integral_F hσ hL hd W hBY i E).2]
  let H := K * exp c * (↑(L*L):ℝ) * (exp (-(c / D) * w) + exp (-b * s))
  have hN' : (N:ℝ)^2 ≤ (↑(L*L):ℝ) := by
    exact_mod_cast (show N^2 ≤ L*L by rw [sq]; exact Nat.mul_le_mul hN hN)
  have hn : (1:ℝ) ≤ (↑(L*L):ℝ) := by
    exact_mod_cast (show 1 ≤ L*L from Nat.mul_pos (by omega) (by omega))
  have hd' : (1:ℝ) ≤ exp c * (↑(L*L):ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hc) hn
  have hC : ((oldOf w i \ E).card:ℝ) ≤ (↑(L*L):ℝ) := by
    exact_mod_cast (show (oldOf w i \ E).card ≤ L*L by
      simpa [Site] using card_le_univ (oldOf w i \ E))
  refine le_trans (telescope (H := H) (hBY.mono_right sdiff_subset) ?_) ?_
  · intro j hj A hA hjA
    have hji := (mem_sdiff.mp hj).1
    have hij : i ≠ j := by
      intro he
      exact not_mem_pastOf i (he.symm ▸ (mem_sdiff.mp hji).1)
    have hiA : i ∉ A := by
      intro h
      rcases mem_union.mp (hA h) with h|h
      · exact not_mem_pastOf i (windowOf_subset_pastOf _ _ (hB h))
      · exact not_mem_pastOf i (mem_sdiff.mp (mem_sdiff.mp h).1).1
    rw [← (specialCov_transfer hσ hL hd W hjA i).2]
    have h₁ := mul_le_mul hN' (exponential_gap hD hc (hR j hji))
      (exp_pos _).le (Nat.cast_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right hd' (exp_pos (-b * s)).le
    rw [one_mul] at h₂
    exact (hh j hj A hA hij hiA hjA).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hK).trans_eq
        (by unfold H; ring))
  · exact (mul_le_mul_of_nonneg_right hC (by unfold H; positivity)).trans_eq (by unfold H; ring)

/-- Fourth-root tiling, with the one-block convention for small lattices. -/
theorem whole_bound (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : Local.threshold ≤ d)
    (W : Site L → Gate Qubit) (hB : B ⊆ windowOf w i) (hp : P ⊆ grid (coarseCount L d))
    (hu : unread (coarseBlock L d) (insert i (B ∪ (oldOf w i \ E))) P) (hs : separate P) :
    RoutePrior.F σ d W B (oldOf w i) i E ≤ 64 * (↑(L*L):ℝ)^2 *
      (exp (-decay d * w) + exp (-beta d * P.card)) := by
  have hl := Local.depth_large hd
  have hd' : 1 ≤ d := by omega
  have hK := K_of_d_pos hd'
  have hN : coarseCount L d ≤ L :=
    max_le (by omega) (Nat.div_le_self _ _)
  have h := whole_grid (E := E) (K := 32) (s := P.card) (b := beta d) (c := log 2)
    (D := 40 * d * K_of_d d) (R := fun j => blockGap (coarseBlock L d i) (coarseBlock L d j))
    hσ hL (by omega : 4 ≤ d) W hB (by positivity) hN (by norm_num)
    (log_pos (by norm_num)).le (fun j hj => row_gap hd' hj)
  have hh : 32 * exp (log 2) = 64 := by rw [exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have hcast : (↑(40 * d * K_of_d d):ℝ) = 40 * (d:ℝ) * K_of_d d := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hh,hcast] at h
  apply h
  intro j hj A hA hij hi hjA
  refine (ArxivDefect.fourth_root_hole hσ hd W A i j P hij hi hjA hp ?_ hs).1
  rw [unread_iff] at hu ⊢
  intro x hx
  apply hu
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_self _ _
  refine mem_insert_of_mem ?_
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_union_right _ hj
  · exact hA hx

end
end Paper.NewSingle
