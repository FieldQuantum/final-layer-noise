import Paper.SlidingCostDefs
import Paper.BandClosure

/-!
# Sliding the physical window inside a band

A fixed-mask estimate sums every additional reveal in the extended window.
For the distance part of this bound a crude site count suffices in the
long-window regime. The additional factor of n is absorbed before summing
over targets. The unread-row part uses every complete exterior row, without
requiring any losses or any estimates on random masks.
-/

set_option autoImplicit false
namespace Paper.SlidingCost
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.Sampler Paper.SingleSiteConcrete
open Paper.BandGeometry Paper.BandClosure Paper.CoarseGrid
noncomputable section

/-- Aggregate the one-bit bound uniformly over all retained sets. The
intermediate mask containing both endpoints can be chosen in any order. -/
theorem fixed_mask :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4*w ≤ L → 12*side d ≤ L →
      ∀ (T : Finset (Site L)) (i : Site L),
      meanResidual L d (retainedWindow T w i)
          (extendedWindow T d w i \ retainedWindow T w i) i ≤
        sites L * (16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-((w : ℝ) / side d - 1)) +
          exp (-((L : ℝ) / (2 * side d))))) := by
  obtain ⟨d₀, hd₀, hp⟩ := sliding_reveal
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd L w hw hbig T i
  have hd1 : 1 ≤ d := by omega
  let B := retainedWindow T w i
  let C := extendedWindow T d w i \ B
  have hB := retainedWindow_subset hd1 (grid_nonempty hd1 hbig) T w i
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hc).2 hb
  have hiB : i ∉ B := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i (mem_inter.mp h).2)
  have hiC : i ∉ C := fun h =>
    not_mem_pastOf i (mem_inter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
  have hcard : (C.card : ℝ) ≤ sites L := by
    have hle : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  apply meanResidual_le_card_mul hBC hiB hiC
  intro S a b ha hb hS
  have hsub : B ∪ C ⊆ extendedWindow T d w i :=
    union_subset hB (fun _ h => (mem_sdiff.mp h).1)
  apply hp d hd L w hw hbig T S a b
  · rw [ha]
    exact hS.trans (insert_subset_insert i hsub)
  · rw [ha]
    exact hb

/-- The distance prefactor is absorbed using the same long-window
assumption as in the scalar closure. -/
theorem distance_bound {D w lam n N : ℝ} (hD : 0 < D) (hw : 0 ≤ w)
    (hlam : lam ≤ 1 / (2*D)) (hN : N^2 ≤ n) (hwin : n * exp (-lam/2*w) ≤ 1) :
    N^2 * exp (-(w / D - 1)) ≤ exp 1 * exp (-lam * w) := by
  have hsplit : lam * w ≤ w / (2 * D) := by
    simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right hlam hw
  have hh : w / (2 * D) = w / D / 2 := by rw [div_div, mul_comm D]
  have hwd := div_nonneg hw hD.le
  rw [hh] at hsplit
  calc
    _ ≤ N^2 * (exp (-lam/2*w) * (exp 1 * exp (-lam*w))) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith
    _ = N^2 * exp (-lam/2*w) * (exp 1 * exp (-lam*w)) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans hwin)

/-- Use the lower bound on the number of complete unread rows, then
charge both terms to one exponential. -/
theorem absorb {L d w : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hw : 4*w ≤ L)
    (hlam : lam ≤ 1 / (2*(side d : ℝ))) (hwin : sites L * exp (-lam/2*w) ≤ 1) :
    sites L * (16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-((w : ℝ) / side d - 1)) +
      exp (-((L : ℝ) / (2 * side d))))) ≤
    (16 * exp 1 * (exp 1 + 1)) * (sites L * exp (-lam*w)) := by
  have hD : (0 : ℝ) < side d := by exact_mod_cast (show 0 < side d from side_pos hd)
  have hN : (N_of_Ld L d : ℝ)^2 ≤ sites L := by
    rw [sites, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show N_of_Ld L d ≤ L from
      Nat.div_le_self _ _)) 2
  have hdist := distance_bound hD (Nat.cast_nonneg w) hlam hN hwin
  have hrow : exp (-((L : ℝ)/(2*side d))) ≤ exp (-lam*w) := by
    rw [exp_le_exp, neg_mul]
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg w)).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show w ≤ L by omega)) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hdist hrow)
    (by positivity : (0 : ℝ) ≤ 16 * exp 1)) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- S21a before the last absorption of n, in the form of the sliding
field of the strong S1 closure. The depth threshold is independent of
L, w, the mask, its parameter and the window exponent. -/
theorem cost_le :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L w : ℕ) (γ lam : ℝ),
    4*w ≤ L → 12*side d ≤ L → 0 ≤ γ → γ ≤ 1 → lam ≤ 1 / (2*(side d : ℝ)) →
    sites L * exp (-lam/2*w) ≤ 1 → ∀ i : Site L,
    cost L d w γ i ≤ (16 * exp 1 * (exp 1 + 1)) * (sites L * exp (-lam*w)) := by
  obtain ⟨d₀, hd₀, hfix⟩ := fixed_mask
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd L w γ lam hw hbig hg hg' hlam hwin i
  let A := 16 * exp 1 * (exp 1 + 1)
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  have hbound (T : Finset (Site L)) := (hfix d hd L w hw hbig T i).trans
    (absorb (by omega : 1 ≤ d) hw hlam hwin)
  calc
    _ ≤ ∑ S : Finset (Site L), maskWeight γ S * (A * (sites L * exp (-lam*w))) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
      split
      · exact hbound _
      · unfold A sites
        positivity
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end
end Paper.SlidingCost
