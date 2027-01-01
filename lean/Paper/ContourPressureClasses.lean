import Paper.ContourPressureTails

/-!
# Summing the five contour classes

The two root costs for loops use half-lengths. After dividing by the
number of roots, a long loop costs at most `r^m/53`. A long arc is
counted in both directions, hence its factor of one half.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthCount.Walk

noncomputable section
variable {α : Type*} {len : α → ℕ} {S : Finset α}
  {c : ℕ} {x A A₀ P P₀ J J₀ : ℝ}

theorem short_loops (hx : 1 ≤ x) (hA : A ≤ A₀*x^4) (h₀ : 0 ≤ A₀)
    (hl : ∀ i ∈ S, 22 ≤ len i ∧ len i ≤ 104 ∧ Even (len i))
    (hcount : ∀ m : ℕ, ((S.filter fun i => len i = m).card : ℝ) * m ≤
      2 * A * loopCount c m) :
    (∑ i ∈ S, exp (-(theta c + shift x) * len i)) ≤
      A₀ * ∑ k ∈ range 52, (loopCount c (2*(k+1)) : ℝ) / (k+1) *
        exp (-theta c)^(2*(k+1)) := by
  refine sum_scaled (theta c) (fun k => 2*(k+1)) 52
    (fun k => (loopCount c (2*(k+1)) : ℝ) / (k+1))
    hx hA h₀ ?_ ?_ (fun _ => by positivity) ?_
  · intro i hi
    exact le_trans (by decide : 5*4 ≤ 22) (hl i hi).1
  · intro i hi
    obtain ⟨hmin, hmax, he⟩ := hl i hi
    rw [Nat.even_iff] at he
    exact ⟨len i / 2 - 1, by omega, by dsimp; omega⟩
  · intro k
    have hc := hcount (2*(k+1))
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one] at hc
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr
    linarith only [hc]

theorem long_loops (hc : Scheduled c) (hx : 1 ≤ x) (hA : A ≤ A₀*x^4) (h₀ : 0 ≤ A₀)
    (hl : ∀ i ∈ S, 106 ≤ len i ∧ Even (len i))
    (hcount : ∀ m : ℕ, ((S.filter fun i => len i = m).card : ℝ) * 2 * m ≤
      4 * A * (214/100)^m) :
    (∑ i ∈ S, exp (-(theta c + shift x) * len i)) ≤
      A₀ * (ratio c ^ 106 / (53 * (1 - ratio c ^ 2))) := by
  refine le_trans (sum_scaled (theta c) (fun k => 106+2*k) (S.sup len + 1)
    (fun k => (214/100:ℝ)^(106+2*k) / 53)
    hx hA h₀ ?_ ?_ (fun _ => by positivity) ?_) ?_
  · intro i hi
    exact le_trans (by decide : 5*4 ≤ 106) (hl i hi).1
  · intro i hi
    obtain ⟨hmin, he⟩ := hl i hi
    rw [Nat.even_iff] at he
    have hs := le_sup (f := len) hi
    exact ⟨len i / 2 - 53, by omega, by dsimp; omega⟩
  · intro k
    let m := 106+2*k
    have hm : (106 : ℝ) ≤ m := by exact_mod_cast (show 106 ≤ m from Nat.le_add_right _ _)
    have hb := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ ((S.filter fun i => len i = m).card : ℝ) * 2)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 53)).mpr
    linarith only [hb, hcount m]
  · refine mul_le_mul_of_nonneg_left ?_ h₀
    refine le_trans (le_of_eq ?_) (geometric_tail (ratio_pos c).le (ratio_lt_one hc)
      (by norm_num : (0 : ℝ) < 53) 106 2 (S.sup len + 1) (by decide))
    refine sum_congr rfl fun k _ => ?_
    rw [ratio, mul_pow, div_mul_eq_mul_div]

theorem short_arcs (hx : 1 ≤ x) (hP : P ≤ P₀*x^2) (h₀ : 0 ≤ P₀)
    (hl : ∀ i ∈ S, 11 ≤ len i ∧ len i ≤ 56)
    (hcount : ∀ m : ℕ, ((S.filter fun i => len i = m).card : ℝ) ≤
      P * maxArcCount c m) :
    (∑ i ∈ S, exp (-(theta c + shift x) * len i)) ≤
      P₀ * ∑ k ∈ range 56, (maxArcCount c (k+1) : ℝ) * exp (-theta c)^(k+1) := by
  refine sum_scaled (theta c) (fun k => k+1) 56 (fun k => maxArcCount c (k+1))
    hx hP h₀ ?_ ?_ (fun _ => by positivity) (fun k => hcount (k+1))
  · intro i hi
    exact le_trans (by decide : 5*2 ≤ 11) (hl i hi).1
  · intro i hi
    obtain ⟨hmin, hmax⟩ := hl i hi
    exact ⟨len i - 1, by omega, by dsimp; omega⟩

theorem long_arcs (hc : Scheduled c) (hx : 1 ≤ x) (hP : P ≤ P₀*x^2) (h₀ : 0 ≤ P₀)
    (hl : ∀ i ∈ S, 57 ≤ len i)
    (hcount : ∀ m : ℕ, ((S.filter fun i => len i = m).card : ℝ) * 2 ≤
      P * (214/100)^m) :
    (∑ i ∈ S, exp (-(theta c + shift x) * len i)) ≤
      P₀ * (ratio c ^ 57 / (2 * (1 - ratio c))) := by
  refine le_trans (sum_scaled (theta c) (fun k => 57+k) (S.sup len + 1)
    (fun k => (214/100:ℝ)^(57+k) / 2)
    hx hP h₀ ?_ ?_ (fun _ => by positivity) ?_) ?_
  · intro i hi
    exact le_trans (by decide : 5*2 ≤ 57) (hl i hi)
  · intro i hi
    have hmin := hl i hi
    have hs := le_sup (f := len) hi
    exact ⟨len i - 57, by omega, by dsimp; omega⟩
  · intro k
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (hcount (57+k))
  · refine mul_le_mul_of_nonneg_left ?_ h₀
    have ht := geometric_tail (ratio_pos c).le (ratio_lt_one hc)
      (by norm_num : (0 : ℝ) < 2) 57 1 (S.sup len + 1) (by decide)
    simp only [one_mul, pow_one] at ht
    refine le_trans (le_of_eq ?_) ht
    refine sum_congr rfl fun k _ => ?_
    rw [ratio, mul_pow, div_mul_eq_mul_div]

theorem exceptional_arcs (hc : Scheduled c) (hx : 1 ≤ x) (hJ : J ≤ J₀) (h₀ : 0 ≤ J₀)
    (hl : ∀ i ∈ S, 1 ≤ len i)
    (hcount : ∀ m : ℕ, ((S.filter fun i => len i = m).card : ℝ) ≤
      J * (1 + m) * (214/100)^m) :
    (∑ i ∈ S, exp (-(theta c + shift x) * len i)) ≤ J₀ * c2 c := by
  have hd : J ≤ J₀ * x^0 := by simpa using hJ
  refine le_trans (sum_scaled (theta c) (fun k => k+1) (S.sup len + 1)
    (fun k => (1 + ((k+1 : ℕ) : ℝ)) * (214/100:ℝ)^(k+1))
    hx hd h₀ (fun _ _ => Nat.zero_le _) ?_ (fun _ => by positivity) ?_) ?_
  · intro i hi
    have hmin := hl i hi
    have hs := le_sup (f := len) hi
    exact ⟨len i - 1, by omega, by dsimp; omega⟩
  · intro k
    rw [← mul_assoc]
    exact hcount (k+1)
  · refine mul_le_mul_of_nonneg_left ?_ h₀
    refine le_trans (le_of_eq ?_) (turn_tail (ratio_pos c).le (ratio_lt_one hc)
      (S.sup len + 1))
    refine sum_congr rfl fun k _ => ?_
    rw [ratio, mul_pow, mul_assoc]

end
end Paper.ContourPressure
