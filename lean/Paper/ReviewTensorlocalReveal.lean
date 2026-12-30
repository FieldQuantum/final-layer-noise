import Paper.CycleCircuitDeterminant
import Paper.CycleCircuitExposedStop

/-!
# Methods, the signed weighted increments and the stopping sum

The posterior in a column of mass zero can use the sampler's default
value. Multiplication by the column mass eliminates the default before
we identify the signed determinant. The stopping sum keeps the initial
occupancy in its denominator.
-/
set_option autoImplicit false
namespace Paper.Methods

open Finset Real FinalLayer Paper.Sampler Paper.CycleCircuit.Reveal
open Paper.CycleCircuit.Exposed Paper.CoarseGrid
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}

theorem signed_bit (hp : ∀ y, 0 ≤ p y) (F : Finset V)
    (i j : V) (x : V → Bool) (hm : 0 < marginalOn p F x) :
    let s : ℝ := if x j then 1 else -1
    let D := determinant (joint p F i j x)
    let m := marginalOn p F x
    condBitOn p F j x (x j) *
        (condBitOn p (insert j F) i x true - condBitOn p F i x true) =
      s * bitCovariance p F i j x ∧
    bitCovariance p F i j x = D / m^2 := by
  intro s D m
  have hcov : bitCovariance p F i j x = D / m^2 := by
    have h := covariance_bit p F i j x
    rw [covariance,total_joint,mul_div_assoc] at h
    exact (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) h).symm
  refine ⟨?_,hcov⟩
  have hbit : m * condBitOn p F i x true =
      ∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y i = true), p y := by
    rw [joint_row p F i j x]
    unfold condBitOn bit condFalseOn m
    dsimp only
    rw [if_neg hm.ne',joint_row p F i j x]
    field_simp [hm.ne']
    rw [← total_joint p F i j x]
    unfold total mass
    ring
  have hcol : m * condBitOn p F j x (x j) = marginalOn p (insert j F) x :=
    marginalOn_mul_condBitOn hp F j x
  have hpost : marginalOn p (insert j F) x * condBitOn p (insert j F) i x true =
      joint p F i j x true (x j) := by
    by_cases hn : marginalOn p (insert j F) x = 0
    · rw [hn,zero_mul]
      rw [inserted_mass p F i j x] at hn
      linarith [joint_nonneg hp F i j x true (x j),joint_nonneg hp F i j x false (x j)]
    · unfold condBitOn bit condFalseOn
      dsimp only
      rw [if_neg hn,inserted_entry p F i j x]
      field_simp [hn]
      rw [inserted_mass p F i j x]
      ring
  rw [hcov,← mul_div_assoc,eq_div_iff (pow_ne_zero 2 hm.ne')]
  calc
    _ = (m * condBitOn p F j x (x j)) * condBitOn p (insert j F) i x true * m -
        (m * condBitOn p F i x true) * (m * condBitOn p F j x (x j)) := by ring
    _ = s * D := by
      rw [hcol,hpost,hbit,inserted_mass p F i j x,← joint_column p F i j x]
      exact numerator p F i j x (x j)

theorem delta_positive (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    delta p F i j = 2 * ∑ z ∈ univ.filter (fun z => 0 < marginalDist p F z),
      |determinant (record p F i j z)| / marginalDist p F z := by
  rw [delta_det hp]
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hz'
  have h := not_lt.mp (fun h => hz' (mem_filter.mpr ⟨hz,h⟩))
  have he : marginalDist p F z = 0 := le_antisymm h (marginalOn_nonneg hp _ _)
  rw [he,div_zero]

/-- Telescope the boundary fractions before applying the averaging
argument that selects the first admissible radius. -/
theorem ratio_sum {N K : ℕ} {v u : Point} {A : Labels} (hK : 0 < K)
    (hv : v ∈ grid N) (hu : u ∈ grid N) (hs : side v u) (ha : selected K v u A) :
    let k := fun j => ((occ N K v u A j).card : ℝ)
    let r := K/8
    (∑ j ∈ range r, ratio N K v u A (j+1)) ≤ log (k r / k 0) ∧
      log (k r / k 0) ≤ log (3*(K : ℝ)^2) := by
  intro k r
  have hp (j : ℕ) : 1 ≤ k j := by
    unfold k
    exact_mod_cast occupied_pos hK hv hu ha j
  have hn (j : ℕ) : 0 < k j := zero_lt_one.trans_le (hp j)
  have hstep (j : ℕ) : ratio N K v u A (j+1) ≤ log (k (j+1)) - log (k j) := by
    have hc : ((chargeCells N K v u A (j+1)).card:ℝ) ≤ k (j+1) - k j := by
      rw [le_sub_iff_add_le]
      unfold k
      exact_mod_cast charge_count hK hv u A j
    refine (div_le_div_of_nonneg_right hc (hn _).le).trans ?_
    have hl := log_le_sub_one_of_pos (div_pos (hn j) (hn (j+1)))
    rw [log_div (hn j).ne' (hn (j+1)).ne'] at hl
    rw [sub_div,div_self (hn (j+1)).ne']
    linarith only [hl]
  constructor
  · rw [log_div (hn r).ne' (hn 0).ne',← sum_range_sub (fun j => log (k j))]
    exact sum_le_sum fun j _ => hstep j
  · apply log_le_log (div_pos (hn _) (hn _))
    refine (div_le_self (hn _).le (hp 0)).trans ?_
    unfold k
    exact_mod_cast (occupied_le hK hv hu hs ha (le_refl (K/8))).trans
      (Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide))

end
end Paper.Methods
