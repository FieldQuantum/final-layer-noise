import Paper.CycleCircuitTable

/-!
# Conditional identities for one reveal, S3

Both the slope formula and the first absolute moment are local to a
single record. Zero-probability columns contribute zero, so the moment
identity also holds at deterministic reveals and at null records.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Reveal
open Finset FinalLayer Paper.Sampler
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {p : (V → Bool) → ℝ} {F : Finset V} {i j : V} {x : V → Bool}

def columnMass (J : Table) (b : Bool) := J false b + J true b

def columnMean (J : Table) (b : Bool) := (J false b - J true b) / columnMass J b

theorem columnMass_nonneg {J : Table} (hJ : ∀ a b, 0 ≤ J a b) (b : Bool) :
    0 ≤ columnMass J b := add_nonneg (hJ _ _) (hJ _ _)

theorem columnMass_mul_mean {J : Table} (hJ : ∀ a b, 0 ≤ J a b) (b : Bool) :
    columnMass J b * columnMean J b = J false b - J true b := by
  unfold columnMean
  by_cases hm : columnMass J b = 0
  · rw [hm, zero_mul]
    unfold columnMass at hm
    linarith [hJ false b, hJ true b]
  · field_simp [hm]

theorem variance (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (hm : marginalOn p F x ≠ 0) :
    let J := joint p F i j x
    1 - (condSpinOn p F j x)^2 = 4 * columnMass J false * columnMass J true / (total J)^2 := by
  intro J
  rw [← total_joint p F i j x] at hm
  rw [spin_column p F i j x]
  unfold J columnMass
  unfold total mass at hm ⊢
  field_simp [hm]
  ring

theorem slope (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (hm : 0 < marginalOn p F x) (hb : |condSpinOn p F j x| < 1) :
    condSpinOn p (insert j F) i x - condSpinOn p F i x =
      condCovOn p F i j x / (1 - (condSpinOn p F j x)^2) *
        (signBit (x j) - condSpinOn p F j x) := by
  have hv : 1 - (condSpinOn p F j x)^2 ≠ 0 := by
    have h := pow_lt_pow_left₀ hb (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at h
    linarith
  rw [variance p F i j x hm.ne'] at hv ⊢
  have hc : ∀ b, columnMass (joint p F i j x) b ≠ 0 := by
    rintro b h
    cases b <;> rw [h] at hv <;> simp at hv
  rw [spin_insert, spin_row p F i j x, covariance, spin_column p F i j x]
  rw [← total_joint p F i j x] at hm
  have h0 := hc false
  have h1 := hc true
  unfold columnMass at h0 h1 ⊢
  unfold determinant det4
  unfold total mass at hm ⊢
  cases x j <;> simp only [signBit] <;> field_simp [h0, h1, hm.ne'] <;> ring

theorem covariance_le_one (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool) :
    |condCovOn p F i j x| ≤ 1 := by
  let J := joint p F i j x
  have hJ : ∀ a b, 0 ≤ J a b := joint_nonneg hp F i j x
  rw [covariance, abs_div, abs_of_nonneg (sq_nonneg (total J)), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  by_cases hm : total J = 0
  · rw [hm]
    norm_num
  · apply (div_le_iff₀ (sq_pos_of_ne_zero hm)).mpr
    rw [one_mul]
    exact det_le (hJ _ _) (hJ _ _) (hJ _ _) (hJ _ _)

theorem deterministic (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool)
    (hb : |condSpinOn p F j x| = 1) :
    condCovOn p F i j x = 0 := by
  by_cases hm : marginalOn p F x = 0
  · simp [condCovOn, hm]
  have hs : condSpinOn p F j x ^ 2 = 1 := by rw [← sq_abs, hb, one_pow]
  have hv := variance p F i j x hm
  rw [← total_joint p F i j x] at hm
  rw [hs, sub_self, eq_div_iff (pow_ne_zero _ hm), zero_mul] at hv
  have hJ := joint_nonneg hp F i j x
  rw [covariance]
  refine div_eq_zero_iff.mpr (Or.inl (mul_eq_zero.mpr (Or.inr ?_)))
  unfold determinant det4
  rcases mul_eq_zero.mp hv.symm with h | h
  · have e := (mul_eq_zero.mp h).resolve_left (by norm_num)
    unfold columnMass at e
    rw [show joint p F i j x false false = 0 by linarith [hJ false false, hJ true false],
      show joint p F i j x true false = 0 by linarith [hJ false false, hJ true false]]
    ring
  · unfold columnMass at h
    rw [show joint p F i j x false true = 0 by linarith [hJ false true, hJ true true],
      show joint p F i j x true true = 0 by linarith [hJ false true, hJ true true]]
    ring

theorem joint_congr (p : (V → Bool) → ℝ) (i j : V) {x y : V → Bool} (h : agreeOn F x y) :
    joint p F i j x = joint p F i j y := by
  funext a b
  unfold joint
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter, mem_univ, true_and]
  have he : agreeOn F x z ↔ agreeOn F y z := by
    rw [← maskView_eq_iff, ← maskView_eq_iff, (maskView_eq_iff _ _ _).mpr h]
  rw [he]

theorem weighted_abs_shift (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool)
    (hm : marginalOn p F x ≠ 0) (b : Bool) :
    let J := joint p F i j x
    columnMass J b * |columnMean J b - condSpinOn p F i x| =
      2 * |determinant J| / total J := by
  intro J
  have hJ : ∀ a b, 0 ≤ J a b := joint_nonneg hp F i j x
  have ht : 0 < total J := by
    rw [total_joint]
    exact lt_of_le_of_ne (marginalOn_nonneg hp F x) hm.symm
  have he : J false b - J true b - columnMass J b * condSpinOn p F i x =
      signBit b * (2 * determinant J / total J) := by
    rw [spin_row p F i j x]
    unfold J columnMass determinant det4
    unfold J total mass at ht
    unfold total mass
    cases b <;> simp only [signBit] <;> field_simp [ht.ne'] <;> ring
  rw [← abs_of_nonneg (columnMass_nonneg hJ b), ← abs_mul, mul_sub,
    columnMass_mul_mean hJ, he, abs_mul, abs_div, abs_mul, abs_of_pos ht,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  cases b <;> simp [signBit]

/-- The second line of S3's one-reveal equation, as a conditional average
over the original finite sample space at the prescribed record. -/
theorem increment (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool) :
    (∑ y ∈ univ.filter (agreeOn F x), p y *
      |condSpinOn p (insert j F) i y - condSpinOn p F i y|) / marginalOn p F x =
        |condCovOn p F i j x| := by
  by_cases hm : marginalOn p F x = 0
  · simp [condCovOn, hm]
  let J := joint p F i j x
  let f := fun b => |columnMean J b - condSpinOn p F i x|
  have he : (∑ y ∈ univ.filter (agreeOn F x), p y *
      |condSpinOn p (insert j F) i y - condSpinOn p F i y|) =
      ∑ y ∈ univ.filter (agreeOn F x), p y * f (y j) := by
    apply sum_congr rfl
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [spin_insert, ← joint_congr p i j h, ← condSpinOn_congr h]
    rfl
  have hsum : (∑ y ∈ univ.filter (agreeOn F x), p y * f (y j)) =
      columnMass J false * f false + columnMass J true * f true := by
    rw [sum_joint p F i j x (fun _ b => f b)]
    unfold J columnMass
    ring
  have h₀ : columnMass J false * f false = 2 * |determinant J| / total J :=
    weighted_abs_shift hp F i j x hm false
  have h₁ : columnMass J true * f true = 2 * |determinant J| / total J :=
    weighted_abs_shift hp F i j x hm true
  rw [he, hsum, h₀, h₁, ← total_joint p F i j x, covariance, abs_div,
    abs_of_nonneg (sq_nonneg (total J)), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  unfold J
  ring

theorem increment_bit (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool) :
    (∑ y ∈ univ.filter (agreeOn F x), p y *
      |condSpinOn p (insert j F) i y - condSpinOn p F i y|) / marginalOn p F x =
        4 * |bitCovariance p F i j x| := by
  rw [increment hp, covariance_bit, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]

end
end Paper.CycleCircuit.Reveal
