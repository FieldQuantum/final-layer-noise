import Paper.CycleCircuitDeterminant

/-!
# Normalized and unnormalized endpoint tables (SM S3)

All signs use the false bit for the positive spin. The independence
criterion is factorization into the two one-site marginals. The
reweighting identity below uses the positive-record filter literally.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Sampler Paper.CycleCircuit.Reveal
noncomputable section

def normalized (J : Table) : Table := fun a b => J a b / total J

theorem normalized_total {J : Table} (h : total J ≠ 0) :
    total (normalized J) = 1 := by
  simp only [normalized,total,mass,← add_div]
  exact div_self h

theorem normalized_det (J : Table) :
    determinant (normalized J) = determinant J / (total J)^2 := by
  unfold determinant det4 normalized
  ring

theorem positive_indicator (b : Bool) :
    (if b = false then (1:ℝ) else 0) = (1 + signBit b) / 2 := by
  cases b <;> norm_num [signBit]

theorem independence_gap {J : Table} (h : total J = 1) (a b : Bool) :
    J a b - (J a false + J a true) * (J false b + J true b) =
      signBit a * signBit b * determinant J := by
  have H : J a b * total J - (J a false + J a true) * (J false b + J true b) =
      signBit a * signBit b * determinant J := by
    cases a <;> cases b <;> norm_num [signBit,determinant,det4,total,mass] <;> ring
  simpa only [h,mul_one] using H

theorem independent_iff {J : Table} (h : total J = 1) :
    (∀ a b, J a b = (J a false + J a true) * (J false b + J true b)) ↔
      determinant J = 0 := by
  constructor
  · intro hi
    have he := independence_gap h false false
    rw [sub_eq_zero.mpr (hi false false)] at he
    simpa [signBit] using he.symm
  · intro hd a b
    exact sub_eq_zero.mp ((independence_gap h a b).trans (by rw [hd,mul_zero]))

theorem independent_normalized {J : Table} (h : total J ≠ 0) :
    (∀ a b, normalized J a b = (normalized J a false + normalized J a true) *
      (normalized J false b + normalized J true b)) ↔ determinant J = 0 := by
  rw [independent_iff (normalized_total h),normalized_det,div_eq_zero_iff,
    or_iff_left (pow_ne_zero _ h)]

theorem zero_entries {J : Table} (h : ∀ a b, 0 ≤ J a b) (hz : total J = 0)
    (a b : Bool) : J a b = 0 := by
  unfold total mass at hz
  cases a <;> cases b <;> linarith [h false false,h false true,h true false,h true true]

theorem product_bounds {J : Table} (h : ∀ a b, 0 ≤ J a b) :
    J false false * J true true ≤ (total J)^2 / 4 ∧
    J false true * J true false ≤ (total J)^2 / 4 := by
  have h₀ : (J false false + J true true)^2 ≤ (total J)^2 :=
    pow_le_pow_left₀ (add_nonneg (h _ _) (h _ _))
      (by unfold total mass; linarith [h false true,h true false]) _
  have h₁ : (J false true + J true false)^2 ≤ (total J)^2 :=
    pow_le_pow_left₀ (add_nonneg (h _ _) (h _ _))
      (by unfold total mass; linarith [h false false,h true true]) _
  exact ⟨by nlinarith [sq_nonneg (J false false - J true true)],
    by nlinarith [sq_nonneg (J false true - J true false)]⟩

theorem sqrt_det_le {J : Table} (h : ∀ a b, 0 ≤ J a b) :
    2 * Real.sqrt |determinant J| ≤ total J := by
  have hm : 0 ≤ total J := add_nonneg
    (add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _)
  have hd : 4 * |determinant J| ≤ (total J)^2 :=
    det_le (h _ _) (h _ _) (h _ _) (h _ _)
  nlinarith [Real.sq_sqrt (abs_nonneg (determinant J)),
    Real.sqrt_nonneg |determinant J|]

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}

theorem normalized_scaled (p : (V → Bool) → ℝ) (F : Finset V) (i j : V)
    (z : ↥F → Bool) :
    normalized (scaled p F i j z) = normalized (record p F i j z) := by
  funext a b
  rw [normalized,normalized,scaled_total]
  change ((2:ℝ)^(F.card+2) * record p F i j z a b) / _ = _
  rw [mul_div_mul_left _ _ (by positivity : (2:ℝ)^(F.card+2) ≠ 0)]
  unfold record marginalDist
  rw [total_joint]

theorem covariance_scaled (p : (V → Bool) → ℝ) (F : Finset V) (i j : V)
    (z : ↥F → Bool) :
    condCovOn p F i j (pad F z) / 4 =
      determinant (scaled p F i j z) / (total (scaled p F i j z))^2 := by
  rw [← normalized_det,normalized_scaled,normalized_det,covariance]
  unfold record
  ring

theorem positive_covariance (p : (V → Bool) → ℝ) (F : Finset V) (i j : V)
    (z : ↥F → Bool) (hm : total (scaled p F i j z) ≠ 0) :
    let q := normalized (scaled p F i j z)
    condCovOn p F i j (pad F z) / 4 =
      q false false - (q false false + q false true) * (q false false + q true false) := by
  intro q
  rw [covariance_scaled,← normalized_det]
  simpa only [signBit,Bool.false_eq_true,if_false,one_mul] using
    (independence_gap (normalized_total hm) false false).symm

theorem positive_records (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) :
    let J := scaled p F i j
    let pos := univ.filter (fun z => 0 < total (J z))
    (∑ z ∈ pos, marginalDist p F z * (4 * |determinant (J z)| / (total (J z))^2)) =
      ((2:ℝ)^F.card)⁻¹ * ∑ z ∈ pos, |determinant (J z)| / total (J z) := by
  intro J pos
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : total (J z) ≠ 0 := (mem_filter.mp hz).2.ne'
  have he : marginalDist p F z = total (J z) / (2:ℝ)^(F.card+2) := by
    unfold J
    rw [scaled_total,mul_div_cancel_left₀ _ (by positivity)]
  rw [he,pow_add]
  field_simp [h]
  ring

end
end Paper.ReviewBandchain
