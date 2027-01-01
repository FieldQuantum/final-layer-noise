import Paper.CycleCircuitExposedRate

/-!
# SM S3, the enlarged block width

The local suppression constant is c = 1/23040. The width conditions
are independent of lattice side length, circuit and measured set.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset Real FinalLayer
open Paper.CycleCircuit.Exposed (tolerance log_six large)
open Paper.CycleCircuit.Local (threshold depth_large log_large)
noncomputable section

structure Width (d K : ℕ) : Prop where
  deep : threshold ≤ d
  many : d ≤ K^4
  small : 9*K^2 ≤ d
  entropy : 3*(K:ℝ)^2*log 2 ≤ d/184320

def width (δ : ℝ) (d : ℕ) := ⌊δ * √(d:ℝ)⌋₊

variable {d K : ℕ} {δ : ℝ}

theorem admissible : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/3 ∧ 3*δ^2*log 2 ≤ 1/184320 := by
  refine ⟨1/1000,by norm_num,by norm_num,?_⟩
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem half_width (hδ : 0 < δ) (hd : 4 / δ^2 ≤ d) :
    δ * √(d:ℝ) / 2 ≤ width δ d ∧ (width δ d : ℝ) ≤ δ * √(d:ℝ) := by
  have hl := (div_le_iff₀ (by positivity : 0 < δ^2)).mp hd
  have he : 2 ≤ δ * √(d:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  exact ⟨by unfold width; linarith [Nat.lt_floor_add_one (δ*√(d:ℝ))],Nat.floor_le (by positivity)⟩

theorem width_bounds (hδ : 0 < δ) (hu : δ ≤ 1/3) (hc : 3*δ^2*log 2 ≤ 1/184320)
    (hd : threshold ≤ d) (h₂ : 4 / δ^2 ≤ d) (h₄ : 16 / δ^4 ≤ d) :
    Width d (width δ d) := by
  obtain ⟨hl,hk⟩ := half_width hδ h₂
  have h₁ := pow_le_pow_left₀ (by positivity) hk 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h₁
  refine ⟨hd,?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (by positivity) hl 4
    rw [div_pow,mul_pow,show (√(d:ℝ))^4 = (d:ℝ)^2 by
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]] at h
    have hl' := (div_le_iff₀ (by positivity : 0 < δ^4)).mp h₄
    have hh : (d:ℝ) ≤ (width δ d:ℝ)^4 := by
      linarith [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) d)]
    exact_mod_cast hh
  · have hb := pow_le_pow_left₀ hδ.le hu 2
    have hh : 9*(width δ d:ℝ)^2 ≤ d := by
      linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) d)]
    exact_mod_cast hh
  · have hl' := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    linarith [mul_le_mul_of_nonneg_right h₁ hl',
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) d)]

theorem eventually_width (hδ : 0 < δ) (hu : δ ≤ 1/3) (hc : 3*δ^2*log 2 ≤ 1/184320) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, Width d (width δ d) ∧ δ * √(d:ℝ) / 2 ≤ width δ d := by
  obtain ⟨a,ha⟩ := exists_nat_ge (4 / δ^2)
  obtain ⟨b,hb⟩ := exists_nat_ge (16 / δ^4)
  refine ⟨max threshold (max a b),?_⟩
  intro d hd
  have h₂ := ha.trans (Nat.cast_le.mpr (by omega : a ≤ d))
  have h₄ := hb.trans (Nat.cast_le.mpr (by omega : b ≤ d))
  exact ⟨width_bounds hδ hu hc (by omega) h₂ h₄,(half_width hδ h₂).1⟩

namespace Width

theorem positive (h : Width d K) : 0 < K := by
  have hi := depth_large h.deep
  by_contra! hn
  have he : K = 0 := by omega
  have hl := h.many
  rw [he,zero_pow (by decide)] at hl
  omega

theorem log_bound (h : Width d K) : log (d:ℝ) ≤ 4 * log (K:ℝ) := by
  have h₀ : 0 < d := lt_of_lt_of_le (by decide) (depth_large h.deep)
  have he : (d:ℝ) ≤ (K:ℝ)^4 := by exact_mod_cast h.many
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) he

theorem log_cell (h : Width d K) : 250000 ≤ log (K:ℝ) := by
  linarith [log_large h.deep,h.log_bound]

theorem cell_large (h : Width d K) : 250000 ≤ K := by
  have hK := h.positive
  have hk := log_le_sub_one_of_pos (by positivity : (0:ℝ) < K)
  exact_mod_cast (by linarith [h.log_cell] : (250000:ℝ) ≤ K)

theorem eight (h : Width d K) : 8 ≤ K := le_trans (by decide) h.cell_large

/-- Explicit constant in the manuscript's big-O estimate. -/
theorem tolerance_scale (h : Width d K) (hδ : 0 < δ)
    (hl : δ * √(d:ℝ) / 2 ≤ K) :
    tolerance K * log (d:ℝ) ≤ 32/δ * (log (d:ℝ))^2 / √(d:ℝ) := by
  have hk := h.cell_large
  have hd := depth_large h.deep
  have hlog : 0 ≤ log (d:ℝ) := by linarith [log_large h.deep]
  have hr : 0 < ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K/8)
  have he : (K:ℝ) ≤ 16 * ((K/8:ℕ):ℝ) := by exact_mod_cast (by omega : K ≤ 16 * (K/8))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsmall : 9*(K:ℝ)^2 ≤ d := by exact_mod_cast h.small
  have h₁ : log (3*(K:ℝ)^2) ≤ log (d:ℝ) :=
    log_le_log (by positivity) (by linarith [sq_nonneg (K:ℝ)])
  have h₂ := mul_le_mul_of_nonneg_right h₁ hlog
  rw [tolerance,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_div,div_le_div_iff₀ hr (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ δ * √(d:ℝ) by positivity),
    mul_le_mul_of_nonneg_right (show δ * √(d:ℝ) ≤ 32 * ((K/8:ℕ):ℝ) by linarith)
      (sq_nonneg (log (d:ℝ)))]

end Width
end
end Paper.ReviewWhole.Variable
