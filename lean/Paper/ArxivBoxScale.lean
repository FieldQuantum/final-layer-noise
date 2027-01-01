import Paper.ArxivBoxRate
import Paper.ReviewWholeSize

/-!
# SM S3, the two scales of a defect rectangle

The bounds retain the distinction between a mixed pair and a wholly
sparse neighborhood. Constants in the square-root version depend on δ
alone. No threshold here depends on a cell pattern or a lattice size.
-/

set_option autoImplicit false
namespace Paper.ArxivBox
open Real Filter Asymptotics FinalLayer
open Paper.ArxivRectangle (Regime Branch)
open Paper.ArxivBoundaryMark (Mixed)
open Paper.CoarseGrid (K_of_d K_of_d_pow_ge)
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.CycleCircuit.Exposed (records_scale)
open Paper.ReviewWhole.Variable (width half_width)

variable {d K k b : ℕ} {δ : ℝ}

/-- A sequential little-o statement, derived from the uniform estimate.
The depth and both counts may vary along an arbitrary sequence. -/
theorem little_o {t w m a : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ i in atTop, t i ≤ (w i)^4 ∧ 1 ≤ m i ∧ Regime (w i) (m i) (a i)) :
    (fun i => (a i:ℝ)*log (t i)) =o[atTop] (fun i => (m i:ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [ht.eventually (uniform ε hε), h, ht.eventually (eventually_ge_atTop 1)]
    with i hrate hi hd
  obtain ⟨hm,hk,hr⟩ := hi
  have hl : 0 ≤ log (t i:ℝ) := log_nonneg (by exact_mod_cast hd)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (a i:ℝ)*log (t i)),
    abs_of_nonneg (Nat.cast_nonneg (m i) : (0:ℝ) ≤ m i)]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < m i)).mp (hrate _ _ _ hm hk hr)

private theorem pair_scale {x : ℝ} (hd : 1 ≤ d) (hp : 0 < x) (hx : x ≤ K) :
    1200 * log d / K ≤ 1200 * log d / x := by
  have hl : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  exact div_le_div_of_nonneg_left (by positivity) hp hx

private theorem shell_scale {x : ℝ} (hd : 1 ≤ d) (hK : 8 ≤ K) (hs : 9*K^2 ≤ d)
    (hp : 0 < x) (hx : x ≤ K) :
    log d * log (9 * (K:ℝ)^2) / ((K:ℝ)/4 - 1) ≤ 8 * log (d:ℝ)^2 / x := by
  have hl : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  have hu : log (9 * (K:ℝ)^2) ≤ log d := log_le_log (by positivity) (by exact_mod_cast hs)
  have hden : x/8 ≤ (K:ℝ)/4 - 1 := by
    linarith only [hx,show (8:ℝ) ≤ K by exact_mod_cast hK]
  calc
    _ ≤ log (d:ℝ)^2 / (x/8) :=
      div_le_div₀ (sq_nonneg _) ((mul_le_mul_of_nonneg_left hu hl).trans_eq (sq _).symm)
        (by positivity) hden
    _ = _ := by ring

/-- Convert the two exact ratios to explicit bounds at any lower scale x. -/
theorem scaled (hd : 1 ≤ d) (hK : 8 ≤ K) (hs : 9*K^2 ≤ d)
    {x : ℝ} (hp : 0 < x) (hx : x ≤ K) (hk : 1 ≤ k) (hr : Regime K k b) :
    (K^2 ≤ 200*k ∧ 100*k ≤ 101*K^2 ∧ (b:ℝ)*log d / k ≤ 1200 * log d / x) ∨
    (100*k ≤ 9*K^2 ∧ (b:ℝ)*log d / k ≤ 8 * log (d:ℝ)^2 / x) := by
  rcases hr.weighted hK hk hd with ⟨hlo,hhi,hb⟩ | ⟨hhi,hb⟩
  · exact Or.inl ⟨hlo,hhi,hb.trans (pair_scale hd hp hx)⟩
  · exact Or.inr ⟨hhi,hb.trans (shell_scale hd hK hs hp hx)⟩

/-- d^(1/4) is bounded by the integer ceiling used in V2. -/
theorem fourth_root_le (d : ℕ) : (d:ℝ)^(1/4:ℝ) ≤ K_of_d d := by
  have h : (d:ℝ) ≤ (K_of_d d:ℝ)^4 := by exact_mod_cast K_of_d_pow_ge d
  have hh := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity)] at hh
  norm_num at hh
  exact hh

/-- Lines 1139 and 1166. The sparse estimate has an absolute constant 8. -/
theorem fourth_root (hd : threshold ≤ d) (hk : 1 ≤ k) (hr : Regime (K_of_d d) k b) :
    ((K_of_d d)^2 ≤ 200*k ∧ 100*k ≤ 101*(K_of_d d)^2 ∧
      (b:ℝ)*log d / k ≤ 1200 * log d / (d:ℝ)^(1/4:ℝ)) ∨
    (100*k ≤ 9*(K_of_d d)^2 ∧ (b:ℝ)*log d / k ≤ 8 * log (d:ℝ)^2 / (d:ℝ)^(1/4:ℝ)) := by
  have hd' : 1 ≤ d := le_trans (by decide) (depth_large hd)
  have hK := (width_large hd (K_of_d_pow_ge d)).1
  have hs := records_scale hd
  exact scaled hd' (by omega) (by omega) (by positivity) (fourth_root_le d) hk hr

private theorem square_width_small (hδ : 0 < δ) (hu : δ ≤ 1/3) (hf : 4 / δ^2 ≤ d) :
    9*(width δ d)^2 ≤ d := by
  have hh := (half_width hδ hf).2
  have h₁ := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hu 2)
    (Nat.cast_nonneg (α := ℝ) d)
  exact_mod_cast (by linarith only [h₁,h₂] : 9*(width δ d:ℝ)^2 ≤ d)

/-- Lines 1474–1489. The constants 2400/δ and 16/δ allow for rounding down.
This statement needs no entropy assumption on δ. -/
theorem square_root (hδ : 0 < δ) (hu : δ ≤ 1/3) (hd : 1 ≤ d)
    (hf : 4 / δ^2 ≤ d) (hK : 8 ≤ width δ d) (hk : 1 ≤ k) (hr : Regime (width δ d) k b) :
    ((width δ d)^2 ≤ 200*k ∧ 100*k ≤ 101*(width δ d)^2 ∧
      (b:ℝ)*log d / k ≤ (2400/δ) * (log d / √(d:ℝ))) ∨
    (100*k ≤ 9*(width δ d)^2 ∧
      (b:ℝ)*log d / k ≤ (16/δ) * (log (d:ℝ)^2 / √(d:ℝ))) := by
  have hl := (half_width hδ hf).1
  have hs := square_width_small hδ hu hf
  rcases scaled hd hK hs (by positivity) hl hk hr with ⟨hlo,hhi,hb⟩ | ⟨hhi,hb⟩
  · exact Or.inl ⟨hlo,hhi,hb.trans_eq (by rw [div_div_eq_mul_div,div_mul_eq_div_div]; ring)⟩
  · exact Or.inr ⟨hhi,hb.trans_eq (by rw [div_div_eq_mul_div,div_mul_eq_div_div]; ring)⟩

variable {n : ℕ} {A B V : Labels} {v : Point} {copy : Bool}

/-- SM 1133–1140. This rate is attached to the actual mixed neighborhood. -/
theorem mixed_fourth_root (hd : threshold ≤ d) (hk : 1 ≤ k)
    (h : Branch n (K_of_d d) A B v copy V k b) (hm : Mixed n (K_of_d d) A B v) :
    (b:ℝ)*log d / k ≤ 1200 * log d / K_of_d d ∧
      1200 * log d / K_of_d d ≤ 1200 * log d / (d:ℝ)^(1/4:ℝ) := by
  have hd' : 1 ≤ d := le_trans (by decide) (depth_large hd)
  have hK := (width_large hd (K_of_d_pow_ge d)).1
  exact ⟨(h.mixed hm).weighted (by omega) hk hd',pair_scale hd' (by positivity) (fourth_root_le d)⟩

/-- SM 1143–1170. At a defect the absence of a mixed pair forces every
block in the neighborhood to be sparse. -/
theorem sparse_fourth_root (hd : threshold ≤ d)
    (h : Branch n (K_of_d d) A B v copy V k b) (hm : ¬ Mixed n (K_of_d d) A B v) :
    let K := K_of_d d
    (b:ℝ)*log d / k ≤ log d * log (9*(K:ℝ)^2) / ((K:ℝ)/4-1) ∧
      log d * log (9*(K:ℝ)^2) / ((K:ℝ)/4-1) ≤ 8 * log (d:ℝ)^2 / (d:ℝ)^(1/4:ℝ) := by
  have hd' : 1 ≤ d := le_trans (by decide) (depth_large hd)
  have hK : 8 ≤ K_of_d d := le_trans (by decide) (width_large hd (K_of_d_pow_ge d)).1
  have hs := records_scale hd
  exact ⟨(h.sparse hm).weighted hK hd',
    shell_scale hd' hK (by omega) (by positivity) (fourth_root_le d)⟩

/-- SM 1483–1485, mixed pair at the enlarged width. -/
theorem mixed_square_root (hδ : 0 < δ) (hd : 1 ≤ d) (hf : 4 / δ^2 ≤ d) (hk : 1 ≤ k)
    (h : Branch n (width δ d) A B v copy V k b) (hm : Mixed n (width δ d) A B v) :
    (b:ℝ)*log d / k ≤ 1200 * log d / width δ d ∧
      1200 * log d / width δ d ≤ (2400/δ) * (log d / √(d:ℝ)) := by
  have hl := (half_width hδ hf).1
  have hK : 1 ≤ width δ d :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < δ * √(d:ℝ) / 2) hl)
  refine ⟨(h.mixed hm).weighted hK hk hd,(pair_scale hd (by positivity) hl).trans_eq ?_⟩
  rw [div_div_eq_mul_div,div_mul_eq_div_div]
  ring

/-- SM 1486–1488, clipped square at the enlarged width. -/
theorem sparse_square_root (hδ : 0 < δ) (hu : δ ≤ 1/3) (hd : 1 ≤ d) (hf : 4 / δ^2 ≤ d)
    (hK : 8 ≤ width δ d) (h : Branch n (width δ d) A B v copy V k b)
    (hm : ¬ Mixed n (width δ d) A B v) :
    let K := width δ d
    (b:ℝ)*log d / k ≤ log d * log (9*(K:ℝ)^2) / ((K:ℝ)/4-1) ∧
      log d * log (9*(K:ℝ)^2) / ((K:ℝ)/4-1) ≤ (16/δ) * (log (d:ℝ)^2 / √(d:ℝ)) := by
  have hl := (half_width hδ hf).1
  have hs := square_width_small hδ hu hf
  refine ⟨(h.sparse hm).weighted hK hd,(shell_scale hd hK hs (by positivity) hl).trans_eq ?_⟩
  rw [div_div_eq_mul_div,div_mul_eq_div_div]
  ring

end Paper.ArxivBox
