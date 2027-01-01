import Paper.DepthGeometryPacking
import Paper.DepthGeometryPass

/-!
# Converting the quadratic cell estimate to the stopping score
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {L N K ℓ k b u d j : ℕ} {P : Partition L (N*K) ℓ}
  {v : Point} {X : Finset Point}

private theorem quadratic_transfer {r t s y : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hk : y = t + t^2/r)
    (hu : 996/1000*y*r ≤ s*r+s^2) : 996/1000*t ≤ s := by
  have he : y*r = t*r+t^2 := by
    rw [hk,add_mul,div_mul_cancel₀ _ hr.ne']
  by_contra! h
  have hs' := pow_le_pow_left₀ hs h.le 2
  have hs'' := mul_lt_mul_of_pos_right h hr
  have h₁ : 996/1000*(t*r+t^2) ≤ s*r+s^2 := by rw [← he,← mul_assoc]; exact hu
  linarith only [h₁,hs',hs'',sq_nonneg t]

theorem cell_score (hℓ : 3 < ℓ) (hb : 250*b ≤ k)
    (hu : 4*((k-b)*(ℓ-3)^2) ≤ 4*(u*(ℓ-3)^2) + u^2) :
    996/1000 * inverseCount ℓ k ≤ (u:ℝ) := by
  have hc : b ≤ k := by omega
  have hh : 3 ≤ ℓ := hℓ.le
  have h₁ : (4:ℝ)*(((k-b:ℕ):ℝ)*((ℓ-3:ℕ):ℝ)^2) ≤
      4*((u:ℝ)*((ℓ-3:ℕ):ℝ)^2)+(u:ℝ)^2 := by exact_mod_cast hu
  rw [Nat.cast_sub hc,Nat.cast_sub hh,Nat.cast_ofNat] at h₁
  have h₂ : 250*(b:ℝ) ≤ k := by exact_mod_cast hb
  have h₃ : (3:ℝ) < ℓ := by exact_mod_cast hℓ
  have hr : 0 < 4*((ℓ:ℝ)-3)^2 := by
    have hh' : 0 < (ℓ:ℝ)-3 := by linarith
    positivity
  apply quadratic_transfer hr (Nat.cast_nonneg _) (inverse_equation hℓ k)
  have h₄ : 996/1000*(k:ℝ) ≤ (k:ℝ)-b := by linarith
  linarith only [h₁,mul_le_mul_of_nonneg_right h₄ hr.le]


end

end Paper.DepthGeometry
