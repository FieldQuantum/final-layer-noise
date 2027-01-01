import Paper.EmpiricalNoise

/-!
# SM S9. Rational enclosures for idle-fault probabilities

The reproduced coherence times are in tenths of a microsecond, or
100 ns per integer tick. A 24 ns interval gives the ratio 6 / (25 t).
A quadratic exponential approximation with a rigorous cubic remainder
bounds each loss. Integer divisions round the final bounds outwards.
-/

set_option autoImplicit false
namespace Paper.Empirical.Idle
open Finset
noncomputable section

def scale : ℕ := 10^12

def num (d y : ℕ) := 6*d^2 + y - (18*d + 48)

def lower (t : ℕ) := scale * num (25*t) 0 / (25*t)^3

def upper (t : ℕ) := scale * num (25*t) 96 / (25*t)^3 + 1

def decay (t : ℕ) : ℝ := Real.exp (-24/(100*(t : ℝ)))

theorem decay_ticks (t : ℕ) : decay t = Real.exp (-(6 / ((25*t : ℕ) : ℝ))) := by
  rw [decay,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

private theorem num_real (d y : ℕ) (hd : 25 ≤ d) :
    (num d y : ℝ) = 6*(d:ℝ)^2+y-(18*(d:ℝ)+48) := by
  have h : 18*d+48 ≤ 6*d^2+y := by nlinarith
  rw [num,Nat.cast_sub h]
  push_cast
  rfl

private theorem num_div (d y : ℕ) (hd : 25 ≤ d) :
    let x := 6/(d : ℝ)
    (num d y : ℝ) / (d : ℝ)^3 = x-x^2/2 + ((y : ℝ)-48)/(d : ℝ)^3 := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  intro x
  rw [num_real d y hd]
  unfold x
  field_simp
  ring

theorem decay_bound (d : ℕ) (hd : 25 ≤ d) :
    1 - Real.exp (-(6/(d:ℝ))) ∈
      Set.Icc ((num d 0 : ℝ) / (d : ℝ)^3) ((num d 96 : ℝ) / (d : ℝ)^3) := by
  have hu : (25 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hx : 0 ≤ 6/(d : ℝ) := by positivity
  have he : |-(6/(d : ℝ))| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg hx,div_le_one hp]
    linarith
  have h := Real.exp_bound he (by decide : 0 < 3)
  rw [abs_neg,abs_of_nonneg hx,abs_le] at h
  norm_num [sum_range_succ,Nat.factorial,neg_sq,div_pow] at h
  rw [num_div _ _ hd,num_div _ _ hd]
  norm_num [div_pow]
  simp only [div_eq_mul_inv] at h ⊢
  constructor <;> linarith

private theorem floor_bound (a b : ℕ) (hb : 0 < b) :
    (scale : ℝ) * ((a : ℝ) / b) ∈
      Set.Icc (↑(scale*a/b) : ℝ) (↑(scale*a/b+1) : ℝ) := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  rw [← mul_div_assoc,Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (scale*a) b
  · rw [mul_comm _ (b : ℝ)]
    exact_mod_cast (Nat.lt_mul_div_succ (scale*a) hb).le

theorem scaled_loss (t : ℕ) (ht : 0 < t) :
    (scale : ℝ) * (1 - decay t) ∈ Set.Icc (lower t : ℝ) (upper t : ℝ) := by
  let d := 25*t
  have hd : 25 ≤ d := by unfold d; omega
  have hp : 0 < d^3 := pow_pos (by omega) _
  have lo := (floor_bound (num d 0) _ hp).1
  have hi := (floor_bound (num d 96) _ hp).2
  rw [Nat.cast_pow] at lo hi
  rw [decay_ticks]
  exact ⟨lo.trans (mul_le_mul_of_nonneg_left (decay_bound d hd).1 (by positivity)),
    (mul_le_mul_of_nonneg_left (decay_bound d hd).2 (by positivity)).trans hi⟩

end
end Paper.Empirical.Idle
