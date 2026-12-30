import Paper.DepthProofHistory

/-!
# Summing periods and paying for one stopping record in SM S11
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthNumbers Real Finset
noncomputable section

/-- The row choice is only used when there is at least one occupied
artificial boundary incidence. -/
def Passes (x ℓ B F : ℝ) (τ : ℕ) : Prop :=
  (B = 0 ∧ τ = 486) ∨ (0 < B ∧ ∃ b : Band, τ = (table b).τ ∧
    ((table b).a:ℝ) ≤ F ∧ B*ℓ ≤ √x * ((table b).p:ℝ) * F)

theorem Passes.admissible {x ℓ B F : ℝ} {τ : ℕ} (p : Passes x ℓ B F τ) :
    Admissible τ := by
  rcases p with ⟨_,rfl⟩ | ⟨_, b, rfl, _⟩
  · exact .inl rfl
  · exact .inr ⟨b,rfl⟩

theorem Passes.nonneg {x ℓ B F : ℝ} {τ : ℕ} (p : Passes x ℓ B F τ) : 0 ≤ B :=
  p.elim (fun h => h.1.ge) (fun h => h.1.le)

/-- Required period average. -/
def demand (B F h : ℝ) := if B = 0 then 379/100*h else max (996/1000*F) (379/100*h)

theorem demand_nonneg (B F : ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ demand B F h := by
  unfold demand
  split
  · positivity
  · exact le_max_of_le_right (by positivity)

theorem demand_period {u : ℕ → ℕ} {B F h : ℝ} {t : ℕ}
    (hcell : B ≠ 0 → ∀ i < 4, 996/1000 * F ≤ (u (t+i):ℝ))
    (hshell : 4 * (379/100 : ℝ) * h ≤ ∑ i ∈ range 4, (u (t+i):ℝ)) :
    4 * demand B F h ≤ ∑ i ∈ range 4, (u (t+i):ℝ) := by
  unfold demand
  split
  · rwa [← mul_assoc]
  next hb =>
    have hsum := sum_le_sum (s := range 4) (fun i hi => hcell hb i (mem_range.mp hi))
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact max_le hsum (by rwa [← mul_assoc])

private theorem group_four {f : ℕ → ℝ} {u : ℝ} (k : ℕ)
    (hf : ∀ t, t + 4 ≤ 4*k → 4*u ≤ ∑ i ∈ range 4, f (t+i)) :
    (4:ℝ)*k*u ≤ ∑ i ∈ range (4*k), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (fun t ht => hf t (by omega))
    have h₂ := hf (4*k) (by omega)
    rw [Nat.mul_succ, sum_range_add]
    push_cast
    linarith only [h₁,h₂]


def periodCharge (q i u : ℕ) : ℝ :=
  if 3 ≤ i ∧ i+1 < q then (κ:ℝ)*(u:ℝ) else 0

theorem periodCharge_nonneg (q i u : ℕ) : 0 ≤ periodCharge q i u := by
  unfold periodCharge
  split
  · exact mul_nonneg kappa_pos.le (Nat.cast_nonneg u)
  · exact le_rfl

/-- Drop at most three incomplete end slices after the first three and
before the terminal layer. -/
theorem period_sum {q : ℕ} {u : ℕ → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hq : 7 < q)
    (hf : ∀ t, 3 ≤ t → t+4 < q → 4*U ≤ ∑ i ∈ range 4, (u (t+i):ℝ)) :
    (κ:ℝ)*((q:ℝ)-7)*U ≤ ∑ i ∈ range q, periodCharge q i (u i) := by
  let k := (q-4)/4
  have hk : 3+4*k < q := by unfold k; omega
  have hk' : (q:ℝ) ≤ 4*k+7 := by
    exact_mod_cast (show q ≤ 4*k+7 by unfold k; omega)
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => periodCharge q i (u i))
    (range_mono hk.le) (fun i _ _ => periodCharge_nonneg _ _ _)
  rw [sum_range_add] at hs
  apply le_trans _ hs
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => periodCharge_nonneg _ _ _)
  have h₁ : (q:ℝ)-7 ≤ 4*k := by linarith
  have h₂ : (κ:ℝ) * ((q:ℝ)-7) * U ≤ 4*k*((κ:ℝ)*U) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg kappa_pos.le hU)]
  apply h₂.trans
  apply group_four
  intro t ht
  have he := mul_le_mul_of_nonneg_left (hf (3+t) (by omega) (by omega)) kappa_pos.le
  rw [mul_sum, mul_left_comm] at he
  apply he.trans
  exact le_of_eq (sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [periodCharge, if_pos (show 3 ≤ 3+(t+i) ∧ 3+(t+i)+1 < q by omega),
      Nat.add_assoc])


/-- Exact S11 margin, combining the split mass and the input estimate. -/
theorem Passes.pay {d τ : ℕ} {ℓ B F h : ℝ} (hd : 550 ≤ d)
    (p : Passes (scale d) ℓ B F τ) (h₀ : 0 ≤ h) (hh : h ≤ 6000) :
    (baseline τ:ℝ) + (wire τ:ℝ) * √(scale d) * B * ℓ -
      (κ:ℝ) * ((inputLayers d τ:ℝ)-7) * demand B F h ≤ scale d * (2100 - 15*h) := by
  have hx := scale_ge hd
  have hp : 0 ≤ scale d := by linarith
  have hrate := (split_valid hd p.admissible).2.2.2
  have hcharge := mul_le_mul_of_nonneg_right hrate (demand_nonneg B F h₀)
  apply (sub_le_sub_left hcharge _).trans
  rcases p with ⟨rfl,rfl⟩ | ⟨hb,b,rfl,hf,hstop⟩
  · simpa only [demand, if_true, mul_zero, zero_mul, add_zero, mul_assoc] using
      empty_one_copy_bound hx h₀
  · have hF : 0 < F := lt_of_lt_of_le (by exact_mod_cast (table_certificate b).1) hf
    have hwire := wire_pos (table b).τ
    have h₂ := mul_le_mul_of_nonneg_left hstop
      (show 0 ≤ (wire (table b).τ:ℝ) * √(scale d) by positivity)
    rw [show (wire (table b).τ:ℝ) * √(scale d) *
      (√(scale d) * ((table b).p:ℝ) * F) =
      scale d * ((wire (table b).τ:ℝ) * (table b).p * F) by
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ (√(scale d)) (√(scale d)), ← sq, sq_sqrt hp]
        ring] at h₂
    rw [demand, if_neg hb.ne']
    have hy := one_copy_bound b hx hf hh
    linarith only [hy, h₂, mul_nonneg hp hF.le]

theorem idle_bound {J : ℕ} {B ℓ : ℝ} (hj : (J:ℝ) ≤ 4*B)
    (hb : 0 ≤ B) (hℓ : 1320 ≤ ℓ) :
    (2:ℝ)^J ≤ exp (3/1000*B*ℓ) := by
  rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul, exp_le_exp]
  have h := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg J)
  linarith only [h, hj, hb, mul_le_mul_of_nonneg_left hℓ hb]


/-- Final second-moment bound per record. The last negative term is kept
until after taking the square root to pay the record multiplicity. -/
theorem record_estimate {d τ J : ℕ} {ℓ B F h Z mass : ℝ} (hd : 550 ≤ d)
    (p : Passes (scale d) ℓ B F τ) (h₀ : 0 ≤ h) (hh : h ≤ 6000)
    (hℓ : 1320 * scale d ≤ ℓ) (hj : (J:ℝ) ≤ 4*B) (hm : 0 ≤ mass)
    (hz : Z * exp ((3/1000 + 5/100)*B*ℓ) ≤
      exp ((baseline τ:ℝ) + (wire τ:ℝ) * √(scale d) * B * ℓ))
    (hr : mass ≤ Z * exp (-((κ:ℝ) * ((inputLayers d τ:ℝ)-7) * demand B F h))) :
    (2:ℝ)^J * mass ≤ exp (scale d * (2100 - 15*h) - 5/100 * B * ℓ) := by
  have hwidth : 1320 ≤ ℓ := by linarith [scale_ge hd]
  have hcost := mul_le_mul (idle_bound hj p.nonneg hwidth) hr hm (exp_pos _).le
  apply hcost.trans
  have hZ' := mul_le_mul_of_nonneg_right hz (exp_pos
    (-((κ:ℝ) * ((inputLayers d τ:ℝ)-7) * demand B F h) - 5/100 * B * ℓ)).le
  apply le_trans _ (hZ'.trans ?_)
  · apply le_of_eq
    rw [mul_left_comm, mul_assoc Z, ← exp_add, ← exp_add]
    congr 2
    ring
  · rw [← exp_add, exp_le_exp]
    linarith only [p.pay hd h₀ hh]

end
end Paper.DepthProof
