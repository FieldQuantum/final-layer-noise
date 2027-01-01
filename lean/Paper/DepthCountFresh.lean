import Paper.DepthCountTilt

/-!
# Fresh wires in the forward recursion (SM S11)

A matching may read a fresh bit directly, or xor it with a previous
label or a second fresh bit. Exposing one distinct fresh endpoint per
edge after all other labels shows that these disagreements are fair bits.
-/
set_option autoImplicit false

namespace Paper.DepthCount

open Paper.DepthNumbers

variable {Ω : Type*} [Fintype Ω]

/-- The distribution of a sum of at most g fair bits. -/
def BitSum (w U : Ω → ℝ) (g : ℕ) : Prop :=
  ∃ n ≤ g, ∀ f : ℝ → ℝ, ∑ k, w k * f (U k) =
    ∑ t : Fin n → Bool, ((1/2 : ℝ)^n) * f (∑ i, ((t i).toNat : ℝ))

private def xorPerm {n : ℕ} (a : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun t i := t i ^^ a i
  invFun t i := t i ^^ a i
  left_inv t := by funext i; dsimp only; cases t i <;> cases a i <;> decide
  right_inv t := by funext i; dsimp only; cases t i <;> cases a i <;> decide

/-- A bijection exhibits the pivot bit on each monitored edge. The
second endpoint may use any reserved bit. -/
theorem bitSum_of_xor {n r : ℕ} (e : Ω ≃ ((Fin r → Bool) × (Fin n → Bool)))
    (a : (Fin r → Bool) → Fin n → Bool) {U : Ω → ℝ}
    (hu : ∀ k, U k = ∑ i, (((e k).2 i ^^ a (e k).1 i).toNat : ℝ)) :
    BitSum (fun _ : Ω => (1/2 : ℝ)^(n+r)) U (n+r) := by
  refine ⟨n, Nat.le_add_right _ _, ?_⟩
  intro f
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h (s : Fin r → Bool) :
      (∑ t : Fin n → Bool, (1/2 : ℝ)^(n+r) * f (U (e.symm (s,t)))) =
        (1/2 : ℝ)^r * ∑ t : Fin n → Bool, (1/2 : ℝ)^n * f (∑ i, ((t i).toNat : ℝ)) := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (xorPerm (a s))
    intro t
    rw [hu, e.apply_symm_apply, pow_add, mul_comm ((1/2 : ℝ)^n), mul_assoc]
    rfl
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    ← mul_pow, show (2 : ℝ) * (1/2) = 1 by norm_num, one_pow, one_mul]

theorem bitSum_zero {w : Ω → ℝ} (hw : ∑ k, w k = 1) (g : ℕ) :
    BitSum w (fun _ => 0) g := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  intro f
  rw [← Finset.sum_mul, hw]
  simp

theorem bitSum_moment {w U : Ω → ℝ} {g : ℕ} (h : BitSum w U g)
    {z : ℝ} (hz : 0 ≤ z) :
    ∑ k, w k * Real.exp (z * U k) ≤ (fairMoment z)^g := by
  obtain ⟨n,hn,hd⟩ := h
  refine le_trans (le_of_eq ?_) (pow_le_pow_right₀ (fairMoment_ge_one hz) hn)
  rw [hd (fun u => Real.exp (z*u))]
  have he : (∏ _i : Fin n, ∑ b : Bool, (1/2 : ℝ) * Real.exp (z * (b.toNat : ℝ))) =
      (fairMoment z)^n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp [Fintype.sum_bool, fairMoment]
    ring
  rw [← he, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Average the fresh labels under Cauchy--Schwarz. Two monitored
matchings can share labels or coincide. -/
theorem fresh_moment {w U V : Ω → ℝ} (hw : ∀ k, 0 ≤ w k) {g : ℕ}
    (hU : BitSum w U g) (hV : BitSum w V g) :
    ∑ k, w k * Real.exp ((κ : ℝ) * U k + κ * V k) ≤
      (fairMoment (2 * (κ : ℝ))) ^ g := by
  apply expCS _ _ _ hw (pow_nonneg (fairMoment_pos _).le _)
  · simpa only [mul_assoc] using
      bitSum_moment hU (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) kappa_pos.le)
  · simpa only [mul_assoc] using
      bitSum_moment hV (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) kappa_pos.le)

/-- One forward layer with fresh wires. The inner finite sum is over
gate coins conditional on fixed fresh labels. -/
theorem fresh_tilt {Γ : Type*} [Fintype Γ] {w U V : Ω → ℝ} (hw : ∀ k, 0 ≤ w k)
    {g : ℕ} (hU : BitSum w U g) (hV : BitSum w V g)
    {v X Y Φ' : Ω → Γ → ℝ} {m : Ω → ℕ}
    (hv : ∀ k j, 0 ≤ v k j) (hX : ∀ k, Perpendicular (v k) (X k) (m k))
    (hY : ∀ k, Perpendicular (v k) (Y k) (m k))
    {Φ u : ℝ} (hstep : ∀ k j, Φ' k j ≤ Φ-u+U k+V k + 2*m k + X k j + Y k j) :
    (4/3 : ℝ)^g * (∑ k, w k * ∑ j, v k j * Real.exp (-(Real.log (5/4) * m k)) *
        Real.exp ((κ : ℝ) * Φ' k j)) ≤
      Real.exp ((κ : ℝ) * (Φ-u) + 364/1000*g) := by
  calc
    _ ≤ (4/3 : ℝ)^g * (Real.exp ((κ : ℝ) * (Φ-u)) *
        ∑ k, w k * Real.exp ((κ : ℝ) * U k + κ * V k)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [mul_left_comm, ← Real.exp_add,
        show (κ : ℝ) * (Φ-u) + (κ * U k + κ * V k) = κ * (Φ-u+U k+V k) by ring]
      exact mul_le_mul_of_nonneg_left (tilt (hv k) (hX k) (hY k) (hstep k)) (hw k)
    _ ≤ (4/3 : ℝ)^g * (Real.exp ((κ : ℝ) * (Φ-u)) * (fairMoment (2 * (κ : ℝ)))^g) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (fresh_moment hw hU hV) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm, Real.exp_add, ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [mul_comm (364/1000 : ℝ), Real.exp_nat_mul]
      apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (fairMoment_pos _).le)
      rw [← Real.log_le_iff_le_exp (mul_pos (by norm_num) (fairMoment_pos _)),
        Real.log_mul (by norm_num) (fairMoment_pos _).ne']
      exact fresh_cost.le

end Paper.DepthCount
