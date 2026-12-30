import Paper.DepthCountConnector

/-!
# The weighted one-step inequality (SM S11)

Each perpendicular matching admits its own grouping of the fair gate
coins. No independence is assumed between those two groupings.
-/
set_option autoImplicit false

namespace Paper.DepthCount

open Paper.DepthNumbers

section Finite

variable {Ω : Type*} [Fintype Ω]

/-- Distributional expression for grouping facing gates into disjoint
connectors. Unused fair coins can be added freely. -/
def Perpendicular (w X : Ω → ℝ) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Connector) (p : Bool),
    (∀ i, (c i).valid) ∧ (∑ i, (c i).charge) = m ∧
    ∀ f : ℝ → ℝ, ∑ k, w k * f (X k) =
      ∑ t : Fin n → Bits, ((1/4 : ℝ)^n) * f (∑ i, ((c i).gain p (t i) : ℝ))

private theorem factor (n : ℕ) (c : Fin n → Connector) (p : Bool) (z : ℝ) :
    (∑ t : Fin n → Bits, ((1/4 : ℝ)^n) * Real.exp
      (z * ((∑ i, ((c i).gain p (t i) : ℝ)) - ↑(∑ i, (c i).charge)))) =
    ∏ i, (c i).moment p z := by
  unfold Connector.moment
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
  simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_mul, mul_comm ((4 : ℝ)⁻¹ ^ n)]

theorem perpendicular_moment {w X : Ω → ℝ} {m : ℕ} (h : Perpendicular w X m)
    {z : ℝ} (hz : 0 ≤ z) :
    ∑ k, w k * Real.exp (z * (X k - m)) ≤
      Real.exp (m * Real.log (fairMoment (-(2 * z))) / 2) := by
  obtain ⟨n,c,p,hc,hm,hd⟩ := h
  subst m
  rw [hd (fun x => Real.exp (z * (x - ↑(∑ i, (c i).charge)))), factor,
    Real.exp_half, Real.exp_nat_mul, Real.exp_log (fairMoment_pos _)]
  refine (Real.le_sqrt (Finset.prod_nonneg fun i _ => Connector.moment_nonneg (c i) p z)
    (pow_nonneg (fairMoment_pos _).le _)).mpr ?_
  rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => sq_nonneg _) fun i _ =>
    (c i).moment_sq (hc i) p hz

/-- Cauchy--Schwarz for two exponential moments on the same finite coin space. -/
theorem expCS (w X Y : Ω → ℝ) (hw : ∀ k, 0 ≤ w k) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∑ k, w k * Real.exp (2 * X k) ≤ b)
    (hY : ∑ k, w k * Real.exp (2 * Y k) ≤ b) :
    ∑ k, w k * Real.exp (X k + Y k) ≤ b := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => Real.sqrt (w k) * Real.exp (X k))
    (fun k => Real.sqrt (w k) * Real.exp (Y k))
  have e1 (k : Ω) :
      Real.sqrt (w k) * Real.exp (X k) * (Real.sqrt (w k) * Real.exp (Y k)) =
      w k * Real.exp (X k + Y k) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw k), Real.exp_add]
  have e2 (k : Ω) (x : ℝ) : (Real.sqrt (w k) * Real.exp x)^2 = w k * Real.exp (2 * x) := by
    rw [mul_pow, Real.sq_sqrt (hw k), two_mul, Real.exp_add, sq]
  simp_rw [e1, e2] at hc
  refine le_of_sq_le_sq (hc.trans ?_) hb
  rw [sq]
  exact mul_le_mul hX hY (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (Real.exp_pos _).le) hb

theorem two_perpendicular {w X Y : Ω → ℝ} (hw : ∀ k, 0 ≤ w k) {m : ℕ}
    (hX : Perpendicular w X m) (hY : Perpendicular w Y m) :
    ∑ k, w k * Real.exp ((κ : ℝ) * (X k - m) + κ * (Y k - m)) ≤
      Real.exp (m * Real.log (fairMoment (-(4 * (κ : ℝ)))) / 2) := by
  apply expCS _ _ _ hw (Real.exp_pos _).le
  · simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
      perpendicular_moment hX (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) kappa_pos.le)
  · simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
      perpendicular_moment hY (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) kappa_pos.le)

/-- One layer of the tilted update. The pointwise potential comparison
comes from the three rows of the cyclic-order table. -/
theorem tilt {w X Y Φ' : Ω → ℝ} (hw : ∀ k, 0 ≤ w k) {m : ℕ}
    (hX : Perpendicular w X m) (hY : Perpendicular w Y m) {base : ℝ}
    (hstep : ∀ k, Φ' k ≤ base + 2*m + X k + Y k) :
    ∑ k, w k * Real.exp (-(Real.log (5/4) * m)) * Real.exp ((κ : ℝ) * Φ' k) ≤
      Real.exp ((κ : ℝ) * base) := by
  let c := (κ : ℝ) * base + (4 * (κ : ℝ) - Real.log (5/4)) * m
  calc
    _ ≤ Real.exp c * ∑ k, w k * Real.exp ((κ : ℝ) * (X k - m) + κ * (Y k - m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (hw k)
      rw [Real.exp_le_exp]
      unfold c
      linarith only [mul_le_mul_of_nonneg_left (hstep k) kappa_pos.le]
    _ ≤ Real.exp c * Real.exp (m * Real.log (fairMoment (-(4 * (κ : ℝ)))) / 2) :=
      mul_le_mul_of_nonneg_left (two_perpendicular hw hX hY) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold c
      have hs : 0 ≤ Real.log (5 / 4) - 4 * (κ : ℝ) -
          Real.log (fairMoment (-(4 * (κ : ℝ)))) / 2 := le_trans (by norm_num) tilt_slack.le
      linarith only [mul_nonneg hs (Nat.cast_nonneg (α := ℝ) m)]

end Finite
end Paper.DepthCount
