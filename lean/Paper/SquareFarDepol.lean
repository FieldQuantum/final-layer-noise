import Paper.ChannelsConcrete

/-!
# The depolarizing channel as a classical bit replacement

The computational-basis effects are diagonal even when the spectrum is
degenerate. This avoids any appeal to an eigenbasis choice or to an
extra random rotation. The identities hold at both endpoints and for
arbitrary entangled inputs.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Readout of one ideal bit after depolarization. -/
def depBit (γ : ℝ) : Bool → Bool → ℝ := readout (1 - γ / 2) (γ / 2)

/-- Local depolarization at readout on the whole register. -/
def depol (γ : ℝ) (p : (V → Bool) → ℝ) : (V → Bool) → ℝ :=
  push p (fun y x => ∏ v, depBit γ (y v) (x v))

theorem depBit_eq (γ : ℝ) (x y : Bool) :
    depBit γ x y = if x = y then 1 - γ / 2 else γ / 2 := by
  cases x <;> cases y <;> simp [depBit, readout, bit]

theorem depBit_replace (γ : ℝ) (x y : Bool) :
    depBit γ x y = γ * bit (1/2) y + (1-γ) * (if x = y then 1 else 0) := by
  cases x <;> cases y <;> simp [depBit_eq, bit] <;> ring

theorem depBit_stochastic {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Stochastic (depBit γ) := by
  constructor
  · intro x y
    rw [depBit_eq]
    split <;> linarith
  · intro x
    cases x <;> simp [Fintype.sum_bool, depBit_eq]

theorem depol_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (x : V → Bool) :
    0 ≤ depol γ p x :=
  sum_nonneg fun y _ => mul_nonneg (hp y)
    (prod_nonneg fun _ _ => (depBit_stochastic h0 h1).1 _ _)

theorem depol_sum (γ : ℝ) {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1) :
    ∑ x, depol γ p x = 1 := by
  unfold depol push
  rw [sum_comm, ← hs]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum, ← Fintype.prod_sum (fun v b => depBit γ (y v) b)]
  have hc (v : V) : ∑ b, depBit γ (y v) b = 1 := by
    cases h : y v <;> simp [Fintype.sum_bool, depBit_eq]
  simp only [hc, prod_const_one, mul_one]


/-- The exact Bernoulli-mask mixture, with a fair bit at each erased site. -/
theorem depol_mask_mixture (γ : ℝ) (p : (V → Bool) → ℝ) :
    depol γ p = push (maskWeight γ)
      (fun S => push (marginalDist p (univ \ S)) (fillKernel (1/2) S)) := by
  funext y
  unfold depol
  rw [push, push]
  simp_rw [depBit_replace, prod_add, powerset_univ, mul_sum,
    push_marginalDist_fillKernel]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  unfold maskWeight retained
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  ring

private lemma sqrt_mul {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The explicit entries of the Kraus readout effect. -/
theorem depolarizing_effect0 {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    effect0 (depolarizingChannel γ h0 h1) =
      Matrix.diagonal ![((1 - γ / 2 : ℝ) : ℂ), ((γ / 2 : ℝ) : ℂ)] := by
  have s0 := sqrt_mul (by linarith : 0 ≤ 1 - 3 * γ / 4)
  have sγ := sqrt_mul h0
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext i j
  unfold effect0 adjointChannel depolarizingChannel
  fin_cases i <;> fin_cases j
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, pauli, proj0, h4, map_ofNat]
    push_cast at s0 sγ ⊢
    linear_combination s0 + (1 / 4 : ℂ) * sγ
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, pauli, proj0]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, pauli, proj0]
  · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, pauli, proj0, h4, map_ofNat]
    push_cast at sγ ⊢
    linear_combination (1 / 4 : ℂ) * (1 - Complex.I ^ 2) * sγ - ((γ : ℂ) / 4) * Complex.I_sq

theorem depolarizing_entry {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (x : Bool) (a b : Qubit) :
    let N := depolarizingChannel γ h0 h1
    (if x then effect1 N else effect0 N) a b =
      if a = b then (depBit γ (qubitToBool a) x : ℂ) else 0 := by
  let N := depolarizingChannel γ h0 h1
  have h : effect1 N = 1 - effect0 N := by
    rw [eq_sub_iff_add_eq, add_comm, effect0_add_effect1]
  change (if x then effect1 N else effect0 N) a b = _
  rw [h, depolarizing_effect0 h0 h1]
  cases x <;> fin_cases a <;> fin_cases b <;>
    simp [depBit_eq, qubitToBool, Matrix.one_apply]

/-- The actual quantum noisy output law equals independent classical
depolarization of the Born probabilities, with no change to the input. -/
theorem noisyBorn_depolarizing {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ψ : State V) :
    noisyBorn (depolarizingChannel γ h0 h1) ψ = depol γ (bornProb ψ) := by
  funext x
  unfold noisyBorn depol push
  simp_rw [depolarizing_entry h0 h1]
  rw [Complex.re_sum, ← Equiv.sum_comp (configBoolEquiv V)]
  apply sum_congr rfl
  intro y _
  let a := configBoolEquiv V y
  rw [sum_eq_single a]
  · have hb (v : V) : qubitToBool (a v) = y v := by
      cases h : y v <;> simp [a, configBoolEquiv, boolToQubit, qubitToBool, h]
    change (star (ψ a) * (∏ v, if a v = a v then
      (depBit γ (qubitToBool (a v)) (x v) : ℂ) else 0) * ψ a).re = ‖ψ a‖ ^ 2 * _
    simp only [if_true, hb]
    rw [mul_right_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro b _ hne
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ v) (if_neg (Ne.symm hv)), mul_zero, zero_mul]
  · intro ha
    exact (ha (mem_univ _)).elim

end
end Paper.SquareFar
