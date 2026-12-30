import Paper.Heterogeneous

/-!
# SM S9. Directional readout and Pauli-twirled idling

The assignment-error convention here gives the probability of *one* on
replacement. Paper.Heterogeneous.localKernel takes the probability of zero.
For idling, the physical inequality on the two relaxation times is used
explicitly so that all four Kraus weights are nonnegative.
-/

set_option autoImplicit false
namespace Paper.Empirical

open Finset Real FinalLayer Paper.Heterogeneous Paper.ChannelsConcrete
noncomputable section

def assignment (e₀ e₁ : ℝ) : Bool → Bool → ℝ :=
  localKernel (e₀ + e₁) (1 - e₀ / (e₀ + e₁))

/-- The common erasure law realizes the two directional rates, including
the no-noise case. A sum greater than one would not define this erasure law. -/
theorem assignment_spec {e₀ e₁ : ℝ} (h₀ : 0 ≤ e₀) (h₁ : 0 ≤ e₁)
    (hs : e₀ + e₁ ≤ 1) :
    Stochastic (assignment e₀ e₁) ∧ assignment e₀ e₁ false true = e₀ ∧
      assignment e₀ e₁ true false = e₁ ∧
      assignment e₀ e₁ false false = 1 - e₀ ∧ assignment e₀ e₁ true true = 1 - e₁ := by
  have h : 0 ≤ e₀ + e₁ := add_nonneg h₀ h₁
  have hq : e₀ / (e₀ + e₁) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg h₀ h, ?_⟩
    rcases h.eq_or_lt with he | he
    · rw [← he, div_zero]
      exact zero_le_one
    · exact (div_le_one he).mpr (le_add_of_nonneg_right h₁)
  refine ⟨local_stochastic ⟨h, hs⟩ ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩, ?_⟩
  have hm : (e₀ + e₁) * (e₀ / (e₀ + e₁)) = e₀ := by
    rcases h.eq_or_lt with he | he
    · rw [← he, zero_mul]
      linarith
    · exact mul_div_cancel₀ _ he.ne'
  simp only [assignment, localKernel, bit, Bool.false_eq_true, ite_false, ite_true,
    Bool.true_eq_false, sub_sub_cancel, mul_sub, mul_one, mul_zero, hm]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem weak_readout :
    assignment (1 / 10000) (1 / 10000) = localKernel (2 / 10000) (1 / 2) := by
  unfold assignment
  norm_num

/-- A final Pauli Z changes only a sign of a computational basis amplitude. -/
theorem final_Z {V : Type*} (ψ : (V → Bool) → ℂ) (i : V) (x : V → Bool) :
    ‖(signBit (x i) : ℂ) * ψ x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
  cases e : x i <;> simp [signBit]

def idleX (a : ℝ) : ℝ := (1 - a) / 4
def idleZ (a b : ℝ) : ℝ := (1 + a - 2 * b) / 4
def idleI (a b : ℝ) : ℝ := 1 - idleX a - idleX a - idleZ a b

/-- pZ ≥ 0 is a real restriction on the fitted constants. -/
theorem idle_valid_iff (a b : ℝ) :
    (0 ≤ idleX a ∧ 0 ≤ idleZ a b ∧ 0 ≤ idleI a b) ↔
      a ≤ 1 ∧ 2 * b ≤ 1 + a ∧ 0 ≤ 1 + a + 2 * b := by
  unfold idleI idleZ idleX
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem idle_relaxation {τ T₁ T₂ : ℝ} (ht : 0 ≤ τ) (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (hphys : T₂ ≤ 2 * T₁) :
    let a := exp (-τ / T₁)
    let b := exp (-τ / T₂)
    0 ≤ idleX a ∧ 0 ≤ idleZ a b ∧ 0 ≤ idleI a b := by
  intro a b
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hA : a ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) h₁.le)
  have hB : b ^ 2 ≤ a := by
    unfold a b
    rw [pow_two, ← exp_add, exp_le_exp, ← add_div, div_le_div_iff₀ h₂ h₁]
    nlinarith [mul_le_mul_of_nonneg_left hphys ht]
  exact (idle_valid_iff a b).mpr ⟨hA, by linarith [sq_nonneg (b - 1)], by linarith⟩

theorem idle_sum (a b : ℝ) : idleI a b + idleX a + idleX a + idleZ a b = 1 := by
  unfold idleI
  ring

def idleChannel (a b : ℝ) (hx : 0 ≤ idleX a) (hz : 0 ≤ idleZ a b)
    (hi : 0 ≤ idleI a b) : QubitChannel :=
  pauliChannel (idleI a b) (idleX a) (idleX a) (idleZ a b) hi hx hx hz (idle_sum a b)

private theorem sqrt_product {x : ℝ} (hx : 0 ≤ x) :
    (√x : ℂ) * (√x : ℂ) = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

theorem idle_apply {a b : ℝ} (hx : 0 ≤ idleX a) (hz : 0 ≤ idleZ a b)
    (hi : 0 ≤ idleI a b) (ρ : Mat Qubit) :
    applyChannel (idleChannel a b hx hz hi) ρ =
    (idleI a b : ℂ) • ρ + (idleX a : ℂ) • (pauli 1 * ρ * pauli 1) +
      (idleX a : ℂ) • (pauli 2 * ρ * pauli 2) + (idleZ a b : ℂ) • (pauli 3 * ρ * pauli 3) := by
  simp only [applyChannel, idleChannel, pauliChannel, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, star_smul, Complex.star_def,
    Complex.conj_ofReal, pauli_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_product hi, sqrt_product hx, sqrt_product hz, pauli_zero, star_one, one_mul, mul_one]

/-- Applied to the article's density matrices, the unital twirl preserves
the transverse contractions b and the longitudinal contraction a, with no
constant shift of the z component. -/
theorem idle_bloch {a b : ℝ} (hx : 0 ≤ idleX a) (hz : 0 ≤ idleZ a b)
    (hi : 0 ≤ idleI a b) (u : Fin 3 → ℝ) :
    applyChannel (idleChannel a b hx hz hi) (blochDensity u) =
      blochDensity ![b * u 0, b * u 1, a * u 2] := by
  rw [idle_apply]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [blochDensity, Fin.sum_univ_three, sigma, pauli, idleI, idleX, idleZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem idle_readout {a b : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ idleX a)
    (hz : 0 ≤ idleZ a b) (hi : 0 ≤ idleI a b) :
    gammaEff (idleChannel a b hx hz hi) = 1 - a ∧
    (a < 1 → fillBias (idleChannel a b hx hz hi) = 1 / 2) := by
  have h := table1_pauli hi hx hx hz (idle_sum a b) (by unfold idleX; linarith)
  unfold idleChannel
  refine ⟨h.1.trans ?_, fun hlt => h.2 ?_⟩
  · unfold idleX
    ring
  · unfold idleX
    linarith

end
end Paper.Empirical
