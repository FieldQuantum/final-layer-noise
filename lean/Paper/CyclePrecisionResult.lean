import Paper.CyclePrecisionMean

/-!
# The depolarization theorem from a scale estimate

Both the article's threshold and the stronger size-independent condition
on the loss count are supported. K is the integer in the executable width
rule. Z is the sufficient loss constant. All constants are chosen before
the side length, accuracy, noise, and oracle replies.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.ReadoutSeeds
open Paper.CycleCircuit Paper.OracleInput Paper.CycleColumns
open Paper.SpecialUnitary (SU4 embed productHaar)
variable {σ : ℕ → Fin 4} {L d K M A : ℕ} {C c γ ε Z : ℝ}

/-- The first condition is the size-independent rate. The second is
the condition in the main article. -/
def Sufficient (Z : ℝ) (n : ℕ) (γ ε : ℝ) : Prop :=
  Z * log (2/ε) ≤ (n:ℝ) * γ ∨ Z * log (n/ε) / n ≤ γ

theorem rate_of_sufficient (hZ : 0 < Z) (hL : 1 ≤ L) (hε : 0 < ε)
    (hr : Sufficient Z (L*L) γ ε) :
    L = 1 ∨ Z * log (2/ε) ≤ ↑(L*L) * γ := by
  rcases hr with hr|hr
  · exact Or.inr hr
  by_cases h1 : L = 1
  · exact Or.inl h1
  have hn : (2:ℝ) ≤ ↑(L*L) := by
    exact_mod_cast (show 2 ≤ L*L by nlinarith [show 2 ≤ L by omega])
  right
  rw [mul_comm _ γ]
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn hε.le))
    hZ.le).trans ((div_le_iff₀ (by linarith : (0:ℝ) < ↑(L*L))).mp hr)

/-- The integer reciprocal parameter can be supplied with just a factor
two of slack relative to the prescribed reciprocal accuracy. -/
theorem inverse_parameter (hε : 0 < ε) (hε' : ε ≤ 1) :
    1 ≤ ε * ⌈1/ε⌉₊ ∧ (⌈1/ε⌉₊ : ℝ) ≤ 2/ε := by
  have hl := Nat.le_ceil (1/ε)
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 1/ε by positivity)
  constructor
  · rw [mul_comm, ← div_le_iff₀ hε]
    exact hl
  · apply hu.le.trans
    rw [le_div_iff₀ hε,add_mul,div_mul_cancel₀ _ hε.ne',one_mul]
    linarith

/-- The complexity hypothesis is only the answer time/length model.
The truth of the answer is required at the two explicit precisions.
A single bit budget works for every admissible answer and every seed. -/
def Runtime (σ : ℕ → Fin 4) (d K : ℕ) : Prop :=
  ∀ T j : ℕ, ∃ B k : ℕ, ∀ (L M : ℕ) (U : Gates σ L d)
    (γ : ℝ) (z : Raw σ L d) (a : Dyad),
    let A := allowance d T j (L*L) M
    Supplied U γ A M z a →
    HeadersFit L d K M A (setupWidth d K A (L*L) M) ∧
    SamplerFits (stage (wire A M z)).1 d (gateBits L d M) (rows L K M)
      (bits (L*L) M) (ticketsFor L A M a) (2^bits (L*L) M / 2) ∧
    ∀ seed : Tape L M, bitCharge A K M z a seed ≤ B*(L*L + M + 1)^k

theorem runtime (σ : ℕ → Fin 4) (d K : ℕ) : Runtime σ d K := by
  intro T j
  obtain ⟨B,k,h⟩ := time_uniform d K T j
  exact ⟨B,k,fun L M U γ z a hs =>
    ⟨headers_fit _ _ _ _ _, program_fits hs K, h σ L M U γ z a hs⟩⟩

/-- The first two conclusions do not constrain how legal answers are
selected. The last states the ordinary Haar expectation of the exact
program error for a measurable selection. -/
def Accuracy (σ : ℕ → Fin 4) (L d K M : ℕ) (ε : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) : Prop :=
  let μ := productHaar (Index σ L d)
  let B := majorant σ L d K M γ
  (Integrable B μ ∧ (∫ S, B S ∂μ) ≤ ε) ∧
  (∀ (A : ℕ) (S : Ensemble σ L d) (z : Raw σ L d) (a : Dyad),
    Supplied (embed S) γ A M z a → actualError hγ hγ' A K M S z a ≤ B S) ∧
  ∀ (A : ℕ) (z : Ensemble σ L d → Raw σ L d) (a : Ensemble σ L d → Dyad),
    Measurable z → Measurable a → (∀ S, Supplied (embed S) γ A M (z S) (a S)) →
    let F := fun S => actualError hγ hγ' A K M S (z S) (a S)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε

structure Simulation (σ : ℕ → Fin 4) (d K : ℕ) (Z : ℝ) : Prop where
  widthPositive : 0 < K
  ratePositive : 0 < Z
  time : Runtime σ d K
  seed : ∀ L M, Fintype.card (Tape L M) = 2 ^ randomBits (L*L) M
  randomness : PolynomialIn randomBits
  precision : PolynomialIn (request d)
  accurate : ∀ (L M : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    1 ≤ ε * M → Sufficient Z (L*L) γ ε →
    ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1), Accuracy σ L d K M ε hγ hγ'

theorem simulation_with_constants (h : GroupAssembly.Scale σ d C c)
    (hK : WidthConstant C c K) (hk : 0 < K) (hZ : 0 < Z)
    (hz : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) :
    Simulation σ d K Z := by
  refine ⟨hk,hZ,runtime σ d K,seed_size,randomBits_polynomial,request_polynomial d,?_⟩
  intro L M γ ε hL hε hε' hM hrate hγ hγ'
  have hr := (rate_of_sufficient hZ hL hε hrate).imp_right ((hz ε hε hε').trans ·)
  exact ⟨majorant_mean h hK hk hL hγ hγ' hε hM hr,
    fun _ _ _ _ hs => actualError_le hγ hγ' K hs,
    fun _ _ _ => actualError_mean h hK hk hL hγ hγ' hε hM hr⟩

theorem simulation_of_scale (h : GroupAssembly.Scale σ d C c) :
    ∃ (K : ℕ) (Z : ℝ), Simulation σ d K Z := by
  obtain ⟨K,hk,hK⟩ := width_constant h.pos C
  obtain ⟨Z,hZ,hz⟩ := h.sampling_constant
  exact ⟨K,Z,simulation_with_constants h hK hk hZ hz⟩

end Paper.CyclePrecision
