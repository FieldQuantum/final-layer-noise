import Paper.ReviewOracleBinomial
import Paper.ReviewOracleRows
import Paper.ReviewOracleIdeal

/-!
# The conditioning and ideal-sampling comparisons of arXiv S6

The final implication uses an average of mask-specific TV distances.
Its premise is hypothetical and makes no hardness assumption. The
conditional reduction allows any supplied-mask law on the SU(4) circuit,
with arbitrary fixed schedule and depth, and controls each positive
inverse-polynomial exponent below the original exponent.
-/
set_option autoImplicit false
namespace Paper.NewFixed
open Finset Real Filter Topology MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.Sampler
open Paper.FixedCount
open Paper.SquareFar (Sublog costExponent)
open Paper.ReviewOracle (Laws distance masked full)
open Paper.SpecialUnitary (productHaar)
variable {σ : ℕ → Fin 4} {L n k : ℕ}

theorem complete_mask (hn : 1 ≤ n) : countMass n ((n:ℝ)/n) n = 1 := by
  simp [countMass, div_self (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne']

/-- The two steps of the conditional mean estimate separated by the modal probability. -/
theorem conditioning {V : Type} [Fintype V] [DecidableEq V]
    (hc : Fintype.card V = n) (hn : 1 ≤ n) (hk : k ≤ n)
    (f : Finset V → ℝ) (hf : ∀ S, 0 ≤ f S) :
    let p := (k:ℝ)/n
    let mass := countMass n p k
    let avg := ∑ S, maskWeight p S * f S
    0 < mass ∧ uniformMean k f ≤ avg/mass ∧ avg/mass ≤ ((n:ℝ)+1)*avg := by
  intro p mass avg
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
  have hnp : (n:ℝ)*p = k := mul_div_cancel₀ _ hn'.ne'
  have hm : 1 ≤ ((n:ℝ)+1)*mass := mode_mass hp hp' hk hnp
  have hmass : 0 < mass := pos_of_mul_pos_right (zero_lt_one.trans_le hm) (by positivity)
  have hw (S) : 0 ≤ maskWeight p S * f S :=
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) (hf S)
  refine ⟨hmass,?_,?_⟩
  · rw [ReviewOracle.conditioned hc hp hp' hk hnp f]
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hw S) hmass.le
  · rw [div_le_iff₀ hmass,mul_right_comm]
    exact le_mul_of_one_le_left (sum_nonneg fun S _ => hw S) hm

/-- This assertion is pointwise in the input circuit. It does not require an average. -/
theorem prescribed {d : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (U : Gates σ L d)
    (A : Finset (Site L)) :
    let p := born σ L d U
    let q := noisyBorn (depolarizingChannel γ h0 h1) (state σ L d U)
    tv (marginalDist p A) (marginalDist q A) ≤ 1-(1-γ/2)^A.card ∧
      1-(1-γ/2)^A.card ≤ A.card*γ/2 := by
  simp only [SquareFar.noisyBorn_depolarizing]
  exact ReviewOracle.coupling_bounds h0 h1 (born_sum σ L d U) (born_nonneg σ L d U) A

/-- Empty-mask recovery for arbitrary supplied laws. Q is indexed by
the retained set, hence Q univ corresponds to no losses. -/
theorem ideal_comparison {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) {d : ℕ → ℕ}
    (Q : ∀ L : ℕ, Laws σ L (d L))
    (hi : ∀ L R, Integrable (distance (Q L) R) (productHaar (Index σ L (d L)))) :
    Tendsto (costExponent γ) atTop (𝓝 0) ∧
    ∀ᶠ L : ℕ in atTop, let n := L*L
                       let δ := masked (Q L) (γ n)
                       full (Q L) ≤ δ * (n:ℝ)^costExponent γ n ∧
                       ∀ a : ℝ, δ ≤ (n:ℝ)^(-a) →
                         full (Q L) ≤ (n:ℝ)^(-a + costExponent γ n) := by
  refine ⟨SquareFar.costExponent_limit h h0,?_⟩
  have hx : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)
  have hu := (SquareFar.sublog_rate_zero h).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hx.eventually h0,hx.eventually hu,hx.eventually (eventually_gt_atTop 1)]
    with L hl hb hL
  have h1 : γ (L*L) < 1 := hb
  have he := ReviewOracle.isolate (Q L) (hi L) hl h1.le
  exact ⟨SquareFar.recover_full hL h1 he,fun _ => SquareFar.recover_polynomial hL h1 he⟩

theorem ideal_inverse {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) {d : ℕ → ℕ}
    (Q : ∀ L : ℕ, Laws σ L (d L))
    (hi : ∀ L R, Integrable (distance (Q L) R) (productHaar (Index σ L (d L))))
    {a : ℝ} (ha : 0 < a)
    (havg : ∀ᶠ L in atTop, masked (Q L) (γ (L*L)) ≤ (↑(L*L):ℝ)^(-a)) :
    (∀ᶠ L in atTop, full (Q L) ≤ (↑(L*L):ℝ)^(-(a/2))) ∧
    ∀ r : ℝ, 0 < r → r < a → ∀ᶠ L in atTop, full (Q L) ≤ (↑(L*L):ℝ)^(-r) := by
  suffices bound : ∀ r : ℝ, 0 < r → r < a →
      ∀ᶠ L in atTop, full (Q L) ≤ (↑(L*L):ℝ)^(-r) from
    ⟨bound (a/2) (half_pos ha) (half_lt_self ha),bound⟩
  intro r _ hr
  obtain ⟨ht,hf⟩ := ideal_comparison h h0 Q hi
  have hx : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)
  filter_upwards [hf,havg,hx.eventually (ht.eventually_le_const (sub_pos.mpr hr)),
    hx.eventually (eventually_ge_atTop 1)] with L he hδ hc hn
  have hp : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast hn
  exact ((he.2 a) hδ).trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith))

end Paper.NewFixed
