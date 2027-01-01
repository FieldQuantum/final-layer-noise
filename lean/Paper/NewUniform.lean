import Paper.AllToAllBounds
import Paper.OperationalUniformLimit
import Paper.RoutePackingEffect
import Paper.SquareFarFull

/-!
# S8 of the arXiv export, independent perfect matchings

The finite result places the absolute depth constant before the register
size, accuracy, discarded set and readout strength. The two mean estimates
include the intermediate root mean square error in the last line of S8.
All averages use independent U(4) Haar gates and include the matching draws.

For the discussion, the two time intervals can be kept separate. Once the
number of layers beyond the first interval tends to infinity, convergence of
the mean error of the fair-bit sampler is equivalent to divergence of the
expected number of replacements. No statement about other samplers follows.
-/
set_option autoImplicit false

namespace Paper.NewUniform
open Filter Topology Real Paper.AllToAll Paper.Circuit
open Paper.OperationalUniform (haarMean fixed_transfer noisy_transfer noisy_mean_eq)
noncomputable section

/-- SM 2102–2117, including the RMS chain from SM 2250. The depth used in
each conclusion is the same. The set is chosen outside the expectation. -/
theorem proposition :
    ∃ C : ℝ, C = 100 ∧ 0 < C ∧
    ∀ (n d : ℕ) (ε : ℝ), Even n → 2 ≤ n → 0 < ε → ε < 1/2 → C * log ((n:ℝ)/ε) ≤ d →
    (∀ S : Finset (Fin n),
      let E₂ := haarMean d (fun ψ => fixedError S ψ ^ 2)
      4 * E₂ ≤ (1/2:ℝ)^S.card + ε^2 ∧
      (2 * (log (1/ε) / log 2) ≤ (S.card:ℝ) →
        haarMean d (fixedError S) ≤ √E₂ ∧ √E₂ ≤ ε / √2 ∧ ε / √2 ≤ ε)) ∧
    (∀ (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
      let E₂ := haarMean d (fun ψ : State (Fin n) => noisyError h₀ h₁ ψ ^ 2)
      4 * E₂ ≤ (1-γ/2)^n + ε^2 ∧
      (4 * log (1/ε) ≤ n * γ →
        haarMean d (noisyError (V := Fin n) h₀ h₁) ≤ √E₂ ∧
        √E₂ ≤ ε / √2 ∧ ε / √2 ≤ ε)) := by
  refine ⟨100, rfl, by norm_num, ?_⟩
  intro n d ε he hn he₀ he₁ hd
  have hev : Even (Fintype.card (Fin n)) := by simpa using he
  obtain ⟨hs, hg⟩ := uniform_sampling_log he hn he₀ he₁ hd
  constructor
  · intro S
    dsimp only
    have ht : haarMean d (fixedError S) = expectation d (fixedError S) :=
      fixed_transfer d S continuous_id
    rw [ht, fixed_transfer d S (g := fun x => x ^ 2) (continuous_id.pow 2)]
    refine ⟨(hs S).1, fun hk => ?_⟩
    exact mean_tv_chain hev he₀ (continuous_fixedError S)
      ((hs S).1.trans (add_le_add (fixed_threshold he₀ hk) le_rfl))
  · intro γ h₀ h₁
    dsimp only
    rw [noisy_mean_eq, noisy_transfer d h₀ h₁ (g := fun x => x ^ 2) (continuous_id.pow 2)]
    refine ⟨(hg γ h₀ h₁).1, fun hr => ?_⟩
    have ht := depol_exp_threshold he₀ h₁ hr
    exact mean_tv_chain hev he₀ (continuous_noisyError h₀ h₁)
      ((hg γ h₀ h₁).1.trans (add_le_add (ht.1.trans ht.2) le_rfl))

/-- The two extreme discarded sets and the two extreme channel strengths.
The equalities are pointwise on every normalized state, before circuit averaging. -/
theorem output_endpoints {V : Type} [LinearOrder V] [Fintype V]
    (ψ : State V) (hψ : normSqState ψ = 1) :
    fixedError ∅ ψ = OperationalUniform.idealError ψ ∧
    noisyError (le_refl 0) zero_le_one ψ = OperationalUniform.idealError ψ ∧
    fixedError Finset.univ ψ = 0 ∧ noisyError zero_le_one (le_refl 1) ψ = 0 := by
  have hs := bornProb_sum ψ hψ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fixedError, Finset.sdiff_empty, SquareFar.tv_full, OperationalUniform.idealError]
    congr 1
    funext x
    simp [SquareFar.uniform]
  · rw [noisyError, SquareFar.noisyBorn_depolarizing, RoutePacking.depol_zero]
    rfl
  · rw [fixedError, Finset.sdiff_self]
    have ht : Sampler.marginalDist (bornProb ψ) (∅ : Finset V) =
        SquareFar.uniform ↥(∅ : Finset V) := by
      funext y
      have ha : Finset.univ.filter (Sampler.agreeOn ∅ (Sampler.pad ∅ y)) = Finset.univ := by
        ext x
        simp [Sampler.agreeOn]
      simp [Sampler.marginalDist, Sampler.marginalOn, ha, hs, SquareFar.uniform]
    simp [ht, FinalLayer.tv]
  · rw [noisyError, SquareFar.noisyBorn_depolarizing]
    have ht : SquareFar.depol 1 (bornProb ψ) = SquareFar.uniform V := by
      funext x
      simp only [SquareFar.depol, FinalLayer.push, SquareFar.depBit_replace, one_mul, sub_self,
        zero_mul, add_zero, ← Finset.sum_mul, hs, uniform_product]
    simp [ht, FinalLayer.tv]

variable {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {γ : ι → ℝ}

/-- The first interval length in SM 2193 plus any diverging number of
additional layers eventually covers the exact two ceilings for every fixed
accuracy. In particular the additional length need not be logarithmic. -/
theorem eventual_depth (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (d i : ℝ) - log (n i) / crossExponent) l atTop) (ε : ℝ) :
    ∀ᶠ i in l, sufficientDepth (n i) ε ≤ d i := by
  let s : ℕ := ⌈log (massCap / ε^2) / log (10/9)⌉₊
  filter_upwards [tendsto_atTop.mp hn 2, tendsto_atTop.mp hd (1 + (s:ℝ))] with i hni hdi
  have hp : (1:ℝ) ≤ n i := by exact_mod_cast (show 1 ≤ n i by omega)
  have ht := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hp) crossExponent_bounds.1.le)
  change ⌈log (n i) / crossExponent⌉₊ + s ≤ d i
  have h : (⌈log (n i) / crossExponent⌉₊ : ℝ) + (s:ℝ) ≤ d i := by linarith
  exact_mod_cast h

/-- Correct limiting criterion for the U(4) experiment at any depth with
diverging surplus over the first time interval, with arbitrary rates in [0,1]. -/
theorem haarMean_tv_iff (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : Tendsto (fun i => (d i : ℝ) - log (n i) / crossExponent) l atTop) :
    Tendsto (fun i => haarMean (d i)
      (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) ↔
      Tendsto (fun i => (n i : ℝ) * γ i) l atTop := by
  simp_rw [noisy_mean_eq]
  constructor
  · refine OperationalUniform.necessary_count h₀ h₁ hn he ?_
    filter_upwards [tendsto_atTop.mp hn 2, tendsto_atTop.mp hd 1] with i hni hdi
    have hp := div_nonneg (log_nonneg
      (by exact_mod_cast (show 1 ≤ n i by omega) : (1:ℝ) ≤ n i)) crossExponent_bounds.1.le
    exact Nat.cast_pos.mp (show (0:ℝ) < d i by linarith)
  intro hr
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hε : 0 < δ / 2 := by positivity
  filter_upwards [he, tendsto_atTop.mp hn 2, eventual_depth hn hd (δ / 2),
    tendsto_atTop.mp hr (4 * log (1 / (δ / 2)))] with i hei hni hdi hri
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mean_noisy_nonneg hei (d i) (h₀ i) (h₁ i))]
  exact (((uniform_sampling_sufficientDepth hei hni hε hdi).2 _
    (h₀ i) (h₁ i)).2 hri).trans_lt (by linarith)

theorem inverse_exponent : crossExponent⁻¹ ≤ 15 := by
  rw [← one_div, div_le_iff₀ crossExponent_bounds.1]
  linarith [crossExponent_lower]

/-- Any fixed logarithmic coefficient above the inverse exponent of SM 2178
works. The coarser bound 1/α ≤ 15 already covers coefficient 100. -/
theorem log_depth_iff {b : ℝ} (hb : crossExponent⁻¹ < b)
    (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, b * log (n i) ≤ (d i : ℝ)) :
    Tendsto (fun i => haarMean (d i)
      (noisyError (V := Fin (n i)) (h₀ i) (h₁ i))) l (𝓝 0) ↔
      Tendsto (fun i => (n i : ℝ) * γ i) l atTop := by
  apply haarMean_tv_iff h₀ h₁ hn he
  have hl : Tendsto (fun i => (b-crossExponent⁻¹) * log (n i)) l atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop (sub_pos.mpr hb)
  refine tendsto_atTop.mpr fun A => ?_
  filter_upwards [hd, tendsto_atTop.mp hl A] with i hdi hai
  rw [div_eq_mul_inv]
  linarith

end
end Paper.NewUniform
