import Paper.ReleaseRates
import Paper.ReviewS8squareComparison

/-!
# Joint quantifiers in the abstract

Choose the integer sampler and the sufficient loss multiplier first.
After fixing the response tariff, a single monomial pays for the scan
and the direct sampler. Specialize the same constants to both rates.
The expected loss counts below refer to the ideal Bernoulli mask.
-/
set_option autoImplicit false
namespace Paper.ReleaseRates
open Real Filter Topology MeasureTheory
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.NewBranch
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.RouteQuantifiers (size size_ge_one)
open FinalLayer (maskWeight)
variable {σ : ℕ → Fin 4} {d K T j L p : ℕ} {γ ε Z P a c A : ℝ}

theorem power_price (hL : 1 ≤ L) (hP : 0 < P) (hA : 0 < A)
    (he : 0 < ε) (hi : 1/ε ≤ A*(size L)^a) (p : ℕ) :
    P * (size L/ε)^p ≤ (P*A^p) * (size L)^((⌈a⌉₊+1)*p) := by
  have hn := size_ge_one hL
  have hp := zero_lt_one.trans_le hn
  have ha : (size L)^a ≤ (size L)^⌈a⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn (Nat.le_ceil a)
  rw [mul_assoc, pow_mul, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hP.le
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = size L * (1/ε) := by ring
    _ ≤ size L * (A*(size L)^⌈a⌉₊) :=
      mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left ha hA.le)) hp.le
    _ = _ := by rw [pow_succ']; ring

def InversePowers (d K T j : ℕ) (Z P : ℝ) (p : ℕ) : Prop :=
  ∀ a c A : ℝ, 0 < a → Z*a < c → 0 < A →
    Tendsto (fun L => c*log (size L)/size L) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop,
      let n := size L
      let rate := c*log n/n
      0 < rate ∧ rate ≤ 1 ∧
      (∑ S : Finset (Site L), maskWeight rate S * (S.card:ℝ)) = c * log n ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ γ ε : ℝ,
        rate ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 → 1/ε ≤ A*n^a →
        Instance d K T j Z σ L γ ε ((P*A^p)*n^((⌈a⌉₊+1)*p))

def FixedErrors (d K T j : ℕ) (Z P : ℝ) (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    let m := Z*log (2/ε)
    0 < m ∧ Tendsto (fun L => m/size L) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop,
      let rate := m/size L
      0 < rate ∧ rate ≤ 1 ∧
      (∑ S : Finset (Site L), maskWeight rate S * (S.card:ℝ)) = m ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ γ : ℝ, rate ≤ γ → γ ≤ 1 →
        Instance d K T j Z σ L γ ε ((P/ε^p)*(size L)^p)

theorem grid_limit : Tendsto (fun L : ℕ => L*L) atTop atTop := by
  simpa only [sq] using
    (tendsto_pow_atTop (by decide : 2 ≠ 0) : Tendsto (fun L : ℕ => L^2) atTop atTop)

theorem inverse (hZ : 0 < Z) (hP : 0 < P)
    (h : FiniteRun d K Z (max T 16) (max j 1) P p) : InversePowers d K T j Z P p := by
  intro a c A ha hc hA
  have hc' := (mul_pos hZ ha).trans hc
  have heq := ReviewS8square.rate_at_size hc'.le
  constructor
  · apply ((ReviewS8square.rate_vanishes hc'.le).comp grid_limit).congr'
    filter_upwards [heq] with L hL
    simpa only [Function.comp_apply, size, mul_div_assoc] using hL
  filter_upwards [eventually_ge_atTop 2, heq, ReviewS8square.mean_lost_count hc'.le,
    surplus hZ hc hA] with L hL hγ hmean hs
  intro n rate
  have hn : 1 < n := by unfold n size; exact_mod_cast (show 1 < L*L by nlinarith)
  have hp := zero_lt_one.trans hn
  have hr : (SquareFar.admissibleRate c (L*L) : ℝ) = rate := hγ.trans (mul_div_assoc _ _ _).symm
  refine ⟨div_pos (mul_pos hc' (log_pos hn)) hp,hr ▸ (SquareFar.admissibleRate c (L*L)).property.2,
    ?_,?_⟩
  · rw [← hr]
    exact hmean
  intro σ hσ γ ε hg _ he hu hi
  exact of_finite h hσ (by omega) he hu (hs ε γ he hi hg)
    (power_price (by omega) hP hA he hi p)

theorem fixed (hZ : 0 < Z)
    (h : FiniteRun d K Z (max T 16) (max j 1) P p) : FixedErrors d K T j Z P p := by
  intro ε he hu m
  have hm : 0 < m := mul_pos hZ (log_pos ((lt_div_iff₀ he).mpr (by linarith)))
  have hn : Tendsto size atTop atTop := tendsto_natCast_atTop_atTop.comp grid_limit
  refine ⟨hm,tendsto_const_nhds.div_atTop hn,?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_atTop.mp hn m] with L hL hm'
  intro rate
  have hp := hm.trans_le hm'
  refine ⟨div_pos hm hp,(div_le_one hp).mpr hm',?_,?_⟩
  · rw [OracleInput.mask_mean,show Fintype.card (Site L) = L*L by simp [Site]]
    exact mul_div_cancel₀ m hp.ne'
  intro σ hσ γ hr _
  have hs : Sufficient Z (L*L) γ ε := Or.inl (by
    rw [mul_comm _ γ]
    exact (div_le_iff₀ hp).mp hr)
  exact of_finite h hσ hL he hu hs (by rw [div_pow]; ring_nf; exact le_rfl)

/-- A depth-only choice also supports the other arXiv conclusions with
the very same constants, including the fixed-count and readout samplers. -/
theorem both {C c : ℝ} (hZ : 0 < Z) (H : ArxivResults.Results d C c K Z) :
    ∀ T j : ℕ, ∃ P : ℝ, 0 < P ∧ ∃ p : ℕ,
      InversePowers d K T j Z P p ∧ FixedErrors d K T j Z P p := by
  intro T j
  obtain ⟨P,hP,p,h,_⟩ := H.finite (max T 16) (max j 1)
  exact ⟨P,hP,p,inverse hZ hP h,fixed hZ h⟩

theorem abstract_rates (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ P : ℝ, 0 < P ∧ ∃ p : ℕ,
        InversePowers d K T j Z P p ∧ FixedErrors d K T j Z P p := by
  obtain ⟨_,_,K,Z,_,_,hK,hZ,H⟩ := ArxivResults.complete hd
  exact ⟨K,Z,hK,hZ,both hZ H⟩

end Paper.ReleaseRates
