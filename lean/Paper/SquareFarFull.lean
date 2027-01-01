import Paper.SquareFarEmpty
import Paper.RoundingBridge

/-!
# S6, recovering the ideal full string from a supplied-mask sampler

The average is over a finite Bernoulli mask and the SU(4) circuit.
We keep the mask-specific total variations inside that average, which
allows the empty-mask contribution to be isolated. Both exact and
finite-random-word versions of the paper's sampler are included.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset FinalLayer MeasureTheory Filter Topology
open Paper.Circuit Paper.Sampler Paper.SpecialUnitary Paper.IntegerQuery
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Full strings and assignments on the full set have identical coordinates. -/
def fullEquiv (V : Type) [Fintype V] :
    (V → Bool) ≃ (↥(univ : Finset V) → Bool) where
  toFun := Paper.Sampler.restrict univ
  invFun z i := z ⟨i,mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem marginal_full (p : (V → Bool) → ℝ) (x : V → Bool) :
    marginalDist p univ (fullEquiv V x) = p x := by
  rw [marginal_push, push]
  change (∑ y, p y * if fullEquiv V y = fullEquiv V x then 1 else 0) = _
  simp

theorem tv_full (p : (V → Bool) → ℝ) (q : (↥(univ : Finset V) → Bool) → ℝ) :
    tv (marginalDist p univ) q = tv p (fun x => q (fullEquiv V x)) := by
  unfold tv
  rw [← Equiv.sum_comp (fullEquiv V)]
  simp_rw [marginal_full]

variable {L d : ℕ}

/-- A law given the actual circuit and the prescribed retained sites. -/
abbrev SuppliedLaw (L d : ℕ) :=
  Assignments L d → ∀ T : Finset (Site L), (↥T → Bool) → ℝ

def suppliedTV (Q : SuppliedLaw L d) (S : Finset (Site L)) (U : Assignments L d) :=
  tv (marginalDist (circuitBorn L d (embed U)) (univ \ S)) (Q U (univ \ S))

def IntegrableLaw (Q : SuppliedLaw L d) : Prop :=
  ∀ S, Integrable (suppliedTV Q S) (productHaar (Key L d))

def suppliedMean (Q : SuppliedLaw L d) (γ : ℝ) :=
  ∫ U, ∑ S, maskWeight γ S * suppliedTV Q S U ∂productHaar (Key L d)

def fullMean (Q : SuppliedLaw L d) :=
  ∫ U, tv (circuitBorn L d (embed U)) (fun x => Q U univ (fullEquiv _ x))
    ∂productHaar (Key L d)

theorem fullMean_nonneg (Q : SuppliedLaw L d) : 0 ≤ fullMean Q :=
  integral_nonneg fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem fullMean_eq (Q : SuppliedLaw L d) :
    fullMean Q = ∫ U, suppliedTV Q ∅ U ∂productHaar (Key L d) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  have ht (T : Finset (Site L)) (h : T = univ) :
      tv (circuitBorn L d (embed U)) (fun x => Q U univ (fullEquiv _ x)) =
        tv (marginalDist (circuitBorn L d (embed U)) T) (Q U T) := by
    subst T
    exact (tv_full _ _).symm
  exact ht _ (by ext; simp)

/-- Keeping just the empty-mask contribution, for any supplied-mask law. -/
theorem empty_mask_circuit {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {Q : SuppliedLaw L d} (hQ : IntegrableLaw Q) :
    emptyProbability (L^2) γ * fullMean Q ≤ suppliedMean Q γ := by
  unfold suppliedMean
  rw [integral_finset_sum _ (fun S _ => (hQ S).const_mul _), fullMean_eq]
  simp_rw [integral_const_mul]
  have h := empty_mask_le h0 h1
    (fun S => ∫ U, suppliedTV Q S U ∂productHaar (Key L d))
    (fun S => integral_nonneg fun _ =>
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
  simpa only [Site, Fintype.card_prod, Fintype.card_fin, sq] using h

def exactLaw (L d w : ℕ) : SuppliedLaw L d :=
  fun U T => rowSampler (circuitBorn L d (embed U)) T w

def seedWindow (L d w b : ℕ) : SuppliedLaw L d :=
  fun U T => seedLaw (embed U) w (L * L + b) b T

theorem exactLaw_integrable (L d w : ℕ) : IntegrableLaw (exactLaw L d w) := by
  intro S
  have hi := Paper.MainTheorems.integrable_tv_retained (d := d) (univ \ S) w
  have hp (V U : Gates L d) (e : SamePhase V U) :
      tv (marginalDist (circuitBorn L d V) (univ \ S))
        (rowSampler (circuitBorn L d V) (univ \ S) w) =
      tv (marginalDist (circuitBorn L d U) (univ \ S))
        (rowSampler (circuitBorn L d U) (univ \ S) w) := by rw [born_eq e]
  simpa only [one_mul, suppliedTV, exactLaw] using (transfer hi hp 1).1

theorem seedWindow_integrable (L d w b : ℕ) : IntegrableLaw (seedWindow L d w b) := by
  intro S
  simpa only [one_mul, Paper.Consequences.maskTV, suppliedTV, seedWindow] using
    mask_integrable L d w b S 1

theorem suppliedMean_exact (L d w : ℕ) (γ : ℝ) :
    suppliedMean (exactLaw L d w) γ = Paper.AdaptiveWindow.retainedError L d w γ :=
  (Paper.RoundingBridge.ideal_transfer L d w γ).2

/-- The inequality for the exact window error on the left of the main bound. -/
theorem empty_mask_window (L d w : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (1-γ)^(L^2) * fullMean (exactLaw L d w) ≤ Paper.AdaptiveWindow.retainedError L d w γ := by
  rw [← suppliedMean_exact]
  exact empty_mask_circuit h0 h1 (exactLaw_integrable _ _ _)

/-- A corresponding bound for the implemented finite-seed law. -/
theorem empty_mask_seed (L d w b : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (1-γ)^(L^2) * fullMean (seedWindow L d w b) ≤
      ∫ U, ∑ S, maskWeight γ S * Paper.Consequences.maskTV L d w b S (embed U)
        ∂productHaar (Key L d) :=
  empty_mask_circuit h0 h1 (seedWindow_integrable _ _ _ _)

/-- Exact loss factor and the polynomial consequence for arbitrary mask-aware
algorithms on a sequence of circuits of possibly different depths. -/
theorem recover_ideal_sequence {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) {D : ℕ → ℕ} (Q : ∀ L, SuppliedLaw L (D L))
    (hi : ∀ L, IntegrableLaw (Q L)) :
    Tendsto (costExponent γ) atTop (𝓝 0) ∧
      ∀ᶠ L : ℕ in atTop,
        fullMean (Q L) ≤ suppliedMean (Q L) (γ (L^2)) *
          (↑(L^2) : ℝ) ^ costExponent γ (L^2) ∧
        ∀ a : ℝ, suppliedMean (Q L) (γ (L^2)) ≤ (↑(L^2) : ℝ) ^ (-a) →
          fullMean (Q L) ≤ (↑(L^2) : ℝ) ^ (-a + costExponent γ (L^2)) := by
  refine ⟨costExponent_limit h h0, ?_⟩
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hu := (sublog_rate_zero h).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hs.eventually h0, hs.eventually hu, hs.eventually (eventually_gt_atTop 1)]
    with L hl hb hL
  have h1 : γ (L^2) < 1 := hb
  have he := empty_mask_circuit hl h1.le (hi L)
  exact ⟨recover_full hL h1 he, fun _ => recover_polynomial hL h1 he⟩

/-- The ideal sampler error tends to zero at any fixed polynomial target. -/
theorem recover_ideal_limit {γ : ℕ → ℝ} (h : Sublog γ)
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) {D : ℕ → ℕ} (Q : ∀ L, SuppliedLaw L (D L))
    (hi : ∀ L, IntegrableLaw (Q L)) {a : ℝ} (ha : 0 < a)
    (he : ∀ᶠ L : ℕ in atTop, suppliedMean (Q L) (γ (L^2)) ≤ (↑(L^2) : ℝ) ^ (-a)) :
    Tendsto (fun L => fullMean (Q L)) atTop (𝓝 0) := by
  obtain ⟨ht,hb⟩ := recover_ideal_sequence h h0 Q hi
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hn : Tendsto (fun L : ℕ => (↑(L^2) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hx : Tendsto (fun L : ℕ => (↑(L^2) : ℝ)^(-(a/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos ha)).comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun L => fullMean_nonneg (Q L)) ?_
  filter_upwards [hb, he, hs.eventually (ht.eventually_le_const (half_pos ha)),
    hn.eventually (eventually_ge_atTop 1)] with L hL hδ hc hp
  exact ((hL.2 a) hδ).trans (Real.rpow_le_rpow_of_exponent_le hp (by linarith))

end
end Paper.SquareFar
