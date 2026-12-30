import Paper.SquareFar

/-!
# S6, coupling ideal and noisy samples on any prescribed subset

The coupling starts with the actual ideal law and independently replaces
each bit with a fair bit at rate γ. The agreement probability on any
prescribed subset is exact. All bounds hold pointwise in the circuit and
even allow varying circuit depths in the row asymptotics.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
open Filter Topology Asymptotics
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Explicit joint law of the ideal and noisy full strings. -/
def coupled (γ : ℝ) (p : (V → Bool) → ℝ) (x y : V → Bool) :=
  p x * ∏ i, depBit γ (x i) (y i)

omit [DecidableEq V] in
theorem coupled_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (x y : V → Bool) :
    0 ≤ coupled γ p x y :=
  mul_nonneg (hp x) (prod_nonneg fun _ _ => (depBit_stochastic h0 h1).1 _ _)

theorem coupled_left {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : (V → Bool) → ℝ) (x : V → Bool) : ∑ y, coupled γ p x y = p x := by
  unfold coupled
  rw [← mul_sum, ← Fintype.prod_sum (fun i b => depBit γ (x i) b)]
  simp only [(depBit_stochastic h0 h1).2, prod_const_one, mul_one]

theorem coupled_right (γ : ℝ) (p : (V → Bool) → ℝ) (y : V → Bool) :
    ∑ x, coupled γ p x y = depol γ p y := rfl

theorem coupled_agreement {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1) (A : Finset V) :
    (∑ x, ∑ y, coupled γ p x y *
      (if Paper.Sampler.restrict A x = Paper.Sampler.restrict A y then 1 else 0)) =
      (1 - γ / 2) ^ A.card := by
  have he (x : V → Bool) : ∑ y, coupled γ p x y *
        (if Paper.Sampler.restrict A x = Paper.Sampler.restrict A y then 1 else 0) =
        p x * (1 - γ / 2) ^ A.card := by
    have h := marginal_product (fun i b => depBit γ (x i) b)
      (fun _ => (depBit_stochastic h0 h1).2 _) A (Paper.Sampler.restrict A x)
    rw [marginal_push, push] at h
    simp only [Paper.Sampler.restrict, depBit_eq, if_true, prod_const, card_univ,
      Fintype.card_coe] at h
    unfold coupled
    simp_rw [mul_assoc, ← mul_sum]
    congr 1
    simpa only [Paper.Sampler.restrict, eq_comm, depBit_eq] using h
  simp_rw [he, ← sum_mul, hs, one_mul]

theorem depol_tv {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    tv p (depol γ p) ≤ 1 - (1 - γ / 2) ^ Fintype.card V := by
  have hdiag (x : V → Bool) :
      coupled γ p x x ≤ min (p x) (depol γ p x) := by
    apply le_min
    · rw [← coupled_left h0 h1 p x]
      exact single_le_sum (fun y _ => coupled_nonneg h0 h1 hp x y) (mem_univ _)
    · rw [← coupled_right γ p x]
      exact single_le_sum (fun y _ => coupled_nonneg h0 h1 hp y x) (mem_univ _)
  have he : ∑ x, coupled γ p x x = (1 - γ / 2) ^ Fintype.card V := by
    simp only [coupled, depBit_eq, if_true, prod_const, card_univ, ← sum_mul, hs, one_mul]
  have h := sum_le_sum (s := univ) (fun x _ => hdiag x)
  rw [he, ← tv_overlap hs (depol_sum γ hs)] at h
  linarith

/-- Coupling bound and the union bound for an arbitrary prescribed set. -/
theorem marginal_perturbation {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (A : Finset V) :
    tv (marginalDist p A) (marginalDist (depol γ p) A) ≤ 1 - (1 - γ/2) ^ A.card ∧
    1 - (1 - γ/2) ^ A.card ≤ (A.card : ℝ) * γ / 2 := by
  constructor
  · rw [marginal_depol]
    have hn (z) : 0 ≤ marginalDist p A z := sum_nonneg fun x _ => hp x
    simpa only [Fintype.card_coe] using depol_tv h0 h1 hn (marginal_sum hs A)
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(γ/2) by linarith) A.card
    rw [← sub_eq_add_neg] at hb
    linarith

variable {L d : ℕ}

theorem circuit_marginal_perturbation {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (U : Gates L d) (A : Finset (Site L)) :
    tv (marginalDist (circuitBorn L d U) A)
      (marginalDist (noisyBorn (depolarizingChannel γ h0 h1) (circuitState L d U)) A) ≤
        1 - (1 - γ/2) ^ A.card ∧
    1 - (1 - γ/2) ^ A.card ≤ (A.card : ℝ) * γ / 2 := by
  rw [noisyBorn_depolarizing]
  exact marginal_perturbation h0 h1 (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) A

def row (r : Fin L) : Finset (Site L) := univ.image (fun c : Fin L => (r,c))

theorem row_card (r : Fin L) : (row r).card = L := by
  rw [row, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

def marginalError (γ : ℝ) (U : Gates L d) (A : Finset (Site L)) :=
  tv (marginalDist (circuitBorn L d U) A)
    (marginalDist (depol γ (circuitBorn L d U)) A)

theorem row_bound {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (U : Gates L d) (r : Fin L) :
    marginalError γ U (row r) ≤ 1 - (1 - γ/2) ^ L ∧
    1 - (1 - γ/2) ^ L ≤ (L : ℝ) * γ / 2 := by
  simpa only [marginalError, row_card] using
    marginal_perturbation h0 h1 (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) (row r)

/-- A family of arbitrary circuits and sets of at most one row's cardinality.
No relationship between the circuits at different lattice sizes is assumed. -/
theorem marginal_rate {γ f : ℕ → ℝ}
    (hγ : γ =O[atTop] (fun n : ℕ => f n / n))
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) (h1 : ∀ᶠ n in atTop, γ n ≤ 1)
    {D : ℕ → ℕ} (U : ∀ L, Gates L (D L)) (A : ∀ L, Finset (Site L))
    (hA : ∀ᶠ L in atTop, (A L).card ≤ L) :
    (fun L : ℕ => marginalError (γ (L^2)) (U L) (A L)) =O[atTop]
      (fun L : ℕ => f (L^2) / Real.sqrt (↑(L^2) : ℝ)) := by
  have hsq : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hc := (isBigO_refl (fun L : ℕ => (L : ℝ)) atTop).mul (hγ.comp_tendsto hsq)
  have he : (fun L : ℕ => (L : ℝ) * γ (L^2)) =O[atTop]
      (fun L : ℕ => f (L^2) / Real.sqrt (↑(L^2) : ℝ)) := by
    refine hc.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
    have hp : 0 < (L : ℝ) := by positivity
    simp only [Function.comp_apply, Nat.cast_pow, Real.sqrt_sq hp.le]
    field_simp
    ring
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) he
  filter_upwards [hsq.eventually h0, hsq.eventually h1, hA] with L hl hu ha
  have hp := marginal_perturbation hl hu (circuitBorn_nonneg _ _ (U L))
    (circuitBorn_sum _ _ (U L)) (A L)
  have hn : 0 ≤ marginalError (γ (L^2)) (U L) (A L) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hl), one_mul]
  apply (hp.1.trans hp.2).trans
  have ham := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ha) hl
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hl]

theorem row_log_rate {γ : ℕ → ℝ}
    (hγ : γ =O[atTop] (fun n : ℕ => Real.log n / (n : ℝ)))
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) (h1 : ∀ᶠ n in atTop, γ n ≤ 1)
    {D : ℕ → ℕ} (U : ∀ L, Gates L (D L)) (A : ∀ L, Finset (Site L))
    (hA : ∀ᶠ L in atTop, (A L).card ≤ L) :
    (fun L : ℕ => marginalError (γ (L^2)) (U L) (A L)) =O[atTop]
      (fun L : ℕ => Real.log (↑(L^2) : ℝ) / Real.sqrt (↑(L^2) : ℝ)) :=
  marginal_rate (f := fun n => Real.log n) hγ h0 h1 U A hA

theorem row_fixed_rate {γ : ℕ → ℝ}
    (hγ : γ =O[atTop] (fun n : ℕ => 1 / (n : ℝ)))
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n) (h1 : ∀ᶠ n in atTop, γ n ≤ 1)
    {D : ℕ → ℕ} (U : ∀ L, Gates L (D L)) (A : ∀ L, Finset (Site L))
    (hA : ∀ᶠ L in atTop, (A L).card ≤ L) :
    (fun L : ℕ => marginalError (γ (L^2)) (U L) (A L)) =O[atTop]
      (fun L : ℕ => 1 / Real.sqrt (↑(L^2) : ℝ)) :=
  marginal_rate (f := fun _ => 1) hγ h0 h1 U A hA

/-- Every prescribed row tends to its ideal marginal even at the larger rate. -/
theorem row_log_limit {γ : ℕ → ℝ}
    (hγ : γ =O[atTop] (fun n : ℕ => Real.log n / (n : ℝ)))
    (h0 : ∀ᶠ n in atTop, 0 ≤ γ n)
    {D : ℕ → ℕ} (U : ∀ L, Gates L (D L)) (A : ∀ L, Finset (Site L))
    (hA : ∀ᶠ L in atTop, (A L).card ≤ L) :
    Tendsto (fun L : ℕ => marginalError (γ (L^2)) (U L) (A L)) atTop (𝓝 0) := by
  have h1 := (hγ.trans_tendsto log_over_n).eventually_le_const zero_lt_one
  apply (row_log_rate hγ h0 h1 U A hA).trans_tendsto
  have hs : Tendsto (fun L : ℕ => (↑(L^2) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simp_rw [Real.sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp hs

end
end Paper.SquareFar
