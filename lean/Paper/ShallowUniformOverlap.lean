import Paper.ShallowUniformAffinity
import Paper.ShallowMoment
import Paper.ShallowPack
import Paper.ShallowProduct

/-!
# Fixed-schedule overlap on a collection of separated output sites
-/

set_option autoImplicit false

namespace Paper.ShallowUniform
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.AllToAll Paper.SpecialUnitary
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.SquareFar
open scoped Paper.SquareFar
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {γ : ℝ}

/-- Loss in the exponent from packing at least n/4^d sites, each with
expected squared bias at least (1−γ)²/5^d. -/
theorem packing_exponent {n k : ℕ} (h : n ≤ k * 4^d) (γ : ℝ) :
    (n:ℝ)*(1-γ)^2/(8*20^d) ≤ (k:ℝ) * ((1-γ)^2/8 * (1/5:ℝ)^d) := by
  have hk : (n:ℝ) ≤ (k:ℝ) * 4^d := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hk (sq_nonneg (1-γ))).trans_eq ?_
  rw [show (20:ℝ) = 4*5 by norm_num,mul_pow,div_pow,one_pow]
  field_simp
  ring

open Paper.ShallowProduct (keys keys_disjoint)

/-- The fixed-string law is used inside each integral. Local dependence on
pairwise disjoint gate coordinates is used when taking the expectation. -/
theorem schedule_lower (σ : Schedule V d) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    1 - Real.exp (-((Fintype.card V:ℝ)*(1-γ)^2/(8*20^d))) ≤
      ∫ U, noisyError h0 h1 (state (edges σ) (embed U)) ∂productHaar (Fin (edges σ).length) := by
  obtain ⟨J,hdis,hsize⟩ := ShallowPack.packing σ
  let μ := productHaar (Fin (edges σ).length)
  let f := fun (i : V) (U : Fin (edges σ).length → SU4) =>
    overlap h0 h1 i (state (edges σ) (embed U))
  let err := fun U => noisyError h0 h1 (state (edges σ) (embed U))
  have he : Integrable err μ := expectation_integrable (continuous_noisyError h0 h1) σ
  have hp : Integrable (fun U => ∏ i ∈ J, f i U) μ :=
    expectation_integrable (f := fun ψ => ∏ i ∈ J, overlap h0 h1 i ψ)
      (continuous_finset_prod _ fun i _ => continuous_overlap h0 h1 i) σ
  have hpoint (U) : 1 - err U ≤ ∏ i ∈ J, f i U := by
    have hs := state_norm (edges σ) (proper_edges σ) (embed U)
    refine product_overlap ?_ ?_ J (ShallowProduct.fixed_string (embed U) hdis h0 h1)
    · rw [noisyBorn_depolarizing]
      exact depol_nonneg h0 h1 (bornProb_nonneg _)
    · rw [noisyBorn_depolarizing]
      exact depol_sum _ (bornProb_sum _ hs)
  let δ := (1-γ)^2/8 * (1/5:ℝ)^d
  have hbound : 1 - (∫ U, err U ∂μ) ≤ Real.exp (-((Fintype.card V:ℝ)*(1-γ)^2/(8*20^d))) := by
    calc
      _ = ∫ U, 1 - err U ∂μ := by
        rw [integral_sub (integrable_const _) he,integral_const,measureReal_univ_eq_one,one_smul]
      _ ≤ ∫ U, ∏ i ∈ J, f i U ∂μ :=
        integral_mono ((integrable_const 1).sub he) hp hpoint
      _ = ∏ i ∈ J, ∫ U, f i U ∂μ := by
        apply integral_prod_local haarSU4 (keys σ) f
        · exact fun _ hi _ hj hne => keys_disjoint (hdis hi hj hne)
        intro i _ U W hw
        exact congrArg affinity (ShallowProduct.one_probability_local
          (U := embed U) (W := embed W) (i := i) (σ := σ)
          (fun k hk => congrArg Subtype.val (hw k hk)) h0 h1 false)
      _ ≤ ∏ _i ∈ J, Real.exp (-δ) := by
        refine prod_le_prod (fun _ _ => integral_nonneg fun _ => affinity_nonneg _) ?_
        intro i _
        exact (mean_overlap_site σ i h0 h1 (ShallowMoment.single_site σ i)).trans
          (Real.one_sub_le_exp_neg δ)
      _ ≤ _ := by
        rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,neg_le_neg_iff]
        exact packing_exponent hsize γ
  exact sub_le_comm.mp hbound

/-- Averaging the fixed-schedule estimate over independent uniform perfect
matchings keeps the same lower bound. -/
theorem ensemble_bounds (hv : Even (Fintype.card V)) (d : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    1 - Real.exp (-((Fintype.card V:ℝ)*(1-γ)^2/(8*20^d))) ≤
      expectation d (noisyError (V := V) h0 h1) ∧
    expectation d (noisyError (V := V) h0 h1) ≤ 1 := by
  haveI : Nonempty (Layer V) := layer_nonempty hv
  constructor
  · unfold expectation
    exact (avg_const (I := Schedule V d) _).symm.le.trans
      (avg_le fun σ => schedule_lower σ h0 h1)
  · refine le_trans ?_ (expectation_const hv d (1:ℝ)).le
    refine expectation_mono d (continuous_noisyError h0 h1) continuous_const ?_
    intro ψ hn
    rw [noisyError,noisyBorn_depolarizing]
    exact tv_upper (depol_nonneg h0 h1 (bornProb_nonneg ψ)) (depol_sum γ (bornProb_sum ψ hn))
      (fun _ => by unfold uniform; positivity) (uniform_sum _)

end
end Paper.ShallowUniform
