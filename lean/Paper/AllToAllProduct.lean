import Paper.AllToAllLocalTrace

/-! # Born-law version of the product-input identities at all depths

This formulation includes depth zero, before the independent rotations
can be absorbed into a nonempty matching. At positive depth the law agrees
with the original zero-state circuit for every Born statistic. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.SpecialUnitary Paper.Sampler
open Paper.CircuitDisintegration (wordZ)
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

def diagonalLaw (ρ : Mat (Config V)) (x : V → Bool) : ℝ :=
  (ρ (configBoolEquiv V x) (configBoolEquiv V x)).re

omit [LinearOrder V] [Fintype V] in
theorem diagonalLaw_density (ψ : State V) : diagonalLaw (density ψ) = bornProb ψ := by
  funext x
  simp only [diagonalLaw,density,Matrix.of_apply,Complex.star_def,Complex.mul_conj',
    ← Complex.ofReal_pow,Complex.ofReal_re,bornProb]

def productAverage (d : ℕ) (f : ((V → Bool) → ℝ) → ℝ) : ℝ :=
  ∫ W, avg (fun σ : Schedule V d =>
    ∫ U, f (bornProb (applyGateList (zipGates (edges σ) (embed U)) (productInput W)))
      ∂productHaar (Fin (edges σ).length)) ∂inputHaar V

theorem productAverage_pos (hd : 0 < d) (f : ((V → Bool) → ℝ) → ℝ) :
    productAverage d f = expectation d (fun ψ => f (bornProb ψ)) := by
  have h (W : V → Gate Qubit) (σ : Schedule V d) :
      (∫ U, f (bornProb (applyGateList (zipGates (edges σ) (embed U)) (productInput W)))
        ∂productHaar (Fin (edges σ).length)) =
      ∫ U, f (bornProb (state (edges σ) (embed U))) ∂productHaar (Fin (edges σ).length) := by
    have h := absorb_input_integral (edges σ) (proper_edges σ) (schedule_covers hd σ)
      W (fun ρ => (f (diagonalLaw ρ) : ℂ))
    simp only [diagonalLaw_density,integral_complex_ofReal,Complex.ofReal_inj] at h
    exact h
  unfold productAverage
  simp_rw [h]
  simp [expectation]

theorem productAverage_zero (f : ((V → Bool) → ℝ) → ℝ) :
    productAverage 0 f = ∫ W, f (bornProb (productInput W)) ∂inputHaar V := by
  have h {es : List (V × V)} (he : es = []) (U : GateTable es) (ψ : State V) :
      applyGateList (zipGates es U) ψ = ψ := by
    subst es
    simp [zipGates,applyGateList]
  haveI : Nonempty (Schedule V 0) := ⟨Fin.elim0⟩
  simp [productAverage,fun σ : Schedule V 0 => h (edges_zero σ),avg_const]

theorem product_expected_collision (d : ℕ) (S : Finset V) :
    (2:ℝ)^(univ \ S).card * productAverage d
      (fun p => ∑ y, marginalDist p (univ \ S) y ^ 2) =
      ∑ H, weights d H * (1/2 : ℝ)^(H ∩ S).card := by
  by_cases hd : 0 < d
  · rw [productAverage_pos hd]
    exact expected_collision hd S
  have hz : d = 0 := by omega
  subst d
  have ha : weights (V := V) 0 = seed univ :=
    funext fun H => (weights_zero H).trans (seed_univ H).symm
  have hi (p : Word V) :
      Integrable (fun W => moment (productInput W) p ^ 2) (inputHaar V) :=
    (((continuous_moment p).comp continuous_productInput).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (ψ : State V) (A : Finset V) :
      walsh (bornProb ψ) A ^ 2 = moment ψ (wordZ A) ^ 2 := (pauliSquare_wordZ ψ A).symm
  rw [productAverage_zero,← integral_const_mul,ha]
  simp_rw [retained_collision,he]
  rw [integral_finset_sum _ fun A _ => hi (wordZ (A.image Subtype.val))]
  simp_rw [input_square]
  exact expansion_marginal _ _

/-- Both equations in the swap-mass identity, in the product-input formulation. -/
theorem product_swap_mass (heven : Even (Fintype.card V)) (d : ℕ) :
    (∑ H : Finset V, weights d H * (1/2 : ℝ)^H.card) = 1 ∧
    Z V d = (2:ℝ)^Fintype.card V * productAverage d
      (fun p : (V → Bool) → ℝ => ∑ y, p y ^ 2) := by
  refine ⟨weights_trace heven d,?_⟩
  have h (p : (V → Bool) → ℝ) :
      (∑ y, marginalDist p (univ \ ∅) y ^ 2) = ∑ x, p x ^ 2 := by
    have hc (T : Finset V) (ht : T = univ) :
        (∑ y, marginalDist p T y ^ 2) = ∑ x, p x ^ 2 := by subst T; exact full_collision p
    exact hc _ sdiff_empty
  simpa only [h,sdiff_empty,card_univ,inter_empty,card_empty,pow_zero,mul_one,
    Z,total] using (product_expected_collision d (∅ : Finset V)).symm

end
end Paper.AllToAll
