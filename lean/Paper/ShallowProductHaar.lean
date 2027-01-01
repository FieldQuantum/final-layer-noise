import Paper.ShallowProduct
import Paper.SquareFarIndependence

/-!
# Independence of all-to-all single-site laws under gate randomness

Fix the schedule throughout. The whole two-component probability vector
at each selected output is a random variable of its own gate coordinates.
No averaging over matching choices enters this statement.
-/

set_option autoImplicit false

namespace Paper.ShallowProduct
open Finset MeasureTheory ProbabilityTheory FinalLayer
open Paper.Circuit Paper.AllToAll Paper.ShallowPack Paper.HaarMeasure Paper.SpecialUnitary
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.SquareFar (single depol noisyBorn_depolarizing independent_local)

noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {σ : Schedule V d}
  {J : Finset V} {γ : ℝ}

/-- At fixed gates the probability is also a product in the classical
replacement representation, with no noisy quantities in the factors. -/
theorem fixed_replacement (U : GateTable (edges σ))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (z : ↥J → Bool) :
    let P := bornProb (state (edges σ) U)
    Paper.Sampler.marginalDist (depol γ P) J z =
      ∏ i : ↥J, ((1-γ) * single P i.val (z i) + γ/2) := by
  have hs := bornProb_sum _ (state_norm _ (proper_edges σ) U)
  simpa only [noisyBorn_depolarizing,Paper.SquareFar.single_depol hs] using
    fixed_string U h h0 h1 z

theorem continuous_marginal (σ : Schedule V d) (i : V)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Continuous (fun U : GateTable (edges σ) =>
      single (noisyBorn (depolarizingChannel γ h0 h1) (state (edges σ) U)) i) := by
  refine continuous_pi fun b => ?_
  simp only [noisyBorn_depolarizing]
  unfold single depol push
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_finset_sum _ fun x _ =>
      (continuous_born (edges σ) x).mul continuous_const).mul continuous_const

/-- A product gate law suffices. The generators can even differ by
occurrence, provided their seeds are independent. -/
theorem independent_gate_law {α : Type} [Nonempty α] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (G : Fin (edges σ).length → α → Gate EdgeSpace) (hG : ∀ k, Measurable (G k))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    iIndepFun (fun (i : ↥J) (U : Fin (edges σ).length → α) =>
      single (noisyBorn (depolarizingChannel γ h0 h1)
        (state (edges σ) (fun k => G k (U k)))) i.val)
      (Measure.pi fun _ => μ) := by
  apply independent_local μ (fun i : ↥J => keys σ i.val)
  · intro i j hne
    exact keys_disjoint (h i.property j.property (fun e => hne (Subtype.ext e)))
  · intro i U W he
    funext b
    exact one_probability_local (σ := σ) (i := i.val) (U := fun k => G k (U k))
      (W := fun k => G k (W k)) (fun k hk => congrArg (G k) (he k hk)) h0 h1 b
  · intro i
    exact (continuous_marginal σ i.val h0 h1).measurable.comp
      (measurable_pi_lambda _ fun k => (hG k).comp (measurable_pi_apply k))

/-- Mutual independence under the physical product SU(4) Haar ensemble. -/
theorem independent_marginals
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    iIndepFun (fun (i : ↥J) (U : Fin (edges σ).length → SU4) =>
      single (noisyBorn (depolarizingChannel γ h0 h1) (state (edges σ) (embed U))) i.val)
      (productHaar (Fin (edges σ).length)) :=
  independent_gate_law haarSU4 (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) h h0 h1

/-- The ideal single-site probability vectors are included. -/
theorem independent_ideal_marginals
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y))) :
    iIndepFun (fun (i : ↥J) (U : Fin (edges σ).length → SU4) =>
      single (bornProb (state (edges σ) (embed U))) i.val)
      (productHaar (Fin (edges σ).length)) := by
  simpa only [noisyBorn_depolarizing,Paper.RoutePacking.depol_zero] using
    independent_marginals h (le_refl 0) zero_le_one

/-- The corresponding independence directly on the product U(4) law. -/
theorem independent_marginals_unitary
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    iIndepFun (fun (i : ↥J) (U : GateTable (edges σ)) =>
      single (noisyBorn (depolarizingChannel γ h0 h1) (state (edges σ) U)) i.val)
      (circuitHaar (Fin (edges σ).length)) :=
  independent_gate_law haarU4 (fun _ => id) (fun _ => measurable_id) h h0 h1

theorem independent_ideal_marginals_unitary
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y))) :
    iIndepFun (fun (i : ↥J) (U : GateTable (edges σ)) =>
      single (bornProb (state (edges σ) U)) i.val)
      (circuitHaar (Fin (edges σ).length)) := by
  simpa only [noisyBorn_depolarizing,Paper.RoutePacking.depol_zero] using
    independent_marginals_unitary h (le_refl 0) zero_le_one

end
end Paper.ShallowProduct
