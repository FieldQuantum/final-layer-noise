import Paper.ShallowProductCone
import Paper.RoutePackingEffect

/-!
# Conditional output independence for all-to-all schedules

The only geometrical hypothesis is disjointness of the input cones. For
each fixed gate assignment we split the expectation on the zero input
and identify its factors with the actual one-bit marginals. This applies
to the ideal circuit and to independent final depolarizing channels.
-/

set_option autoImplicit false

namespace Paper.ShallowProduct
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.AllToAll Paper.ShallowPack
open Paper.RoutePacking (ActsOn pull_comp pull_id zero_expectation_mul test test_insert
  test_empty test_single effect effect_factor effect_expectation oneEffect one_expectation
  one_support projector_expectation singleton_probability effect_zero one_zero)
open Paper.CircuitDisintegration (projectState)
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.Sampler (marginalDist)
open Paper.SquareFar (single)
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {σ : Schedule V d}
  {i : V} {J : Finset V} {γ : ℝ}

theorem back_insert (U : GateTable (edges σ)) (hi : i ∉ J) (f : V → Bool → ℝ) :
    back σ U (test (insert i J) f) = back σ U (test {i} f) ∘ back σ U (test J f) := by
  rw [test_insert hi]
  exact pull_comp _ (proper (σ := σ) U) _ _

theorem back_test_support (U : GateTable (edges σ)) (A : Finset V) (f : V → Bool → ℝ) :
    ActsOn (A.biUnion (C σ)) (back σ U (test A f)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [test_empty,back,pull_id _ (proper (σ := σ) U)]
    exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  | @insert i A hi ih =>
    rw [back_insert U hi,biUnion_insert]
    exact (back_support (σ := σ) U (test_single i f)).comp ih

/-- Conditional product identity for arbitrary real one-bit tests. -/
theorem input_product (U : GateTable (edges σ))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (f : V → Bool → ℝ) :
    innerState (ketZero V) (back σ U (test J f) (ketZero V)) =
    ∏ i ∈ J, innerState (ketZero V) (back σ U (test {i} f) (ketZero V)) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [test_empty,back,pull_id _ (proper (σ := σ) U),prod_empty]
    simp [innerState,ketZero]
  | @insert i J hi ih =>
    have hj : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)) := by
      intro a ha b hb
      exact h (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    have hd : Disjoint (C σ i) (J.biUnion (C σ)) := by
      rw [disjoint_biUnion_right]
      exact fun j hm => h (mem_insert_self _ _) (mem_insert_of_mem hm) (fun e => hi (e ▸ hm))
    rw [back_insert U hi,zero_expectation_mul (back_support (σ := σ) U (test_single i f))
      (back_test_support (σ := σ) U J f) hd,prod_insert hi,ih hj]

theorem joint_expectation (U : GateTable (edges σ))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (γ : ℝ) (z : ↥J → Bool) :
    innerState (ketZero V) (back σ U (effect γ J z) (ketZero V)) =
      ∏ i : ↥J, innerState (ketZero V) (back σ U (oneEffect γ i.val (z i)) (ketZero V)) := by
  rw [effect,input_product U h,← prod_coe_sort]
  exact prod_congr rfl fun i _ => by rw [effect_factor γ J z i]

theorem joint_projector (U : GateTable (edges σ))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y))) (z : ↥J → Bool) :
    innerState (ketZero V) (back σ U (projectState J z) (ketZero V)) =
      ∏ i : ↥J, innerState (ketZero V) (back σ U
        (projectState {i.val} (fun _ => z i)) (ketZero V)) := by
  simpa only [effect_zero,one_zero] using joint_expectation U h 0 z

/-- At any fixed gate table the noisy marginal on J is a product. -/
theorem fixed_string (U : GateTable (edges σ))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (z : ↥J → Bool) :
    let P := noisyBorn (depolarizingChannel γ h0 h1) (state (edges σ) U)
    marginalDist P J z = ∏ i : ↥J, single P i.val (z i) := by
  dsimp only
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,← effect_expectation h0 h1,← back_expectation,joint_expectation U h]
  exact prod_congr rfl fun i _ => (back_expectation (σ := σ) U _).trans (one_expectation h0 h1 _ _ _)

/-- The same pointwise statement at zero noise, directly in the Born law. -/
theorem fixed_ideal_string (U : GateTable (edges σ))
    (h : (↑J : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)))
    (z : ↥J → Bool) :
    let P := bornProb (state (edges σ) U)
    marginalDist P J z = ∏ i : ↥J, single P i.val (z i) := by
  dsimp only
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,← projector_expectation,← back_expectation,joint_projector U h]
  apply prod_congr rfl
  intro i _
  rw [back_expectation,projector_expectation,singleton_probability]

/-- Dependence only on local gate occurrences, prior to Haar averaging. -/
theorem one_probability_local {U W : GateTable (edges σ)}
    (he : ∀ k ∈ keys σ i, U k = W k) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (b : Bool) :
    let N := depolarizingChannel γ h0 h1
    single (noisyBorn N (state (edges σ) U)) i b =
      single (noisyBorn N (state (edges σ) W)) i b := by
  dsimp only
  apply Complex.ofReal_injective
  rw [← one_expectation h0 h1,← one_expectation h0 h1,← back_expectation,← back_expectation,
    back_congr (one_support γ i b) he]

theorem one_ideal_probability_local {U W : GateTable (edges σ)}
    (he : ∀ k ∈ keys σ i, U k = W k) (b : Bool) :
    single (bornProb (state (edges σ) U)) i b = single (bornProb (state (edges σ) W)) i b := by
  simpa only [Paper.SquareFar.noisyBorn_depolarizing,Paper.RoutePacking.depol_zero] using
    one_probability_local he (le_refl 0) zero_le_one b

end
end Paper.ShallowProduct
