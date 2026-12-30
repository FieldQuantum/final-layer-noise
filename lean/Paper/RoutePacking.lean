import Paper.RoutePackingCone
import Paper.RoutePackingEffect

/-!
# S8. A prescribed output string on the interior packing

The argument is pointwise in the gate assignment. The joint effect is
pulled back to the input. Its one-site factors have disjoint supports at
each cut, and the input expectation is their product. The gate coordinates
on which those factors depend are also disjoint.
-/

set_option autoImplicit false

namespace Paper.RoutePacking
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.CycleCircuit
open Paper.CircuitDisintegration (projectState)
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.Sampler (marginalDist)
open Paper.SquareFar (Separated single colors interior_packing)
open Paper.SquareFar.Scheduled (keys keys_disjoint packed)
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {J : Finset (Site L)} {γ : ℝ}

/-- The suffix of the actual circuit starting at the cut before layer t. -/
def suffix (U : Gates σ L d) (t : ℕ) : GateList (Site L) :=
  ((List.finRange (edges σ L d).length).filter
    (fun k => decide (t ≤ ShellCut.layerOf σ L d k))).map (packed U)

theorem suffix_zero (U : Gates σ L d) : suffix U 0 = zipGates (edges σ L d) U := by
  simp only [suffix,zero_le,decide_true,List.filter_true]
  rfl

theorem suffix_end (U : Gates σ L d) : suffix U d = [] := by
  have h (k : Index σ L d) : ¬ d ≤ ShellCut.layerOf σ L d k :=
    not_le.mpr (ShellCut.layerOf_spec σ L d k).1
  simp [suffix,h]

/-- At every intermediate cut each effect is supported within its own
backward ball. The balls are pairwise disjoint for the complete sweep. -/
theorem propagated_effects (U : Gates σ L d) (hj : Separated d J)
    (γ : ℝ) (z : ↥J → Bool) (t : ℕ) :
    (∀ i : ↥J, ActsOn (ball {i.val} (d-t))
      (pull (suffix U t) (oneEffect γ i.val (z i)))) ∧
    Pairwise (fun i j : ↥J => Disjoint (ball {i.val} (d-t)) (ball {j.val} (d-t))) := by
  constructor
  · intro i
    apply pull_support_at U _ _ _ (one_support γ i.val (z i))
    · exact (List.pairwise_lt_finRange _).filter _
    · intro k hk
      exact of_decide_eq_true (List.mem_filter.mp hk).2
  · intro i j hne
    apply disjoint_ball_of_sep
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact (Nat.mul_le_mul_left 2 (Nat.sub_le d t)).trans_lt
      (hj i i.property j j.property (fun e => hne (Subtype.ext e)))

/-- The exact computational projectors are included, even if the circuit
has depth zero or some sites have no incident edges. -/
theorem propagated_projectors (U : Gates σ L d) (hj : Separated d J)
    (z : ↥J → Bool) (t : ℕ) :
    (∀ i : ↥J, ActsOn (ball {i.val} (d-t))
      (pull (suffix U t) (projectState {i.val} (fun _ => z i)))) ∧
    Pairwise (fun i j : ↥J => Disjoint (ball {i.val} (d-t)) (ball {j.val} (d-t))) := by
  simpa only [one_zero] using propagated_effects U hj 0 z t

/-- The expectation of the joint effect at the all-zero input splits into
one factor for each specified measurement outcome. -/
theorem joint_expectation (U : Gates σ L d) (hj : Separated d J)
    (γ : ℝ) (z : ↥J → Bool) :
    innerState (ketZero (Site L)) (back U (effect γ J z) (ketZero (Site L))) =
      ∏ i : ↥J, innerState (ketZero (Site L))
        (back U (oneEffect γ i.val (z i)) (ketZero (Site L))) := by
  rw [effect,input_product U hj,← prod_coe_sort]
  apply prod_congr rfl
  intro i _
  rw [effect_factor γ J z i]

theorem joint_projector (U : Gates σ L d) (hj : Separated d J) (z : ↥J → Bool) :
    innerState (ketZero (Site L)) (back U (projectState J z) (ketZero (Site L))) =
      ∏ i : ↥J, innerState (ketZero (Site L))
        (back U (projectState {i.val} (fun _ => z i)) (ketZero (Site L))) := by
  simpa only [effect_zero,one_zero] using joint_expectation U hj 0 z

/-- The prescribed string probability in the physical noisy Born law. -/
theorem fixed_string (U : Gates σ L d) (hj : Separated d J)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (z : ↥J → Bool) :
    let P := noisyBorn (depolarizingChannel γ h0 h1) (state σ L d U)
    marginalDist P J z = ∏ i : ↥J, single P i.val (z i) := by
  dsimp only
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,← effect_expectation h0 h1,← back_expectation,joint_expectation U hj]
  exact prod_congr rfl fun i _ => (back_expectation U _).trans (one_expectation h0 h1 _ _ _)

theorem fixed_ideal_string (U : Gates σ L d) (hj : Separated d J)
    (z : ↥J → Bool) :
    marginalDist (born σ L d U) J z = ∏ i : ↥J, single (born σ L d U) i.val (z i) := by
  apply Complex.ofReal_injective
  rw [born,Complex.ofReal_prod,← projector_expectation,← back_expectation,joint_projector U hj]
  apply prod_congr rfl
  intro i _
  rw [back_expectation,projector_expectation,singleton_probability]

/-- Dependence on gate coordinates is a separate assertion from the
factorization of a fixed circuit's output probabilities. -/
theorem one_probability_local {i : Site L} {U W : Gates σ L d}
    (he : ∀ k ∈ keys σ d i, U k = W k) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (b : Bool) :
    let N := depolarizingChannel γ h0 h1
    single (noisyBorn N (state σ L d U)) i b = single (noisyBorn N (state σ L d W)) i b := by
  dsimp only
  apply Complex.ofReal_injective
  rw [← one_expectation h0 h1,← one_expectation h0 h1,← back_expectation,← back_expectation,
    back_congr (one_support γ i b).gates he]

/-- Choose the interior packing before the schedule, the gates, the noise
rate and the prescribed string. The size and boundary margins are those of
the progression of stride 2d+1 in S8. -/
theorem interior_factorization (hL : 2*d+1 ≤ L) :
    ∃ J : Finset (Site L), Separated d J ∧
      (∀ i ∈ J, d ≤ i.1.val ∧ i.1.val+d < L ∧ d ≤ i.2.val ∧ i.2.val+d < L) ∧
      J.card = (L / (2*d+1))^2 ∧ L^2 ≤ 4 * colors d * J.card ∧
      ∀ (σ : ℕ → Fin 4), Pairwise (fun i j : ↥J =>
        Disjoint (keys σ d i.val) (keys σ d j.val)) ∧
      ∀ (U : Gates σ L d) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (z : ↥J → Bool),
        let N := depolarizingChannel γ h0 h1
        let P := noisyBorn N (state σ L d U)
        marginalDist P J z = ∏ i : ↥J, single P i.val (z i) ∧
        ∀ i : ↥J, ∀ W : Gates σ L d, (∀ k ∈ keys σ d i.val, U k = W k) →
          single P i.val (z i) = single (noisyBorn N (state σ L d W)) i.val (z i) := by
  obtain ⟨J,hj,hin,hc,hsize⟩ := interior_packing hL
  refine ⟨J,hj,hin,hc,hsize,fun σ => ⟨?_,?_⟩⟩
  · intro i j hne
    exact keys_disjoint (hj i i.property j j.property (fun e => hne (Subtype.ext e)))
  · intro U γ h0 h1 z N P
    exact ⟨fixed_string U hj h0 h1 z,fun i _ he => one_probability_local he h0 h1 (z i)⟩

end
end Paper.RoutePacking
