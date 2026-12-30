import Paper.RoutePackingSupport
import Paper.SquareFarGeometry

/-!
# Support at each backward step of a four-matching circuit

The gate occurrences retain their original order and their original Haar
coordinates. The argument works for every schedule and every fixed choice
of the gates. It does not use a gate average.
-/

set_option autoImplicit false

namespace Paper.RoutePacking
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.CycleCircuit
open Paper.SquareFar (Separated)
open Paper.SquareFar.Scheduled (wire wire_spec packed omitted omitted_disjoint
  kept_distance localList keys packed_proper)
noncomputable section

variable {L d t : ℕ} {σ : ℕ → Fin 4} {i : Site L}
  {O : State (Site L) → State (Site L)}

private theorem outside {k : Index σ L d} (hk : omitted i k = true) :
    (wire k).1 ∉ ({i} : Finset _) ∧ (wire k).2 ∉ ({i} : Finset _) := by
  have ⟨ha,hb⟩ := of_decide_eq_true hk
  have ht := (ShellCut.layerOf_spec σ L d k).1
  simp only [mem_singleton]
  constructor
  · intro e
    rw [e,gridDist_self] at ha
    omega
  · intro e
    rw [e,gridDist_self] at hb
    omega

/-- Removing gates outside the backward cone preserves the operator on
every input vector. The list can start at any intermediate circuit cut. -/
theorem pull_selected (U : Gates σ L d) (ks : List (Index σ L d))
    (ho : ks.Pairwise (· < ·)) (hO : SupportedOn {i} O) :
    pull (ks.map (packed U)) O =
      pull ((ks.filter fun k => !omitted i k).map (packed U)) O := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hlt,ht⟩ := List.pairwise_cons.mp ho
    funext ψ
    change pull (((wire k).1,(wire k).2,U k)::ks.map (packed U)) O ψ = _
    rw [pull_cons,ih ht]
    cases hk : omitted i k with
    | false =>
      simp only [List.filter_cons,hk,Bool.not_false,↓reduceIte,List.map_cons]
      exact (pull_cons _ O (wire k) (U k) ψ).symm
    | true =>
      simp only [List.filter_cons,hk,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      let gs := (ks.filter fun j => !omitted i j).map (packed U)
      have hg : ∀ g ∈ gs, (wire k).1 ≠ g.1 ∧ (wire k).1 ≠ g.2.1 ∧
          (wire k).2 ≠ g.1 ∧ (wire k).2 ≠ g.2.1 := by
        intro g h
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        obtain ⟨hm,ha⟩ := List.mem_filter.mp hj
        exact omitted_disjoint i k j (hlt _ hm) hk (by simpa using ha)
      rw [pull_comm hO (outside hk) gs hg,applyGate_star_mul (wire_spec k).1]

/-- At a cut before layer t the retained gates have both endpoints within
distance d − t. This also applies partway through a matching. -/
theorem pull_support_at (U : Gates σ L d) (ks : List (Index σ L d))
    (ho : ks.Pairwise (· < ·)) (ht : ∀ k ∈ ks, t ≤ ShellCut.layerOf σ L d k)
    (hO : ActsOn {i} O) :
    ActsOn (ball {i} (d-t)) (pull (ks.map (packed U)) O) := by
  rw [pull_selected U ks ho hO.gates]
  apply hO.pull_inside (subset_ball _ _)
  intro g h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hk
  obtain ⟨ha,hb⟩ := kept_distance (i := i) (k := k) (by simpa using ha)
  have htk := ht k hm
  exact ⟨mem_filter.mpr ⟨mem_univ _,i,mem_singleton_self _,show gridDist (wire k).1 i ≤ d-t by omega⟩,
    mem_filter.mpr ⟨mem_univ _,i,mem_singleton_self _,show gridDist (wire k).2 i ≤ d-t by omega⟩⟩

/-- Whole-circuit adjoint action on an observable. -/
def back (U : Gates σ L d) := pull (zipGates (edges σ L d) U)

theorem back_local (U : Gates σ L d) (hO : SupportedOn {i} O) :
    back U O = pull ((localList σ d i).map (packed U)) O :=
  pull_selected U _ (List.pairwise_lt_finRange _) hO

theorem back_congr {U W : Gates σ L d} (hO : SupportedOn {i} O)
    (he : ∀ k ∈ keys σ d i, U k = W k) : back U O = back W O := by
  rw [back_local U hO,back_local W hO]
  have h : (localList σ d i).map (packed U) = (localList σ d i).map (packed W) := by
    apply List.map_congr_left
    intro k hk
    simp only [packed,he k (List.mem_toFinset.mpr hk)]
  rw [h]

theorem back_support (U : Gates σ L d) (hO : ActsOn {i} O) :
    ActsOn (ball {i} d) (back U O) :=
  pull_support_at (t := 0) U _ (List.pairwise_lt_finRange _) (fun _ _ => Nat.zero_le _) hO

private theorem proper (U : Gates σ L d) :
    ∀ g ∈ zipGates (edges σ L d) U, g.1 ≠ g.2.1 :=
  packed_proper U (List.finRange _)

theorem back_expectation (U : Gates σ L d) (O : State (Site L) → State (Site L)) :
    innerState (ketZero (Site L)) (back U O (ketZero (Site L))) =
      innerState (state σ L d U) (O (state σ L d U)) :=
  (applyGateList_adjoint _ (proper U) _ _).symm

/-- Conjugation sends the product to the product of the conjugates. -/
theorem back_insert (U : Gates σ L d) {A : Finset (Site L)} (hi : i ∉ A)
    (f : Site L → Bool → ℝ) :
    back U (test (insert i A) f) = back U (test {i} f) ∘ back U (test A f) := by
  rw [test_insert hi]
  exact pull_comp _ (proper U) _ _

theorem back_test_support (U : Gates σ L d) (A : Finset (Site L))
    (f : Site L → Bool → ℝ) :
    ActsOn (ball A d) (back U (test A f)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [test_empty,back,pull_id _ (proper U)]
    exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  | @insert i A hi ih =>
    rw [back_insert U hi,show insert i A = {i} ∪ A by ext; simp,ball_union]
    exact (back_support U (test_single i f)).comp ih

/-- Evaluate the pulled-back product using disjoint operator supports and
the all-zero product input, before any averaging over circuits. -/
theorem input_product (U : Gates σ L d) {J : Finset (Site L)} (hj : Separated d J)
    (f : Site L → Bool → ℝ) :
    innerState (ketZero (Site L)) (back U (test J f) (ketZero (Site L))) =
    ∏ i ∈ J, innerState (ketZero (Site L)) (back U (test {i} f) (ketZero (Site L))) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [test_empty,back,pull_id _ (proper U),prod_empty]
    simp [innerState,ketZero]
  | @insert i J hi ih =>
    have hJ : Separated d J := fun a ha b hb => hj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have hd : Disjoint (ball {i} d) (ball J d) := by
      apply disjoint_ball_of_sep
      intro a ha b hb
      obtain rfl := mem_singleton.mp ha
      exact hj _ (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun h => hi (h ▸ hb))
    rw [back_insert U hi,zero_expectation_mul (back_support U (test_single i f))
      (back_test_support U J f) hd,prod_insert hi,ih hJ]

end
end Paper.RoutePacking
