import Paper.ReviewSlideCharge

/-!
# Every generated backward trajectory is a copying trajectory
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section


theorem prefix_copies (es : List Edge) (k : ℕ) (init : List GroupBranch) :
    ∀ b ∈ runGroupPrefix es k init, Copies k (listEdgeFn es) b.state := by
  induction k with
  | zero => exact fun _ _ _ ht => (Nat.not_lt_zero _ ht).elim
  | succ k ih =>
    intro b hb
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hb
    have hc := ih a ha
    let e := listEdgeFn es k
    have step (T : Labels) (h : e.1 ∈ T ↔ e.2 ∈ T) :
        Copies (k+1) (listEdgeFn es) (Function.update a.state (k+1) T) := by
      intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|hh
      · rw [Function.update_self]
        exact h
      rw [Function.update_of_ne (Nat.succ_lt_succ hh).ne]
      exact hc _ hh
    change b ∈ splitBranch e k a at he
    unfold splitBranch at he
    split_ifs at he with h
    · rw [List.mem_singleton] at he
      subst b
      exact step _ h
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact step _ (by simp [white])
    · exact step _ (by simp [black])

theorem groups_copy (groupOf : ℕ → List Edge) (n : ℕ) (init : List MultiBranch) :
    ∀ b ∈ runMultiPrefix groupOf n init, ∀ j < n,
      Copies (groupOf j).length (listEdgeFn (groupOf j)) (b.states j) := by
  induction n with
  | zero => exact fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    intro b hb j hj
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hle
    · rw [Function.update_self]
      exact prefix_copies _ _ _ _ hc
    rw [Function.update_of_ne hle.ne]
    exact ih a ha j hle

end
end Paper.ReviewSlide
