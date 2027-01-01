import Paper.ReviewSlideTrajectory

/-!
# Exact fair-coin probabilities for adaptive trajectories with added sites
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

namespace Coins

/-- Choices for a sequence of fresh input sites. A list counts paths with multiplicity. -/
def additions : List Point → Labels → List Labels
  | [], A => [A]
  | x :: xs, A => additions xs A ++ additions xs (insert x A)

theorem additions_length (xs : List Point) (A : Labels) :
    (additions xs A).length = 2 ^ xs.length := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih => simp [additions,ih,pow_succ,Nat.mul_two]

theorem additions_eval (xs : List Point) (A : Labels) (f : TestFn) :
    grow xs f A = (2/3:ℝ)^xs.length * ((additions xs A).map f).sum := by
  induction xs generalizing A with
  | nil => simp [grow,additions]
  | cons x xs ih =>
    simp only [grow,newSite,ih,additions,List.length_cons,List.map_append,List.sum_append,pow_succ]
    ring

def inputs (xs : List Point) (A : Labels) : List GroupBranch :=
  (additions xs A).map fun T => ⟨(1/2:ℝ)^xs.length,T,fun _ => T⟩

theorem input_weight {xs : List Point} {A : Labels} {b : GroupBranch}
    (hb : b ∈ inputs xs A) :
    b.w = (1/2:ℝ)^xs.length ∧ b.state 0 = b.cur := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨rfl,rfl⟩

theorem input_pos {xs : List Point} {A : Labels} {b : GroupBranch}
    (hb : b ∈ inputs xs A) : 0 ≤ b.w := by
  rw [(input_weight hb).1]
  positivity

theorem input_sum (xs : List Point) (A : Labels) :
    ((inputs xs A).map (·.w)).sum = 1 := by
  simp only [inputs,List.map_map,Function.comp_def]
  rw [List.map_const',List.sum_replicate,additions_length,nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

def paths (xs : List Point) (es : List Edge) (A : Labels) :=
  runGroupPrefix es es.length (inputs xs A)

def changes (es : List Edge) (b : GroupBranch) :=
  (active es.length (listEdgeFn es) b.state).card

theorem extend (e : ℕ → Edge) (g : ℕ) (S : ℕ → Labels) (T : Labels) :
    (active (g+1) e (Function.update S (g+1) T)).card =
      (active g e S).card +
        (if (e g).1 ∈ S g ↔ (e g).2 ∈ S g then 0 else 1) := by
  have hh : active (g+1) e (Function.update S (g+1) T) = active (g+1) e S := by
    apply filter_congr
    intro t ht
    rw [Function.update_of_ne (mem_range.mp ht).ne]
  have hn : g ∉ active g e S := by simp [active]
  rw [hh,active,range_add_one,filter_insert]
  by_cases he : (e g).1 ∈ S g ↔ (e g).2 ∈ S g
  · simp only [he,not_true_eq_false,↓reduceIte,add_zero,active]
  unfold active at hn ⊢
  rw [if_pos he,if_neg he,card_insert_of_not_mem hn]

theorem prefix_weight (xs : List Point) (es : List Edge) (A : Labels) (k : ℕ)
    (hk : k ≤ es.length) :
    ∀ b ∈ runGroupPrefix es k (inputs xs A),
      b.w = (1/2:ℝ)^(xs.length + (active k (listEdgeFn es) b.state).card) := by
  induction k with
  | zero =>
    intro b hb
    simpa [active] using (input_weight hb).1
  | succ k ih =>
    intro b hb
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hb
    have hw := ih (Nat.le_of_succ_le hk) a ha
    have hs := (runGroupPrefix_props es k (Nat.le_of_succ_le hk) (inputs xs A)
      (fun _ h => input_pos h) (fun _ h => (input_weight h).2)).2.2.1 a ha |>.1
    unfold splitBranch at he
    split_ifs at he with h
    · rw [List.mem_singleton] at he
      subst b
      simp only [extend,hs,if_pos h,add_zero,hw]
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;>
      simp only [extend,hs,if_neg h,hw,← Nat.add_assoc,pow_succ] <;> ring

/-- The toss count of a realized path can depend on the previous tosses. -/
theorem probability {xs : List Point} {es : List Edge} {A : Labels} {b : GroupBranch}
    (hb : b ∈ paths xs es A) : b.w = (1/2:ℝ)^(xs.length + changes es b) :=
  prefix_weight xs es A es.length le_rfl _ hb

theorem normalized (xs : List Point) (es : List Edge) (A : Labels) :
    ((paths xs es A).map (·.w)).sum = 1 :=
  (runGroupPrefix_props es _ le_rfl (inputs xs A)
    (fun _ h => input_pos h) (fun _ h => (input_weight h).2)).2.1.trans (input_sum _ _)

theorem weight {xs : List Point} {es : List Edge} {A : Labels} {b : GroupBranch}
    (hb : b ∈ paths xs es A) :
    (2/3:ℝ)^xs.length * (2/5:ℝ)^changes es b =
      (4/3:ℝ)^xs.length * (b.w * (4/5:ℝ)^changes es b) := by
  rw [probability hb, pow_add, mul_assoc ((1/2:ℝ)^_), ← mul_assoc, ← mul_pow, ← mul_pow]
  norm_num

/-- An arbitrary observable of the whole history, including an acceptance indicator. -/
theorem event (xs : List Point) (es : List Edge) (A : Labels) (f : GroupBranch → ℝ) :
    ((paths xs es A).map fun b =>
      (2/3:ℝ)^xs.length * (2/5:ℝ)^changes es b * f b).sum =
    (4/3:ℝ)^xs.length * ((paths xs es A).map fun b =>
      b.w * (4/5:ℝ)^changes es b * f b).sum := by
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [weight hb, mul_assoc]

/-- Integration of a function of the final label gives the exact swap update. -/
theorem evaluate (xs : List Point) (es : List Edge) (A : Labels) (f : TestFn) :
    grow xs (evalList es f) A =
    (4/3:ℝ)^xs.length * ((paths xs es A).map fun b =>
      b.w * (4/5:ℝ)^changes es b * f b.cur).sum := by
  have h := (runGroupPrefix_props es _ le_rfl (inputs xs A)
    (fun _ h => input_pos h) (fun _ h => (input_weight h).2)).2.2.2 f
  unfold paths changes
  rw [h,List.take_length,additions_eval]
  simp only [inputs,List.map_map,Function.comp_def]
  rw [List.sum_map_mul_left,← mul_assoc,← mul_pow]
  norm_num

end Coins

end
end Paper.ReviewSlide
