import FinalLayer.Collision
import FinalLayer.Charges

/-! From nonnegative swap trajectories and two-copy purity to the forward collision bound, allowing extra wires between time groups. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

abbrev Labels := Finset Point

/-- For each initial coloring A, the path probabilities are normalized
before inserting the factor 4/5 for every unlike update. Only internal
disagreements on the old region enter the start condition. -/
inductive ForwardStep (α B z z' : ℝ) : Prop
  | sweep {K : Type} [Fintype K] (V roots : Labels) (E : Finset Edge)
      (h : spans V E roots) (a : Labels → ℝ) (ha : ∀ A ∈ V.powerset, 0 ≤ a A)
      (purity : ∀ Y ∈ V.powerset,
        (∑ A ∈ V.powerset, a A * (1/2:ℝ)^((A \ Y) ∪ (Y \ A)).card) ≤ 1)
      (hz : z = ∑ A ∈ V.powerset, a A)
      (g : ℕ) (edges : ℕ → Edge) (states : Labels → K → ℕ → Labels)
      (path : ∀ A ∈ V.powerset, ∀ k, Sweep E g edges (states A k))
      (start : ∀ A ∈ V.powerset, ∀ k, badEdges E (states A k 0) = badEdges E A)
      (p : Labels → K → ℝ) (hp : ∀ A ∈ V.powerset, ∀ k, 0 ≤ p A k)
      (hn : ∀ A ∈ V.powerset, ∑ k, p A k ≤ 1)
      (b t : ℝ) (scale : α*t = log (5/4)/8)
      (budget : b + α*(roots.card + (E.card:ℝ)*exp (-t)) ≤ B)
      (mass : z' ≤ exp b * ∑ A ∈ V.powerset,
        a A * ∑ k, p A k * (4/5:ℝ)^(active g edges (states A k)).card) :
      ForwardStep α B z z'

theorem forward_step {α B z z' x : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (h : ForwardStep α B z z') (hx : z ≤ exp x) :
    z' ≤ exp ((1-α)*x+B) := by
  cases h with
  | sweep V roots E hs a ha purity hz g edges states path start p hp hn b t scale budget mass =>
    have hcap := coefficient_cap V.powerset a
      (fun A Y => (1/2:ℝ)^((A \ Y) ∪ (Y \ A)).card)
      ha (fun _ _ _ _ => by positivity) (by intro Y _;simp) purity
    rw [hz] at hx
    apply le_trans _ (exp_le_exp.mpr (add_le_add (le_refl ((1-α)*x)) budget))
    apply collision_step hs hα hα' hcap hx
    apply mass.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply sum_le_sum
    intro A hA
    apply mul_le_mul_of_nonneg_left _ (ha _ hA)
    apply le_trans _ (mul_le_of_le_one_left (exp_pos _).le (hn A hA))
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hp _ hA k)
    have hh := sweep_penalty (path A hA k)
    rw [start A hA k,← scale,neg_mul,← mul_neg,mul_assoc, mul_neg t, ← neg_mul t] at hh
    exact hh

structure Forward (Z : ℝ) where
  α : ℝ
  B : ℝ
  initial : ℝ
  extra : ℝ
  groups : ℕ
  mass : ℕ → ℝ
  alpha_pos : 0 < α
  alpha_le : α ≤ 1
  initial_nn : 0 ≤ initial
  overhead_nn : 0 ≤ B
  first : mass 0 ≤ exp initial
  steps : ∀ j < groups, ForwardStep α B (mass j) (mass (j+1))
  terminal : Z ≤ exp extra * mass groups

def forwardCost {Z : ℝ} (h : Forward Z) :=
  h.extra + (exp (-h.α*h.groups)*h.initial + h.B/h.α)

theorem forward_collision {Z : ℝ} (h : Forward Z) : Z ≤ exp (forwardCost h) := by
  have hs := collision_iterate h.alpha_pos h.alpha_le h.initial_nn h.overhead_nn
    h.mass h.groups h.first (fun j hj _ => forward_step h.alpha_pos.le h.alpha_le (h.steps j hj))
  rw [forwardCost,exp_add]
  exact h.terminal.trans (mul_le_mul_of_nonneg_left hs (exp_pos _).le)

end
end FinalLayer
