import FinalLayer.Backward
import Unconditional.Forward
import Unconditional.Boxes

/-! Mass of backward swap histories satisfying the marked support constraint. The path bound uses only deterministic witnesses and the nonnegative swap weights. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

/-- Each trajectory reaching all required labels has a witness of each
color in every complete four-layer group in the early half. -/
structure MarkedSweep (d k : ℕ) where
  V : Labels
  E : Finset Edge
  g : ℕ
  edge : ℕ → Edge
  state : ℕ → Labels
  rect : rectangle V
  closed : crossClosed V
  all : allSides V E
  sweep : Sweep E g edge state
  black : Boxes V (state 0) d k True
  white : Boxes V (state 0) d k False

def updates {d k : ℕ} (s : MarkedSweep d k) := (active s.g s.edge s.state).card

theorem marked_charges {d k : ℕ} (hk : k ≤ 18*d) (s : MarkedSweep d k) :
    k ≤ 144*updates s := by
  have h₁ := many_bad_edges s.rect s.closed s.all s.black s.white hk
  have h₂ := charge s.sweep
  unfold updates
  omega

theorem history_decay {d k : ℕ} (hk : k ≤ 18*d) (n : ℕ)
    (path : Fin n → MarkedSweep d k) :
    (4/5:ℝ)^(∑ j, updates (path j)) ≤ exp (-swapPenalty n k) := by
  have hs := sum_le_sum (s := univ) (fun j _ => marked_charges hk (path j))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at hs
  have hh : (n:ℝ)*k ≤ 144*((∑ j, updates (path j) : ℕ):ℝ) := by exact_mod_cast hs
  have he : (4/5:ℝ) = exp (-log (5/4)) := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  rw [he,← exp_nat_mul,exp_le_exp,swapPenalty]
  linarith [mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ)≤5/4))]

/-- Normalized outcomes of the backward twirls, restricted to surviving
paths. The initial mass is supplied by the forward collision calculation. -/
structure RectanglePaths (Z M : ℝ) where
  d : ℕ
  k : ℕ
  n : ℕ
  size : k ≤ 18*d
  count : ℕ
  path : Fin count → Fin n → MarkedSweep d k
  w : Fin count → ℝ
  pos : ∀ a, 0 ≤ w a
  norm : ∑ a, w a ≤ Z
  branch : M ≤ ∑ a, w a * (4/5:ℝ)^(∑ j, updates (path a j))

theorem backward_mass {Z M : ℝ} (h : Forward Z) (p : RectanglePaths Z M) :
    M ≤ exp (forwardCost h - swapPenalty p.n p.k) := by
  rw [sub_eq_add_neg,exp_add]
  apply p.branch.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.norm.trans (forward_collision h))
    (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (history_decay p.size p.n (p.path a)) (p.pos a)

/-- One rectangle's exponent, including the sum over all idle supports. -/
structure RectangleData (M loss : ℝ) where
  Z : ℝ
  z : ℝ
  idle : ℕ
  h : Forward Z
  p : RectanglePaths Z z
  marked : M ≤ (2:ℝ)^idle * z
  depth : (idle:ℝ)*log 2 + forwardCost h + 2*loss ≤ swapPenalty p.n p.k

theorem rectangle_decay {M loss : ℝ} (h : RectangleData M loss) :
    M ≤ exp (-2*loss) := by
  apply h.marked.trans
  apply (mul_le_mul_of_nonneg_left (backward_mass h.h h.p) (by positivity)).trans
  rw [show (2:ℝ)^h.idle = exp (h.idle * log 2) by rw [exp_nat_mul,exp_log (by norm_num)],
    ← exp_add,exp_le_exp]
  linarith [h.depth]

end
end FinalLayer.Repaired
