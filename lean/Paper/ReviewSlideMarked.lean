import Paper.ReviewSlideTrajectory

/-!
# One disagreement per eight cells and one unequal update per thirty-two

A separated parity class supplies disjoint boxes of each color. A clean
box gives a monochromatic complete line in the rectangular core.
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


structure WitnessBoxes (V S : Finset Point) (d k : ℕ) (c : Prop) where
  indices : Finset Point
  box : Point → Finset Point
  count : k ≤ 8 * indices.card
  inside : ∀ i ∈ indices, box i ⊆ V
  shape : ∀ i ∈ indices, island strictSide (box i)
  size : ∀ i ∈ indices, ∀ b, d < ((box i).image (coord b)).card
  apart : ∀ i ∈ indices, ∀ j ∈ indices, ∀ x ∈ box i, x ∈ box j → i = j
  witness : ∀ i ∈ indices, i ∈ box i ∧ (i ∈ S ↔ c)

theorem constant_line {V S : Finset Point} {E : Finset Edge} {d k : ℕ} {c : Prop}
    (hr : rectangle V) (h : strictAllSides V E)
    (L : WitnessBoxes V S d k c) (b : Bool) (hu : (badEdges E S).card < d)
    (hk : 8 * (badEdges E S).card < k) :
    ∃ x ∈ V, ∀ y ∈ V, coord b y = coord b x → (y ∈ S ↔ c) := by
  let L' : StrictBoxes V S d (18 * L.indices.card) c :=
    ⟨L.indices,L.box,le_rfl,L.inside,L.shape,L.size,L.apart,L.witness⟩
  exact strict_clean_line hr h L' b hu (by have := L.count; omega)

theorem many_bad_edges {V S : Finset Point} {E : Finset Edge} {d k : ℕ}
    (hr : rectangle V) (hc : crossClosed V) (h : strictAllSides V E)
    (black : WitnessBoxes V S d k True) (white : WitnessBoxes V S d k False) (hk : k ≤ d) :
    k ≤ 8 * (badEdges E S).card := by
  by_contra! hn
  have hu : (badEdges E S).card < d := by omega
  obtain ⟨x, hx, h₁⟩ := constant_line hr h black true hu hn
  obtain ⟨y, hy, h₂⟩ := constant_line hr h white false hu hn
  have hv := hc x hx y hy
  exact (h₂ _ hv rfl).mp ((h₁ _ hv rfl).mpr trivial)


structure MarkedCycle (d k : ℕ) where
  V : Labels
  E : Finset Edge
  g : ℕ
  edge : ℕ → Edge
  state : ℕ → Labels
  rect : rectangle V
  closed : crossClosed V
  all : strictAllSides V E
  sweep : Sweep E g edge state
  copies : Copies g edge state
  black : WitnessBoxes V (state 0) d k True
  white : WitnessBoxes V (state 0) d k False

def updates {d k : ℕ} (s : MarkedCycle d k) : ℕ :=
  (active s.g s.edge s.state).card

theorem marked_charges {d k : ℕ} (hk : k ≤ d) (s : MarkedCycle d k) :
    k ≤ 32 * updates s := by
  have h₁ := many_bad_edges s.rect s.closed s.all s.black s.white hk
  have h₂ := four_charges s.sweep s.copies
  unfold updates
  omega

def penalty (n k : ℕ) := (log (5/4)/32) * n * k

theorem history_decay {d k : ℕ} (hk : k ≤ d) (n : ℕ)
    (path : Fin n → MarkedCycle d k) :
    (4 / 5 : ℝ) ^ (∑ j, updates (path j)) ≤ exp (-penalty n k) := by
  have hs := sum_le_sum (s := univ) (fun j _ => marked_charges hk (path j))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hs
  have hh : (n : ℝ) * k ≤ 32 * ((∑ j, updates (path j) : ℕ) : ℝ) := by exact_mod_cast hs
  have he : (4 / 5 : ℝ) = exp (-log (5 / 4)) := by
    rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [he, ← exp_nat_mul, exp_le_exp, penalty]
  linarith [mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))]

structure MarkedHistories (Z M : ℝ) where
  d : ℕ
  k : ℕ
  n : ℕ
  size : k ≤ d
  count : ℕ
  path : Fin count → Fin n → MarkedCycle d k
  w : Fin count → ℝ
  pos : ∀ a, 0 ≤ w a
  norm : ∑ a, w a ≤ Z
  branch : M ≤ ∑ a, w a * (4 / 5 : ℝ) ^ (∑ j, updates (path a j))

theorem backward_mass {Z M : ℝ} (h : StrictForward Z) (p : MarkedHistories Z M) :
    M ≤ exp (strictForwardCost h - penalty p.n p.k) := by
  rw [sub_eq_add_neg, exp_add]
  apply p.branch.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.norm.trans (strict_forward_collision h))
    (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (history_decay p.size p.n (p.path a)) (p.pos a)


end
end Paper.ReviewSlide
