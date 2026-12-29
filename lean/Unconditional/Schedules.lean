import Unconditional.Forward
import FinalLayer.Trajectories

/-! Construct the four-layer step used by the collision recurrence from
a generated swap law, gate coverage and the shell cost. Each initial
configuration needs just one maximizing trajectory as a witness. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section


structure Round (V : Labels) where
  xs : List Point
  E : Finset Edge
  roots : Labels
  g : ℕ
  e : ℕ → Edge
  span : spans V E roots
  fresh : ∀ p ∈ E, p.1 ∉ xs ∧ p.2 ∉ xs
  cover : ∀ p ∈ E, ∃ t < g, e t = p
  degree : ∀ x, (incident E x).card ≤ 4

variable {V : Labels} {μ : SwapLaw}

def extendLaw (r : Round V) (μ : SwapLaw) : SwapLaw :=
  fun f => μ (grow r.xs (propagate r.e r.g f))

def roundCost (r : Round V) (α t : ℝ) :=
  r.xs.length * log (4/3) + α*(r.roots.card + (r.E.card:ℝ)*exp (-t))

theorem run_round (r : Round V) (A : Labels) :
    ∃ S, Sweep r.E r.g r.e S ∧ badEdges r.E (S 0) = badEdges r.E A ∧
      grow r.xs (propagate r.e r.g (fun _ => 1)) A ≤
        (4/3:ℝ)^r.xs.length * (4/5:ℝ)^(active r.g r.e S).card := by
  obtain ⟨T,ht,hh⟩ := grow_max r.xs A (propagate r.e r.g (fun _ => 1))
  obtain ⟨S,hs,hf,hle⟩ := trajectory r.e r.g T (fun _ => 1)
  refine ⟨S,⟨r.cover,r.degree,?_⟩,?_,?_⟩
  · intro t h x hn
    have hu := hf t h x hn
    exact ⟨mem_filter.mpr ⟨mem_range.mpr h,hu.1⟩,hu.2⟩
  · rw [hs]
    apply filter_congr
    intro p hp
    rw [ht p.1 (r.fresh p hp).1,ht p.2 (r.fresh p hp).2]
  · rw [mul_one] at hle
    exact hh.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem generated_step (h : Generated V μ) (r : Round V) {α B t : ℝ}
    (scale : α*t = log (5/4)/8) (budget : roundCost r α t ≤ B) :
    ForwardStep α B (μ (fun _ => 1)) (extendLaw r μ (fun _ => 1)) := by
  obtain ⟨a,hp,ha,hpur⟩ := generated_purity h
  choose S hs using run_round r
  refine ForwardStep.sweep (K := Unit) V r.roots r.E r.span a hp hpur ?_ r.g r.e
    (fun A _ => S A) (fun A _ _ => (hs A).1) (fun A _ _ => (hs A).2.1)
    (fun _ _ => 1) (by intros;norm_num) (by intros;simp) _ t scale budget ?_
  · simpa only [mul_one] using ha (fun _ => 1)
  · rw [extendLaw,ha,exp_nat_mul,exp_log (by norm_num),Finset.mul_sum]
    apply sum_le_sum
    intro A hA
    simp only [one_mul,Fintype.sum_unique]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs A).2.2 (hp A hA)

/-- A succession of generated configurations. The trace and mass bound
are proved for every round by the same argument. -/
structure Schedule (Z : ℝ) where
  α : ℝ
  B : ℝ
  t : ℝ
  initial : ℝ
  extra : ℝ
  groups : ℕ
  V : ℕ → Labels
  law : ℕ → SwapLaw
  alpha_pos : 0 < α
  alpha_le : α ≤ 1
  scale : α*t = log (5/4)/8
  initial_nn : 0 ≤ initial
  overhead_nn : 0 ≤ B
  first : law 0 (fun _ => 1) ≤ exp initial
  rounds : ∀ j < groups, Generated (V j) (law j) ∧
    ∃ r : Round (V j), roundCost r α t ≤ B ∧ law (j+1) = extendLaw r (law j)
  terminal : Z ≤ exp extra * law groups (fun _ => 1)

def scheduleForward {Z : ℝ} (s : Schedule Z) : Forward Z where
  α := s.α
  B := s.B
  initial := s.initial
  extra := s.extra
  groups := s.groups
  mass j := s.law j (fun _ => 1)
  alpha_pos := s.alpha_pos
  alpha_le := s.alpha_le
  initial_nn := s.initial_nn
  overhead_nn := s.overhead_nn
  first := s.first
  steps := by
    intro j hj
    obtain ⟨h,r,hr,hl⟩ := s.rounds j hj
    rw [hl]
    exact generated_step h r s.scale hr
  terminal := s.terminal

theorem scheduled_bound {Z : ℝ} (s : Schedule Z) :
    Z ≤ exp (s.extra + (exp (-s.α*s.groups)*s.initial + s.B/s.α)) :=
  forward_collision (scheduleForward s)

end
end FinalLayer.Repaired
