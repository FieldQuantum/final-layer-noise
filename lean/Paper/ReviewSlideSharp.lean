import Paper.ReviewSlideCharge

/-!
# The exact four-layer contraction at the article's value of alpha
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


theorem gate_copy (e : Edge) (f : TestFn) (S : Labels) :
    ∃ T, (e.1 ∈ T ↔ e.2 ∈ T) ∧ (∀ x, ¬(x ∈ S ↔ x ∈ T) →
      ¬(e.1 ∈ S ↔ e.2 ∈ S) ∧ (x = e.1 ∨ x = e.2)) ∧
      gateStep e f S ≤ (if e.1 ∈ S ↔ e.2 ∈ S then 1 else 4/5) * f T := by
  unfold gateStep
  by_cases h : e.1 ∈ S ↔ e.2 ∈ S
  · exact ⟨S,h,fun x hx => (hx Iff.rfl).elim,by simp [h]⟩
  rw [if_neg h,if_neg h]
  rcases le_total (f (white e S)) (f (black e S)) with hl|hl
  · refine ⟨black e S,by simp [black],?_,by linarith⟩
    intro x hx
    refine ⟨h,?_⟩
    by_contra! hn
    exact hx (by simp [black,hn.1,hn.2])
  refine ⟨white e S,by simp [white],?_,by linarith⟩
  intro x hx
  refine ⟨h,?_⟩
  by_contra! hn
  exact hx (by simp [white,hn.1,hn.2])

theorem copying_trajectory (e : ℕ → Edge) (g : ℕ) (A : Labels) (f : TestFn) :
    ∃ S, S 0 = A ∧ Copies g e S ∧ follows g e S ∧
      propagate e g f A ≤ (4/5:ℝ)^(active g e S).card * f (S g) := by
  induction g generalizing f with
  | zero => exact ⟨fun _ => A,rfl,by simp [Copies],by simp [follows],by simp [propagate,active]⟩
  | succ g ih =>
    obtain ⟨S,h₀,hc,hf,hh⟩ := ih (gateStep (e g) f)
    obtain ⟨T,htc,ht,hle⟩ := gate_copy (e g) f (S g)
    refine ⟨Function.update S (g+1) T,by simp [h₀],?_,?_,?_⟩
    · intro t h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hlt
      · rw [Function.update_self]
        exact htc
      rw [Function.update_of_ne (Nat.succ_lt_succ hlt).ne]
      exact hc t hlt
    · intro t h x
      rw [Function.update_of_ne h.ne]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hlt
      · rw [Function.update_self]
        exact ht x
      rw [Function.update_of_ne (Nat.succ_lt_succ hlt).ne]
      exact hf t hlt x
    rw [propagate,active_extend,Function.update_self,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem descendants {V : Labels} (r : StrictRound V) (A : Labels) :
    grow r.xs (propagate r.e r.g (fun _ => 1)) A ≤
      (4 / 3 : ℝ) ^ r.xs.length * exp (-(log (5/4)/4)*(badEdges r.E A).card) := by
  obtain ⟨T,ht,hh⟩ := grow_max r.xs A (propagate r.e r.g (fun _ => 1))
  obtain ⟨S,hs,hcopy,hf,hle⟩ := copying_trajectory r.e r.g T (fun _ => 1)
  have hw : Sweep r.E r.g r.e S := by
    refine ⟨r.cover,r.degree,?_⟩
    intro t h x hn
    have hu := hf t h x hn
    exact ⟨mem_filter.mpr ⟨mem_range.mpr h,hu.1⟩,hu.2⟩
  have he : badEdges r.E (S 0) = badEdges r.E A := by
    rw [hs]
    refine filter_congr fun p hp => ?_
    rw [ht p.1 (r.fresh p hp).1, ht p.2 (r.fresh p hp).2]
  rw [mul_one] at hle
  rw [←he]
  exact hh.trans (mul_le_mul_of_nonneg_left (hle.trans (four_penalty hw hcopy)) (by positivity))

theorem four_layer {V : Labels} {μ : SwapLaw} (h : Generated V μ)
    (r : StrictRound V) {α t z : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (scale : α * t = log (5 / 4) / 4) (hz : μ (fun _ => 1) ≤ exp z) :
    strictExtendLaw r μ (fun _ => 1) ≤ exp ((1-α)*z + strictRoundCost r α t) := by
  obtain ⟨a,hp,ha,hpur⟩ := generated_purity h
  have hcap := coefficient_cap V.powerset a
    (fun A Y => (1 / 2 : ℝ) ^ ((A \ Y) ∪ (Y \ A)).card)
    hp (fun _ _ _ _ => by positivity) (by intro Y _; simp) hpur
  have hm : ∑ A ∈ V.powerset, a A ≤ exp z := by simpa only [ha,mul_one] using hz
  unfold strictRoundCost
  refine strict_collision_step r.span hα hα' hcap hm ?_
  rw [strictExtendLaw,ha,exp_nat_mul,exp_log (by norm_num),mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp A hA)
  have hc := descendants r A
  rw [←scale,neg_mul,←mul_neg,mul_assoc,mul_neg t,←neg_mul t] at hc
  exact hc

theorem collision_sharp {Z : ℝ} (q : StrictSchedule Z) (hα : 2*q.α ≤ 1) :
    Z ≤ exp (q.extra + (exp (-(2*q.α)*q.groups)*q.initial + q.B/q.α)) := by
  have hpos := q.alpha_pos
  have hc := collision_iterate (by positivity : 0 < 2*q.α) hα q.initial_nn
    (show 0 ≤ 2*q.B from mul_nonneg (by norm_num) q.overhead_nn)
    (fun k => q.law k (fun _ => 1)) q.groups q.first
  have hs : ∀ k < q.groups, ∀ z, q.law k (fun _ => 1) ≤ exp z →
      q.law (k+1) (fun _ => 1) ≤ exp ((1-2*q.α)*z+2*q.B) := by
    intro k hk z hz
    obtain ⟨h,r,hB,hr⟩ := q.rounds k hk
    have ht : 2*q.α*q.t = log (5/4) / 4 := by rw [mul_assoc,q.scale]; ring
    rw [hr]
    refine (four_layer h r (by positivity) hα ht hz).trans ?_
    refine exp_le_exp.mpr (add_le_add le_rfl ?_)
    unfold strictRoundCost at hB ⊢
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.xs.length)
      (log_nonneg (by norm_num : (1:ℝ) ≤ 4/3))]
  rw [exp_add]
  apply q.terminal.trans
  refine mul_le_mul_of_nonneg_left (le_trans (hc hs) ?_) (exp_pos _).le
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem collision {Z : ℝ} (q : StrictSchedule Z) (hα : 2*q.α ≤ 1) :
    Z ≤ exp (strictForwardCost (strictScheduleForward q)) := by
  have hpos := q.alpha_pos
  refine (collision_sharp q hα).trans (exp_le_exp.mpr (add_le_add le_rfl
    (add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) q.initial_nn) le_rfl)))
  exact mul_le_mul_of_nonneg_right (show -(2*q.α) ≤ -q.α by linarith)
    (Nat.cast_nonneg q.groups)

end
end Paper.ReviewSlide
