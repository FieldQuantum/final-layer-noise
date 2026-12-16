import FinalLayer.MarkedRegion
import FinalLayer.Purification
import FinalLayer.Restriction

/-! From normalized conditional input vectors, a Pauli transfer identity,
and swap schedules to local projection records. The state may depend on
arbitrary exterior randomness and need not factor over the rectangles. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
  [MeasurableSpace Ξ] {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]

def measuredSquare (ψ : Ξ → Config V → A → ℂ) (z : A → ℝ) (p : Word V) (u : Ξ) :=
  (form (reduced (ψ u) z) p).re ^ 2

theorem integrated_swap (ψ : Ξ → Config V → A → ℂ)
    (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖^2 = 1) (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (hi : ∀ p, Integrable (measuredSquare ψ z p) μ₀) (S : Finset V) :
    ∑ p, swapCoeff S p * (∫ u, measuredSquare ψ z p u ∂μ₀) ≤ 1 := by
  have ht (p : Word V) : Integrable (fun u => swapCoeff S p * measuredSquare ψ z p u) μ₀ :=
    (hi p).const_mul _
  have hi' := integrable_finset_sum univ (fun p _ => ht p)
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun p _ => ht p)]
  apply le_trans (integral_mono hi' (integrable_const 1) (fun u =>
    joint_input_swap (ψ u) (hn u) z hz S))
  simp

structure BoxSchedule (idle : ℕ) (mass loss : ℝ) where
  Z : ℝ
  forward : Schedule Z
  backward : RectanglePaths Z mass
  depth : (idle:ℝ)*log 2 + forwardCost (scheduleForward forward) + 2*loss ≤
    swapPenalty backward.n backward.k

def scheduled_box {idle : ℕ} {mass loss : ℝ} (h : BoxSchedule idle mass loss) :
    RectangleData ((2:ℝ)^idle * mass) loss where
  Z := h.Z
  z := mass
  idle := idle
  h := scheduleForward h.forward
  p := h.backward
  marked := le_rfl
  depth := h.depth

def optMatching {V : Type} (o : Option (V × V)) : Matching V :=
  match o with
  | none => ∅
  | some p => {p}

/-- This record asks for transfer equalities, geometric data and an
input vector, without assuming a bound on the projected second moment. -/
inductive LayerInput (r : ℕ) (loss : ℝ) : ℝ → Prop
  | run {V A Ξ D : Type} [DecidableEq V] [Fintype V] [Fintype A] [Fintype D]
      [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
      (ψ : Ξ → Config V → A → ℂ) (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖^2 = 1)
      (z : D → A → ℝ) (hz : ∀ d a, |z d a| ≤ 1)
      (hi : ∀ d p, Integrable (measuredSquare ψ (z d) p) μ₀)
      (tag : V → Fin r) (U : Finset V) (e : ℕ → Option (V × V)) (t : ℕ)
      (proper : ∀ j < t, ∃ p, e j = some p ∧ p.1 ≠ p.2)
      (inside : ∀ j < t, ∀ p, e j = some p → tag p.1 = tag p.2)
      (marks : Fin r → Set (Set V)) (hm : ∀ i, ∀ A ∈ marks i, ∀ x ∈ A, tag x = i)
      (family : D → Finset (Finset V)) (f : D → ℕ → Word V → ℝ)
      (passes : ∀ d j, j < t → ∀ p, e j = some p → HaarPass {p} (f d j) (f d (j+1)))
      (endValue : ∀ d p, f d t p = ∫ u, measuredSquare ψ (z d) p u ∂μ₀)
      (idle : Fin r → ℕ) (count : (Fintype.card D : ℝ) ≤ ∏ i, (2:ℝ)^(idle i))
      (data : ∀ i, BoxSchedule (idle i)
        (∑ h ∈ permitted tag (fun j => optMatching (e j)) t marks i, localWeight tag U e t i h) loss) :
      LayerInput r loss (∑ d, ∑ p, selected U marks (family d) p * f d 0 p)

theorem layer_moment {r : ℕ} {loss y : ℝ} (h : LayerInput r loss y) :
    ProjectedMoment r loss y := by
  cases h with
  | run μ₀ ψ hn z hz hi tag U e t proper inside marks hm family f passes endValue idle count data =>
    let E := fun j => optMatching (e j)
    let c := fun d => selected U marks (family d)
    have edges : ∀ j < t, ∃ p, e j = some p ∧ p.1 ≠ p.2 ∧ E j = {p} := by
      intro j hj
      obtain ⟨p,hp,hne⟩ := proper j hj
      exact ⟨p,hp,hne,by simp [E,optMatching,hp]⟩
    have internal : ∀ j < t, ∀ a ∈ E j, tag a.1 = tag a.2 := by
      intro j hj a ha
      obtain ⟨p,hp,_,he⟩ := edges j hj
      rw [he] at ha
      rw [mem_singleton.mp ha]
      exact inside j hj p hp
    have hpass : ∀ d j, j < t → HaarPass (E j) (f d j) (f d (j+1)) := by
      intro d j hj
      obtain ⟨p,hp,_,he⟩ := edges j hj
      rw [he]
      exact passes d j hj p hp
    have hsq (d p) :
        Real.sqrt (∫ u, measuredSquare ψ (z d) p u ∂μ₀) ^ 2 =
          ∫ u, measuredSquare ψ (z d) p u ∂μ₀ :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hr := projected_from_layers E t c (relaxed U)
      (fun d q => Real.sqrt (∫ u, measuredSquare ψ (z d) q u ∂μ₀))
      (localWeight tag U e t) (assemble tag) marks (permitted tag E t marks)
      (fun d p => (selected_bound U marks (family d) p).1)
      (fun d p => (selected_bound U marks (family d) p).2)
      (local_nonneg tag U e t) (fun d => selected_hits U marks (family d))
      (permitted_of_hits tag E t internal marks hm)
      (separated_expansion tag U e E t edges inside)
      (fun d h => by
        simp only [hsq]
        exact integrated_swap ψ hn (z d) (hz d) (hi d) (assemble tag h))
      idle count _ (fun i => scheduled_box (data i)) (fun _ => le_rfl)
    have hsum (d) := sweep_transport E t (selected U marks (family d)) (f d) (hpass d)
    simp_rw [hsum,endValue]
    simpa only [hsq] using hr

theorem local_from_layers {Ω I U J : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {μ : Measure U} [IsProbabilityMeasure μ]
    {m : Ω → Finset I → ℝ} {b : U → Finset J → ℝ}
    {C r : ℕ} {loss : ℝ} {g : Ω → ℝ} {i j : I}
    (h : FlipLaw ν m) (hc : FlipLaw μ b)
    (xs : List (Finset I × Bool)) (hx : xs.length ≤ C)
    (hi : Integrable g ν) (hg : corner (cellTests m xs) i j g)
    (disintegrate : avgNorm ν m = avgNorm μ b)
    (layers : LayerInput r loss (∑ S, ∫ u, (b u S)^2 ∂μ)) :
    LocalProjection ν g C r loss :=
  projection_of_conditioning h hc xs hx hi hg disintegrate (layer_moment layers)

end
end FinalLayer
