import FinalLayer.Cost
import FinalLayer.Families
import FinalLayer.Separation

/-! From the joint defect estimate S24 to the averaged two-point bound S4. A physical factorization input is needed only across separated sets of blocks. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {I Ω : Type*} [DecidableEq I] {N R : ℕ} {P : Finset Point}
variable {block : I → Point} {B : Finset I → Finset Point}

open scoped Classical in
def endpointPart (block : I → Point) (j : I) (S : Finset I) :=
  S.filter (fun a => linked touch (S.image block) (block j) (block a))

def LocalMoments (block : I → Point) (m : Finset I → ℝ) :=
  ∀ S T : Finset I, (∀ x ∈ S, ∀ y ∈ T, ¬touch (block x) (block y)) →
    m (S ∪ T) = m S * m T

theorem separated_moments (j : I) {m : Finset I → ℝ} (h : LocalMoments block m)
    (V S : Finset I) (hs : S ⊆ V) : Splits m (endpointPart block j V) S := by
  classical
  let C := endpointPart block j V
  have hsep : ∀ x ∈ S \ C, ∀ y ∈ S ∩ C, ¬touch (block x) (block y) := by
    intro x hx y hy ht
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    have hxv := hs hx
    have hyv := hs hy
    apply hx'
    refine mem_filter.mpr ⟨hxv,?_⟩
    intro f hf
    exact ((mem_filter.mp hy').2 f hf).trans
      (hf _ (mem_image_of_mem block hyv) _ (mem_image_of_mem block hxv) (touch_symm ht))
  have hu : (S \ C) ∪ (S ∩ C) = S := by
    ext
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have H := h _ _ hsep
  rw [hu] at H
  exact H

structure BlockLayout (block : I → Point) (N R : ℕ) (P : Finset Point)
    (B : Finset I → Finset Point) (i j : I) : Prop where
  inside : ∀ x, block x ∈ grid N
  holes : P ⊆ grid N
  unread : ∀ x, block x ∉ P
  distinct : Set.InjOn Prod.fst (↑P : Set Point)
  distance : spanAtLeast (block i) (block j) R
  marked : ∀ S, markedBoundary (grid N) (S.image block) (B S)

omit [DecidableEq I] in
theorem cut_from_grid {i j : I} (L : BlockLayout block N R P B i j) (V : Finset I)
    (he : cover (fun S => truth (largeEvent R) (B S))
      (fun S => truth (holesEvent P) (B S)) V ≠ 1) :
    i ∉ endpointPart block j V ∧ (j ∈ V → j ∈ endpointPart block j V) := by
  classical
  refine ⟨?_,fun h => mem_filter.mpr ⟨h,fun _ _ => Iff.rfl⟩⟩
  intro hi
  obtain ⟨hi,hij⟩ := mem_filter.mp hi
  have hs : V.image block ⊆ grid N := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact L.inside x
  have hp : P ⊆ grid N \ V.image block := by
    intro y hy
    refine mem_sdiff.mpr ⟨L.holes hy,?_⟩
    intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact L.unread x hy
  have hj : block j ∈ V.image block :=
    (hij (fun y => y ∈ V.image block) (fun _ ha _ hb _ => iff_of_true ha hb)).mpr (mem_image_of_mem block hi)
  have hd := separation (mem_image_of_mem block hi) hj hs
    (fun f hf => (hij f hf).symm) L.distance hp (L.marked V)
  apply he
  dsimp only [cover]
  rcases hd with h | h
  · rw [(truth_iff _ _).mpr h]; ring
  · rw [(truth_iff _ _).mpr h]; ring

variable [Fintype I] [MeasurableSpace Ω]

theorem pair_of_joint {ν : Measure Ω} {m : Ω → Finset I → ℝ} {i j : I}
    (L : BlockLayout block N R P B i j) (hf : ∀ u, LocalMoments block (m u))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ exp (-49))
    (J : Joint ν m i j (grid N) B q)
    {a b c d : Ω → ℝ} (hp : ∀ u, 0 ≤ a u ∧ 0 ≤ b u ∧ 0 ≤ c u ∧ 0 ≤ d u)
    (hw : ∀ u, (∑ S, m u S) = 4*a u ∧ (∑ S, m u S * walshSign j S) = 4*b u ∧
      (∑ S, m u S * walshSign i S) = 4*c u ∧
      (∑ S, m u S * walshSign i S * walshSign j S) = 4*d u)
    {e : ℝ} (hu : e ≤ 1)
    (hd : e = ∫ u, 4 * |det4 (a u) (b u) (c u) (d u)| /
      mass (a u) (b u) (c u) (d u) ∂ν) :
    e ≤ 16 * exp 1 * ((N:ℝ)^2 * exp (-(1:ℝ)*R) + exp (-(1:ℝ)*P.card)) := by
  have hz : 2*q ≤ (activity^2)^2 := by
    have h₀ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply (mul_le_mul h₀ hq' hq (exp_pos _).le).trans
    rw [← exp_add,activity,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    norm_num
  have hq₁ : q ≤ 1 := hq'.trans (exp_le_one_iff.mpr (by norm_num))
  let G := truth (largeEvent R)
  let H := truth (holesEvent P)
  have hG := boolean_cost J hq hq₁ (sq_nonneg activity) hz G (truth_bound _)
  have hH := boolean_cost J hq hq₁ (sq_nonneg activity) hz H (truth_bound _)
  have hK := overlap_cost J hq hq₁ (sq_nonneg activity) hz G H (truth_bound _) (truth_bound _)
  have hu' : 0 ≤ partitionZ (grid N) G (activity^2) := sum_nonneg fun _ _ => by positivity
  exact pair_of_cost i j hp hw (fun S => G (B S)) (fun S => H (B S)) (endpointPart block j)
    (fun u V h => ⟨(cut_from_grid L V h).1,(cut_from_grid L V h).2,separated_moments j (hf u) V⟩)
    (J.integrable _) (J.integrable _) (J.integrable _) hu' hG hH hK
    (by norm_num : (0:ℝ)<1) (bound_large N R) (bound_holes _ _ L.distinct) hu hd

end
end FinalLayer
