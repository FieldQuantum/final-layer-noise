import Paper.CycleCircuitExposedPair

/-!
# Ordered Walsh multipliers and the endpoint signs

In the manuscript the endpoints are fixed to positive spins before
the signed expansion. Averaging the two extra bits gives exactly the
same absolute value for every union-dependent multiplier.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.WalshCost
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.CircuitDisintegration
open scoped Classical
noncomputable section

variable {I Ω : Type} [DecidableEq I] [Fintype I]

def D (m : Finset I → ℝ) (i j : I) (g : SupportPair I → ℝ) :=
  ∑ p, g p * kernel m i j p

def unionWeight (g : Finset I → ℝ) (p : SupportPair I) := g (occupied p)

def productWeight (g h : Finset I → ℝ) (p : SupportPair I) := g p.1 * h p.2

def applySign (m : Finset I → ℝ) (i : I) : Finset I → ℝ :=
  fun S => m S * walshSign i S

def signed (m : Finset I → ℝ) (z : I → Bool) : Finset I → ℝ :=
  fun S => m S * character z S

def reset (z : I → Bool) (i j : I) := Function.update (Function.update z i false) j false

def exterior (m : Finset I → ℝ) (z : I → Bool) (i j : I) :=
  signed m (reset z i j)

omit [Fintype I] in
theorem signed_flip (m : Finset I → ℝ) (z : I → Bool) (i : I) :
    signed m (invertBit z i) = applySign (signed m z) i := by
  funext S
  simp only [signed,applySign,character_flip,mul_assoc]

omit [Fintype I] in
theorem sign_sq (i : I) (S : Finset I) : walshSign i S * walshSign i S = 1 := by
  unfold walshSign
  split <;> norm_num

theorem D_left (m : Finset I → ℝ) (i j : I) (g : Finset I → ℝ) :
    D (applySign m i) i j (unionWeight g) = -D m i j (unionWeight g) := by
  unfold D
  rw [←Equiv.sum_comp (Equiv.prodComm _ _) (fun p => unionWeight g p * kernel m i j p),
    ←sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [unionWeight,occupied,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
    kernel,applySign]
  rw [union_comm p.2,← mul_assoc]
  have h := sign_sq i p.2
  linear_combination g (p.1 ∪ p.2) * m p.1 * m p.2 * walshSign i p.1 *
    (walshSign j p.2 - walshSign j p.1) * h

theorem D_right (m : Finset I → ℝ) (i j : I) (g : SupportPair I → ℝ) :
    D (applySign m j) i j g = -D m i j g := by
  unfold D
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold kernel applySign
  linear_combination g p * m p.1 * m p.2 * walshSign i p.2 *
    (walshSign j p.1 * sign_sq j p.2 - walshSign j p.2 * sign_sq j p.1)

theorem abs_reset (m : Finset I → ℝ) (z : I → Bool) (i j : I) (g : Finset I → ℝ) :
    |D (exterior m z i j) i j (unionWeight g)| =
    |D (signed m z) i j (unionWeight g)| := by
  have h (x : I → Bool) (a : I) :
      Function.update x a false = if x a then invertBit x a else x := by
    cases h : x a
    · simp only [Bool.false_eq_true,if_false]
      rw [←h]
      simp
    · simp [invertBit,h]
  unfold exterior reset
  rw [h _ j]
  split
  · rw [signed_flip,D_right,abs_neg,h _ i]
    split
    · rw [signed_flip,D_left,abs_neg]
    rfl
  · rw [h _ i]
    split
    · rw [signed_flip,D_left,abs_neg]
    rfl

omit [Fintype I] in
theorem character_product (z : I → Bool) (A B : Finset I) :
    character z A * character z B = character z ((A ∪ B) \ (A ∩ B)) := by
  have h : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have hs : character z (A ∩ B) * character z (A ∩ B) = 1 := by
    rw [character,←prod_mul_distrib]
    exact prod_eq_one fun i _ => by cases hz : z i <;> simp [signBit]
  unfold character at *
  rw [←prod_union_inter,←prod_sdiff h,mul_assoc,hs,mul_one]

theorem character_reset (z : I → Bool) (i j : I) (A : Finset I) :
    character (reset z i j) A = character z (A ∩ (univ \ {i,j})) := by
  unfold character
  rw [←prod_sdiff (show A ∩ (univ \ {i,j}) ⊆ A from inter_subset_left)]
  have he : (∏ a ∈ A \ (A ∩ (univ \ {i,j})), signBit (reset z i j a)) = 1 := by
    refine prod_eq_one fun a ha => ?_
    simp only [mem_sdiff,mem_inter,mem_univ,true_and,mem_insert,mem_singleton] at ha
    have h : a = i ∨ a = j := by tauto
    rcases h with rfl|rfl
    · by_cases heq : a = j
      · subst j
        simp [reset,signBit]
      simp [reset,signBit,heq]
    · simp [reset,signBit]
  rw [he,one_mul]
  refine prod_congr rfl fun a ha => ?_
  simp only [mem_inter,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] at ha
  simp [reset,ha.2.1,ha.2.2]


/-- The ordered expansion with the exterior character evaluated on the
symmetric difference of the two supports. -/
theorem expansion (m : Finset I → ℝ) (z : I → Bool) (i j : I) (g : SupportPair I → ℝ) :
    D (exterior m z i j) i j g =
    ∑ p : SupportPair I, g p * m p.1 * m p.2 *
      character z (((p.1 ∪ p.2) \ (p.1 ∩ p.2)) ∩ (univ \ {i,j})) *
      walshSign i p.2 * (walshSign j p.2 - walshSign j p.1) := by
  refine sum_congr rfl fun p _ => ?_
  rw [←character_reset,←character_product]
  unfold kernel exterior signed
  ring

/-- Component exchange on arbitrary union multipliers equal to one on
occupied connections of the two endpoint blocks. -/
theorem exchange {block : I → Point} (m : Finset I → ℝ) (i j : I)
    (g : Finset I → ℝ) (h : LocalMoments block m)
    (hg : ∀ V, block i ∈ V.image block → block j ∈ V.image block →
      linked touch (V.image block) (block i) (block j) → g V = 1) :
    D m i j (unionWeight g) = D m i j (fun _ => 1) := by
  refine component_exchange m i j g (endpointPart block j) ?_
  intro V hne
  refine ⟨?_,fun hj => mem_filter.mpr ⟨hj,fun _ _ => Iff.rfl⟩,separated_moments j h V⟩
  intro hi
  obtain ⟨hi',hc⟩ := mem_filter.mp hi
  have hvi := mem_image_of_mem block hi'
  have hvj : block j ∈ V.image block :=
    (hc (fun y => y ∈ V.image block) (fun _ ha _ hb _ => iff_of_true ha hb)).mpr hvi
  exact hne (hg V hvi hvj (fun f hf => (hc f hf).symm))

end
end Paper.CycleCircuit.WalshCost
