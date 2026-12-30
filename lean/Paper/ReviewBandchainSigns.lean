import Paper.CycleCircuitWalshCost

/-!
# Signs and exchange of ordered Walsh supports (SM S3)

The two products are expanded separately before subtraction. The exchange
preserves the unordered union and symmetric difference. Its absence of
fixed points is only needed for nonvanishing terms.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.CycleCircuit.WalshCost
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

/-- A character meeting the discarded sites averages to zero in every
fiber of the restriction, by reversing one discarded bit. -/
theorem discarded_character (A S : Finset I) (x : I → Bool) {i : I} (hi : i ∈ S)
    (ha : i ∉ A) :
    (∑ y ∈ univ.filter (Sampler.agreeOn A x), character y S) = 0 := by
  let f := fun y => if Sampler.agreeOn A x y then character y S else 0
  have ht (y : I → Bool) : invertBit (invertBit y i) i = y := by
    simp [invertBit]
  let e : (I → Bool) ≃ (I → Bool) := ⟨fun y => invertBit y i,fun y => invertBit y i,ht,ht⟩
  have he (y : I → Bool) : f (e y) = -f y := by
    have h : Sampler.agreeOn A x (invertBit y i) ↔ Sampler.agreeOn A x y := by
      unfold Sampler.agreeOn
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [invertBit,Function.update_of_ne (show j ≠ i from fun h => ha (h ▸ hj))]
    change f (invertBit y i) = _
    simp [f,h,character_flip,walshSign,hi]
    split <;> simp
  have hs := Equiv.sum_comp e f
  simp only [he,sum_neg_distrib] at hs
  rw [sum_filter]
  change ∑ y, f y = 0
  linarith

omit [Fintype I] in
theorem exchange_symmetric_difference (C : Finset I → Finset I) (p : SupportPair I) :
    let q := FinalLayer.exchange C p
    (q.1 ∪ q.2) \ (q.1 ∩ q.2) = (p.1 ∪ p.2) \ (p.1 ∩ p.2) := by
  intro q
  ext x
  simp only [q,FinalLayer.exchange,mem_sdiff,mem_union,mem_inter,swap_mem]
  tauto

omit [Fintype I] in
theorem bracket_ne (p : SupportPair I) (j : I) :
    walshSign j p.2 - walshSign j p.1 ≠ 0 ↔ j ∈ (p.1 ∪ p.2) \ (p.1 ∩ p.2) := by
  by_cases ha : j ∈ p.1 <;> by_cases hb : j ∈ p.2 <;> norm_num [walshSign,ha,hb]

omit [Fintype I] in
theorem exchange_moves (C : Finset I → Finset I) (p : SupportPair I) (j : I)
    (hj : j ∈ C (occupied p)) (hne : walshSign j p.2 - walshSign j p.1 ≠ 0) :
    FinalLayer.exchange C p ≠ p := by
  intro he
  have h : j ∈ (FinalLayer.exchange C p).1 ↔ j ∈ p.2 := by
    simp [FinalLayer.exchange,swap_mem,hj]
  rw [he] at h
  rw [bracket_ne] at hne
  simp only [mem_sdiff,mem_union,mem_inter] at hne
  tauto

omit [Fintype I] in
theorem component_moves (block : I → Point) (m : Finset I → ℝ) (i j : I)
    (p : SupportPair I) (h : kernel m i j p ≠ 0) :
    FinalLayer.exchange (endpointPart block j) p ≠ p := by
  classical
  have hne : walshSign j p.2 - walshSign j p.1 ≠ 0 := by
    intro he
    exact h (by rw [kernel,he,mul_zero])
  have hj := (mem_sdiff.mp ((bracket_ne p j).mp hne)).1
  exact exchange_moves _ _ j (mem_filter.mpr ⟨hj,fun _ _ => Iff.rfl⟩) hne

omit [Fintype I] in
theorem character_set (z : I → Bool) {i j : I} (hij : i ≠ j) (A : Finset I)
    (a b : Bool) :
    character (setBits z i j a b) A = character (reset z i j) A *
      (if a then walshSign i A else 1) * (if b then walshSign j A else 1) := by
  cases a <;> cases b
  · simp [setBits,reset]
  · rw [← invert_right,character_flip]
    simp [setBits,reset]
  · rw [← invert_left hij,character_flip]
    simp
  · rw [← invert_right,← invert_left hij,character_flip,character_flip]
    simp

theorem scaled_entry (p : (I → Bool) → ℝ) (z : I → Bool)
    {i j : I} (hij : i ≠ j) (a b : Bool) :
    (2:ℝ)^(Fintype.card I) * p (setBits z i j a b) =
    ∑ A, exterior (walsh p) z i j A * (if a then walshSign i A else 1) *
      (if b then walshSign j A else 1) := by
  rw [← walsh_invert]
  refine sum_congr rfl fun A _ => ?_
  rw [signedWalsh,character_set z hij]
  unfold CycleCircuit.WalshCost.exterior signed
  ring

theorem diagonal_product (p : (I → Bool) → ℝ) (z : I → Bool)
    {i j : I} (hij : i ≠ j) :
    let f := fun a b => (2:ℝ)^(Fintype.card I) * p (setBits z i j a b)
    let r := exterior (walsh p) z i j
    f false false * f true true =
      ∑ A, ∑ B, r A * r B * walshSign i B * walshSign j B := by
  intro f r
  unfold f
  rw [scaled_entry p z hij, scaled_entry p z hij,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  simp [r,mul_assoc]

theorem cross_product (p : (I → Bool) → ℝ) (z : I → Bool)
    {i j : I} (hij : i ≠ j) :
    let f := fun a b => (2:ℝ)^(Fintype.card I) * p (setBits z i j a b)
    let r := exterior (walsh p) z i j
    f false true * f true false =
      ∑ A, ∑ B, r A * r B * walshSign j A * walshSign i B := by
  intro f r
  unfold f
  rw [scaled_entry p z hij,scaled_entry p z hij,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  simp [r]
  ring

theorem unweighted (p : (I → Bool) → ℝ) (z : I → Bool) {i j : I}
    (hij : i ≠ j) :
    D (exterior (walsh p) z i j) i j (fun _ => 1) =
      CycleCircuit.Reveal.determinant (fun a b =>
        (2:ℝ)^(Fintype.card I) * p (setBits z i j a b)) := by
  rw [CycleCircuit.Reveal.determinant,det4,diagonal_product p z hij,cross_product p z hij,
    D,Fintype.sum_prod_type,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  simp only [kernel]
  ring

end
end Paper.ReviewBandchain
