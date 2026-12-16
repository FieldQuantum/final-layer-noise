import FinalLayer.Mobius

/-! S24 implies S35 for arbitrary Boolean functions of the defect set.
The two factors may be supported on overlapping blocks. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

theorem root_sum {K : Type*} (S : Finset K) (f : K → ℝ) :
    Real.sqrt |∑ k ∈ S, f k| ≤ ∑ k ∈ S, Real.sqrt |f k| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (root_triangle _ _).trans (add_le_add le_rfl ih)

theorem monomial_cost {q z a : ℝ} {k r : ℕ} (ha : |a| ≤ 2^k) (hk : k ≤ r+r)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hz' : 2*q ≤ z^2) :
    Real.sqrt |a| * (8*q^r) ≤ 8*z^k := by
  have h : (Real.sqrt |a| * q^r)^2 ≤ (z^k)^2 := by
    rw [mul_pow, sq_sqrt (abs_nonneg _),sq,← pow_add,← pow_mul,mul_comm k, pow_mul]
    apply (mul_le_mul ha (pow_le_pow_of_le_one hq hq' hk) (by positivity)
      (by positivity)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz' _
  have e := le_of_sq_le_sq h (by positivity)
  linarith

variable {I Ω X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] [DecidableEq X]
variable {ν : Measure Ω} {m : Ω → Finset I → ℝ} {i j : I}
variable {D : Finset X} {B : Finset I → Finset X} {q z : ℝ}

structure Joint (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (D : Finset X) (B : Finset I → Finset X) (q : ℝ) : Prop where
  inside : ∀ S, B S ⊆ D
  integrable : ∀ g, Integrable (rootCost m i j g) ν
  estimate : ∀ W ⊆ D, (∫ u, rootCost m i j (fun S => mark W (B S)) u ∂ν) ≤ 8*q^W.card

theorem cost_expansion {K : Type*} (H : Joint ν m i j D B q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hz' : 2*q ≤ z^2)
    (L : Finset K) (g : Finset I → ℝ) (a : K → ℝ) (W : K → Finset X) (d : K → ℕ)
    (hg : ∀ S, g S = ∑ k ∈ L, a k * mark (W k) (B S))
    (ha : ∀ k ∈ L, |a k| ≤ 2^(d k))
    (hw : ∀ k ∈ L, W k ⊆ D) (hd : ∀ k ∈ L, d k ≤ (W k).card + (W k).card) :
    (∫ u, rootCost m i j g u ∂ν) ≤ 8*∑ k ∈ L, z^(d k) := by
  let f := fun k S => mark (W k) (B S)
  let t := fun k u => Real.sqrt |a k| * rootCost m i j (f k) u
  have he (u : Ω) : signedSum (m u) i j g = ∑ k ∈ L, a k * signedSum (m u) i j (f k) := by
    unfold signedSum
    simp_rw [hg,sum_mul,mul_sum, mul_assoc]
    rw [sum_comm]
  have hm : ∀ u, rootCost m i j g u ≤ ∑ k ∈ L, t k u := by
    intro u
    rw [rootCost,he]
    apply (root_sum L _).trans
    exact sum_le_sum (fun k _ => by rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]; exact le_rfl)
  have hi : ∀ k ∈ L, Integrable (t k) ν :=
    fun k _ => (H.integrable (f k)).const_mul _
  apply (integral_mono (H.integrable g) (integrable_finset_sum L hi) hm).trans
  rw [integral_finset_sum _ hi, mul_sum]
  apply sum_le_sum
  intro k hk
  unfold t
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (H.estimate _ (hw _ hk)) (by positivity)).trans
    (monomial_cost (ha _ hk) (hd _ hk) hq hq' hz hz')

theorem boolean_cost (H : Joint ν m i j D B q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hz' : 2*q ≤ z^2)
    (J : Finset X → ℝ) (hj : ∀ A, |J A| ≤ 1) :
    (∫ u, rootCost m i j (fun S => J (B S)) u ∂ν) ≤ 8*partitionZ D J z :=
  cost_expansion H hq hq' hz hz' (family D J) _ (mob J) id card
    (fun S => boolean_expansion (H.inside S) J) (fun k _ => mob_bound J hj k)
    (fun _ hw => mem_powerset.mp (mem_filter.mp hw).1) (fun _ _ => Nat.le_add_right _ _)

theorem overlap_cost (H : Joint ν m i j D B q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hz' : 2*q ≤ z^2)
    (G J : Finset X → ℝ) (hg : ∀ A, |G A| ≤ 1) (hj : ∀ A, |J A| ≤ 1) :
    (∫ u, rootCost m i j (fun S => G (B S) * J (B S)) u ∂ν) ≤
      8*partitionZ D G z * partitionZ D J z := by
  let L := family D G ×ˢ family D J
  have he (S : Finset I) : G (B S) * J (B S) = ∑ p ∈ L,
      mob G p.1 * mob J p.2 * mark (p.1 ∪ p.2) (B S) := by
    rw [boolean_expansion (H.inside S) G,boolean_expansion (H.inside S) J]
    unfold L
    rw [sum_product,sum_mul]
    apply sum_congr rfl
    intro A _
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    rw [← mark_union]
    ring
  have he' : 8*partitionZ D G z * partitionZ D J z =
      8*∑ p ∈ L, z^(p.1.card+p.2.card) := by
    unfold L partitionZ
    rw [mul_assoc, sum_product,sum_mul]
    simp_rw [pow_add, mul_sum]
  rw [he']
  apply cost_expansion H hq hq' hz hz' L _ (fun p => mob G p.1 * mob J p.2)
    (fun p => p.1 ∪ p.2) (fun p => p.1.card+p.2.card) he
  · intro p _
    rw [abs_mul,pow_add]
    exact mul_le_mul (mob_bound G hg _) (mob_bound J hj _) (by positivity) (by positivity)
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact union_subset (mem_powerset.mp (mem_filter.mp h₁).1)
      (mem_powerset.mp (mem_filter.mp h₂).1)
  · intro p _
    exact Nat.add_le_add (card_le_card subset_union_left) (card_le_card subset_union_right)

end
end FinalLayer
