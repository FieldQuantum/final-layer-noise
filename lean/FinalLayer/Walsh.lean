import FinalLayer.JointPair
import FinalLayer.Deletion

/-! Finite Boolean Walsh inversion and the change between uniform and Born-weighted exterior records. No lower bound on a record probability is assumed. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {I : Type*} [DecidableEq I]

def signBit (b : Bool) : ℝ := if b then -1 else 1

def character (x : I → Bool) (S : Finset I) := ∏ i ∈ S, signBit (x i)

def invertBit (x : I → Bool) (i : I) := Function.update x i (!x i)

theorem character_flip (x : I → Bool) (i : I) (S : Finset I) :
    character (invertBit x i) S = character x S * walshSign i S := by
  by_cases hi : i ∈ S
  · unfold character
    rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (fun j => signBit (x j)) hi]
    have he : (∏ j ∈ S.erase i, signBit (invertBit x i j)) =
        ∏ j ∈ S.erase i, signBit (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [invertBit, Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, invertBit,Function.update_self,walshSign,if_pos hi]
    cases x i <;> simp [signBit]
  · rw [walshSign, if_neg hi, mul_one]
    exact prod_congr rfl (fun j hj => by
      rw [invertBit,Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))])

variable [Fintype I]

def walsh (p : (I → Bool) → ℝ) (S : Finset I) :=
  ∑ y, p y * character y S

def signedWalsh (p : (I → Bool) → ℝ) (x : I → Bool) (S : Finset I) :=
  walsh p S * character x S

omit [DecidableEq I] in
theorem walsh_orthogonal (x y : I → Bool) :
    (∑ S : Finset I, character y S * character x S) =
      if y = x then (2:ℝ)^(Fintype.card I) else 0 := by
  classical
  have he : (∑ S : Finset I, character y S * character x S) =
      ∏ i, (1 + signBit (y i)*signBit (x i)) := by
    rw [prod_one_add]
    simp [character,prod_mul_distrib]
  rw [he]
  by_cases h : y = x
  · subst y
    have hs : ∀ b, signBit b * signBit b = 1 := by intro b; cases b <;> norm_num [signBit]
    simp [hs]
    norm_num
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hy : y i <;> cases hx : x i <;> simp_all [signBit]

theorem walsh_invert (p : (I → Bool) → ℝ) (x : I → Bool) :
    (∑ S, signedWalsh p x S) = 2^(Fintype.card I) * p x := by
  classical
  unfold signedWalsh walsh
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,walsh_orthogonal]
  simp [mul_ite,mul_comm]

def entry (p : (I → Bool) → ℝ) (z : I → Bool) :=
  (2:ℝ)^(Fintype.card I) * p z / 4

theorem four_values (p : (I → Bool) → ℝ) (z : I → Bool) (i j : I) :
    let m := signedWalsh p z
    (∑ S, m S) = 4 * entry p z ∧
    (∑ S, m S * walshSign j S) = 4 * entry p (invertBit z j) ∧
    (∑ S, m S * walshSign i S) = 4 * entry p (invertBit z i) ∧
    (∑ S, m S * walshSign i S * walshSign j S) = 4 * entry p (invertBit (invertBit z i) j) := by
  intro m
  have he (y : I → Bool) : (∑ S, signedWalsh p y S) = 4*entry p y := by
    rw [walsh_invert,entry]
    ring
  have hf (y : I → Bool) (k : I) (S : Finset I) :
      signedWalsh p (invertBit y k) S = signedWalsh p y S * walshSign k S := by
    rw [signedWalsh,signedWalsh,character_flip,mul_assoc]
  refine ⟨he z,?_,?_,?_⟩
  · simpa only [hf,m] using he (invertBit z j)
  · simpa only [hf,m] using he (invertBit z i)
  · simpa only [hf,m] using he (invertBit (invertBit z i) j)

theorem signed_local {p : (I → Bool) → ℝ} {block : I → Point}
    (h : LocalMoments block (walsh p)) (z : I → Bool) :
    LocalMoments block (signedWalsh p z) := by
  intro S T hs
  have hd : Disjoint S T := disjoint_left.mpr fun x hx hy =>
    hs x hx x hy (by unfold touch; omega)
  unfold signedWalsh character
  rw [h S T hs,prod_union hd]
  ring

def spinCov (a b c d : ℝ) :=
  (a-b-c+d)/mass a b c d - ((a+b-c-d)/mass a b c d)*((a-b+c-d)/mass a b c d)

theorem weighted_cov (a b c d : ℝ) :
    mass a b c d * |spinCov a b c d| = 4*|det4 a b c d| / mass a b c d := by
  by_cases h : mass a b c d = 0
  · rw [h,zero_mul,div_zero]
  unfold spinCov
  rw [spin_covariance _ _ _ _ h,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_nonneg (show (0:ℝ) ≤ mass a b c d ^ 2 from sq_nonneg _)]
  field_simp
  ring

theorem weighted_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mass a b c d * |spinCov a b c d| ≤ mass a b c d := by
  rw [weighted_cov]
  have he : 0 ≤ mass a b c d := by unfold mass; positivity
  rcases he.eq_or_lt with hz | hp
  · rw [← hz,div_zero]
  rw [div_le_iff₀ hp,← sq]
  exact det_le ha hb hc hd

end
end FinalLayer
