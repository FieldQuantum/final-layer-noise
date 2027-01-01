import Paper.BandChainRecords
import Paper.SquareFarProduct

/-!
# Testing a conditional prediction when the mask is unobserved

A signed test of the prediction can be expanded linearly in the output
law. At a fixed mask the test can be averaged over the independent filler
bits, and then reads only the retained part of its original record.
-/

set_option autoImplicit false
namespace Paper.RouteConditional.Hidden
open Finset FinalLayer Paper.Sampler Paper.BandChain Paper.SquareFar
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {p q f : (V → Bool) → ℝ} {A : Finset V}

/-- Conditional spin difference from a fixed predictor q. -/
def deviation (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (q : (V → Bool) → ℝ) :=
  ∑ x, p x * |condSpinOn p A i x - q x|

def test (p : (V → Bool) → ℝ) (i : V) (q f : (V → Bool) → ℝ) :=
  ∑ x, p x * ((signBit (x i) - q x) * f x)

theorem test_eq (hp : ∀ x, 0 ≤ p x) (i : V) (q : (V → Bool) → ℝ) (hf : Reads A f) :
    test p i q f = ∑ x, p x * ((condSpinOn p A i x - q x) * f x) := by
  have hm : given p (maskView A) (fun x => signBit (x i)) (condSpinOn p A i) := by
    simpa using (revelation_history hp A i []).means 0 le_rfl
  have ht := hm.2 f (fun x y h => hf ((maskView_eq_iff A x y).mp h.symm))
  rw [test,← sub_eq_zero,← sum_sub_distrib,← ht]
  exact sum_congr rfl fun x _ => by ring

theorem test_le (hp : ∀ x, 0 ≤ p x) (i : V) (q : (V → Bool) → ℝ)
    (hf : Reads A f) (hb : ∀ x, |f x| ≤ 1) : test p i q f ≤ deviation p A i q := by
  rw [test_eq hp i q hf]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem test_witness (hp : ∀ x, 0 ≤ p x) (i : V) (hq : Reads A q) :
    ∃ f, Reads A f ∧ (∀ x, |f x| ≤ 1) ∧ deviation p A i q = test p i q f := by
  let f x := orientation (condSpinOn p A i x - q x)
  have hf : Reads A f := by
    intro x y h
    unfold f
    rw [condSpinOn_congr h,hq h]
  refine ⟨f,hf,fun x => (orientation_abs _).2.le,?_⟩
  rw [test_eq hp i q hf]
  exact sum_congr rfl fun x _ => congrArg (p x * ·) (orientation_abs _).1.symm

/-- Conditional on the mask, a replacement is a fair bit and a retained
site is copied exactly. -/
def localFill (S : Finset V) (x : V → Bool) (v : V) (b : Bool) : ℝ :=
  if v ∈ S then bit (1/2) b else if x v = b then 1 else 0

def kernel (S : Finset V) (x y : V → Bool) := ∏ v, localFill S x v (y v)

omit [Fintype V] in
theorem local_sum (S : Finset V) (x : V → Bool) (v : V) : ∑ b, localFill S x v b = 1 := by
  by_cases h : v ∈ S <;> simp [localFill,h,bit]

theorem stochastic (S : Finset V) : Stochastic (kernel S) := by
  constructor
  · intro x y
    refine prod_nonneg fun v _ => ?_
    unfold localFill bit
    split_ifs <;> norm_num
  · intro x
    unfold kernel
    rw [← Fintype.prod_sum (localFill S x)]
    simp only [local_sum,prod_const_one]

theorem fixed_push (p : (V → Bool) → ℝ) (S : Finset V) :
    push p (kernel S) = push (marginalDist p (univ \ S))
      (ChannelsConcrete.fillKernel (1/2) S) := by
  funext y
  rw [ChannelsConcrete.push_marginalDist_fillKernel,retained,sum_mul,push]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc]
  apply congrArg (p x * ·)
  unfold kernel localFill
  rw [← prod_sdiff (subset_univ S)]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun v hv => if_neg (mem_sdiff.mp hv).2)
    (prod_congr rfl fun v hv => if_pos hv)

def averageTest (S : Finset V) (f : (V → Bool) → ℝ) (x : V → Bool) :=
  ∑ y, kernel S x y * f y

theorem average_bounded (S : Finset V) (hb : ∀ y, |f y| ≤ 1) (x : V → Bool) :
    |averageTest S f x| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ ((stochastic S).2 x).le
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul,abs_of_nonneg ((stochastic S).1 x y)]
  exact mul_le_of_le_one_right ((stochastic S).1 x y) (hb y)

theorem average_reads (S : Finset V) (hf : Reads A f) :
    Reads ((univ \ S) ∩ A) (averageTest S f) := by
  intro x y h
  unfold averageTest
  rw [← records_marginal _ A hf, ← records_marginal _ A hf]
  apply congrArg (records A)
  funext z
  have hm (t : V → Bool) : marginalOn (kernel S t) A z =
      ∏ v : ↥A, localFill S t v.val (z v.val) := by
    have ha : agreeOn A z (pad A (Sampler.restrict A z)) :=
      fun v hv => by simp [pad,hv,Sampler.restrict]
    rw [marginalOn_congr ha]
    exact marginal_product (localFill S t) (local_sum S t) A (Sampler.restrict A z)
  rw [hm,hm]
  apply congrArg (· * f z)
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : v.val ∈ S
  · simp [localFill,hv]
  · simp only [localFill,hv,if_false,h v.val (mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,v.property⟩)]

/-- If the output at i and every coordinate read by the predictor are
intact, only the test sees random filler bits. -/
theorem test_pull {S B : Finset V} {i : V} (h : Disjoint (insert i B) S)
    (p f : (V → Bool) → ℝ) (hq : Reads B q) :
    test (push p (kernel S)) i q f = test p i q (averageTest S f) := by
  unfold test push averageTest
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hz : kernel S x y = 0
  · simp [hz]
  have ha : agreeOn (insert i B) x y := by
    intro v hv
    have hn : v ∉ S := disjoint_left.mp h hv
    by_contra he
    apply hz
    exact prod_eq_zero (mem_univ v) (by simp [localFill,hn,Ne.symm he])
  have hb : agreeOn B x y := fun v hv => ha v (mem_insert_of_mem hv)
  rw [ha i (mem_insert_self _ _), ← hq hb]
  ring

end
end Paper.RouteConditional.Hidden
