import FinalLayer.Moments
import FinalLayer.Decay
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Binary revelation and the implication S4 → S40. The conditional means
are specified using the defining test-function identity. This deals with
arbitrary finite outcome laws, including null conditioning records. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

open MeasureTheory

variable {Ω T : Type*}

/-- Refine each record by exactly the newly revealed sign. -/
def Reveals (F G : Ω → T) (Y : Ω → ℝ) : Prop :=
  (∀ x, Y x = 1 ∨ Y x = -1) ∧
    ∀ x y, G x = G y ↔ F x = F y ∧ Y x = Y y

/-- Every bounded test on an extended record has a pointwise affine
representation. Unattained branches can be assigned the value zero. -/
theorem binary_test {F G : Ω → T} {Y f : Ω → ℝ}
    (hr : Reveals F G Y) (hf : known G f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ a b : Ω → ℝ, known F a ∧ known F b ∧ (∀ x, |b x| ≤ 1) ∧
      ∀ x, f x = a x + Y x * b x := by
  classical
  let cell := fun (t : T) (s : ℝ) (x : Ω) => F x = t ∧ Y x = s
  let val := fun (t : T) (s : ℝ) =>
    if h : ∃ u, cell t s u then f (Classical.choose h) else 0
  have huv : ∀ x, val (F x) (Y x) = f x := by
    intro x
    have h : ∃ u, cell (F x) (Y x) u := ⟨x, rfl, rfl⟩
    simp only [val, dif_pos h]
    exact hf _ x ((hr.2 _ x).mpr (Classical.choose_spec h))
  have hval : ∀ t s, |val t s| ≤ 1 := by
    intro t s
    unfold val
    split
    · exact hb _
    · norm_num
  refine ⟨fun x => (val (F x) 1 + val (F x) (-1))/2,
    fun x => (val (F x) 1 - val (F x) (-1))/2, ?_, ?_, ?_, ?_⟩
  · intro x y h; simp only [h]
  · intro x y h; simp only [h]
  · intro x
    obtain ⟨hp,hp'⟩ := abs_le.mp (hval (F x) 1)
    obtain ⟨hn,hn'⟩ := abs_le.mp (hval (F x) (-1))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x
    have h := huv x
    rcases hr.1 x with hx | hx <;> rw [hx] at h ⊢ <;> linarith

def orientation (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem orientation_abs (x : ℝ) : x * orientation x = |x| ∧ |orientation x| = 1 := by
  by_cases h : x < 0
  · simp [orientation, h, abs_of_neg h]
  · simp [orientation, h, abs_of_nonneg (not_lt.mp h)]

variable [Fintype Ω]

theorem reveal_duality {p X Y M N C : Ω → ℝ} {F G : Ω → T}
    (hr : Reveals F G Y) (hM : given p F X M) (hN : given p G X N)
    (hC : given p F (fun x => (X x - M x)*Y x) C)
    {a b : Ω → ℝ} (ha : known F a) (hb : known F b) :
    (∑ x, p x * ((N x - M x)*(a x + Y x * b x))) =
      ∑ x, p x * (C x * b x) := by
  have htest : known G (fun x => a x + Y x * b x) := by
    intro x y h
    obtain ⟨hu, hv⟩ := (hr.2 x y).mp h
    simp only [ha x y hu, hb x y hu, hv]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hz := congrArg₂ (fun x y : ℝ => x+y) (hM.2 a ha) (hC.2 b hb)
  convert congrArg₂ (fun x y : ℝ => x-y) hz (hN.2 _ htest) using 1
  · dsimp only
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  · ring

/-- S2, summed against the law of the old record. -/
theorem reveal_l1 {p X Y M N C : Ω → ℝ} {F G : Ω → T}
    (hp : ∀ x, 0 ≤ p x)
    (hr : Reveals F G Y) (hM : given p F X M) (hN : given p G X N)
    (hC : given p F (fun x => (X x - M x)*Y x) C) :
    (∑ x, p x * |N x - M x|) = ∑ x, p x * |C x| := by
  have test_bound : ∀ u v : ℝ, |v| ≤ 1 → u*v ≤ |u| := by
    intro u v h
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  apply le_antisymm
  · let f := fun x => orientation (N x - M x)
    have hf : known G f := by
      intro x y h
      simp only [f, hN.1 x y h, hM.1 x y ((hr.2 x y).mp h).1]
    obtain ⟨a,b,ha,hb,hb',hf'⟩ := binary_test hr hf (fun _ => (orientation_abs _).2.le)
    have he := reveal_duality hr hM hN hC ha hb
    have ht : ∀ x, (N x-M x)*(a x + Y x*b x) = |N x-M x| := by
      intro x
      rw [← hf']
      exact (orientation_abs _).1
    simp_rw [ht] at he
    rw [he]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (test_bound _ _ (hb' x)) (hp x)
  · let b := fun x => orientation (C x)
    have hb : known F b := fun x y h => congrArg orientation (hC.1 x y h)
    have he := reveal_duality hr hM hN hC (a := fun _ => 0) (fun _ _ _ => rfl) hb
    have hc : ∀ x, C x * b x = |C x| := fun x => (orientation_abs _).1
    simp_rw [hc, zero_add] at he
    rw [← he]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hp x)
    apply test_bound
    rw [abs_mul, show |b x| = 1 from (orientation_abs _).2]
    rcases hr.1 x with h | h <;> norm_num [h]

/-- A finite revelation sequence. Every record may have a different
partition of Ω. A common codomain T can encode histories by padding. -/
structure History (p : Ω → ℝ) (X : Ω → ℝ) (F : ℕ → Ω → T)
    (M Y C : ℕ → Ω → ℝ) (m : ℕ) : Prop where
  weights : ∀ x, 0 ≤ p x
  reveals : ∀ j < m, Reveals (F j) (F (j+1)) (Y j)
  means : ∀ j ≤ m, given p (F j) X (M j)
  cov : ∀ j < m, given p (F j) (fun x => (X x-M j x)*Y j x) (C j)

/-- S3 by the exact absolute-increment identity at each step. -/
theorem reveal_sequence {p X : Ω → ℝ} {F : ℕ → Ω → T}
    {M Y C : ℕ → Ω → ℝ} {m : ℕ} (H : History p X F M Y C m) :
    (∑ x, p x * |M m x - M 0 x|) ≤
      ∑ j ∈ range m, ∑ x, p x * |C j x| := by
  have h : ∀ j ∈ range m, (∑ x, p x*|M (j+1) x - M j x|) = ∑ x, p x*|C j x| := by
    intro j hj
    have t := mem_range.mp hj
    exact reveal_l1 H.weights (H.reveals j t) (H.means j t.le) (H.means _ t) (H.cov j t)
  rw [← sum_congr rfl h, sum_comm]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (H.weights x)
  have ht := abs_sum_le_sum_abs (fun i => M (i+1) x - M i x) (range m)
  rw [sum_range_sub (fun i => M i x)] at ht
  exact ht

/-- Conversion of block distance and number of sites to the two exponents
in S40. D is an upper bound on the physical side of one block. -/
theorem distance_scale {c D C : ℝ} {w n N s R : ℕ}
    (hc : 0 < c) (_hD : 0 < D) (hC : 0 ≤ C)
    (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ)^2 ≤ n) (hr : w/D-1 ≤ R) :
    C*((N:ℝ)^2 * exp (-c*R) + exp (-c*s)) ≤
      C*exp c * n * (exp (-(c/D)*w) + exp (-c*s)) := by
  have he : exp (-c*R) ≤ exp c * exp (-(c/D)*w) := by
    rw [← exp_add, exp_le_exp]
    have hx := mul_le_mul_of_nonneg_left hr hc.le
    rw [mul_sub, mul_one, ← mul_div_assoc] at hx
    rw [neg_mul, neg_mul, div_mul_eq_mul_div]
    linarith
  have h₁ := mul_le_mul hN he (exp_pos _).le (by positivity)
  have h₂ : 1 ≤ exp c * n := one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr hc.le) hn
  have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos (-c*s)).le
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁
    (show exp (-c*s) ≤ exp c*n*exp (-c*s) by linarith)) hC)
  exact le_of_eq (by ring)

/-- S40. No pointwise-in-circuit assumption on the covariance is used.
The pair hypothesis is the averaged estimate S4 for the actual records. -/
theorem whole_of_pairs {U : Type*} [MeasurableSpace U] {ν : Measure U}
    {p X : U → Ω → ℝ} {F : ℕ → Ω → T}
    {M Y C : U → ℕ → Ω → ℝ} {m w n N s : ℕ} {R : ℕ → ℕ} {c D B : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hB : 0 ≤ B)
    (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ)^2 ≤ n) (hm : m ≤ n)
    (hr : ∀ j < m, w/D-1 ≤ R j)
    (H : ∀ u, History (p u) (X u) F (M u) (Y u) (C u) m)
    (hint : Integrable (fun u => ∑ x, p u x * |M u m x - M u 0 x|) ν)
    (hcov : ∀ j < m, Integrable (fun u => ∑ x, p u x * |C u j x|) ν)
    (pair : ∀ j < m, (∫ u, ∑ x, p u x * |C u j x| ∂ν) ≤
      B*((N:ℝ)^2 * exp (-c*R j) + exp (-c*s))) :
    (∫ u, ∑ x, p u x * |M u m x - M u 0 x| ∂ν) ≤
      B*exp c * (n:ℝ)^2 * (exp (-(c/D)*w) + exp (-c*s)) := by
  let f := fun j u => ∑ x, p u x * |C u j x|
  have hf : ∀ j ∈ range m, Integrable (f j) ν := fun j hj => hcov j (mem_range.mp hj)
  have hv := integral_mono hint (integrable_finset_sum _ hf) (fun u => reveal_sequence (H u))
  rw [integral_finset_sum _ hf] at hv
  have hs := sum_le_sum (s := range m) (fun j hj =>
    (pair j (mem_range.mp hj)).trans (distance_scale hc hD hB hn hN (hr j (mem_range.mp hj))))
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  apply (hv.trans hs).trans
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_right hmn (by positivity)).trans
  exact le_of_eq (by ring)

end
end FinalLayer
