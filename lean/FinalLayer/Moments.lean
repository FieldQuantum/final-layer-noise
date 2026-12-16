import FinalLayer.Finite

/-! Conditional moment identities on a finite sample space. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

variable {Ω T : Type*} [Fintype Ω]

def known (F : Ω → T) (f : Ω → ℝ) : Prop :=
  ∀ x y, F x = F y → f x = f y

def given (p : Ω → ℝ) (F : Ω → T) (X M : Ω → ℝ) : Prop :=
  known F M ∧ ∀ f : Ω → ℝ, known F f → ∑ x, p x * ((X x - M x) * f x) = 0

theorem covariance_energy {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    {F G : Ω → T} (refines : ∀ x y, G x = G y → F x = F y)
    {X Y M N R C : Ω → ℝ} (hM : given p F X M) (hN : given p G X N)
    (hR : known F R) (hY : known G Y) (spin : ∀ x, Y x ^ 2 = 1)
    (hC : given p F (fun x => (X x - M x) * Y x) C) :
    (∑ x, p x * C x ^ 2) ≤
      (∑ x, p x * (N x - R x)^2) - ∑ x, p x * (M x - R x)^2 := by
  have hMC : known G (fun x => Y x * C x) := by
    intro x y h
    dsimp only
    rw [hY x y h, hC.1 x y (refines x y h)]
  have hMR : known F (fun x => M x - R x) := by
    intro x y h
    dsimp only
    rw [hM.1 x y h, hR x y h]
  have hNR : known G (fun x => M x - R x) := fun x y h => hMR x y (refines x y h)
  have hcross :
      (∑ x, p x * ((N x - M x)*(Y x * C x))) = ∑ x, p x * C x^2 := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    convert congrArg₂ (fun a b : ℝ => a-b) (hC.2 C hC.1) (hN.2 _ hMC) using 1
    · rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      ring
    · ring
  have hvar :
      (∑ x, p x * (N x - R x)^2) - ∑ x, p x * (M x - R x)^2 =
        ∑ x, p x * (N x - M x)^2 := by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib]
    convert congrArg₂ (fun a b : ℝ => 2*(a-b)) (hM.2 _ hMR) (hN.2 _ hNR) using 1
    · rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    · ring
  have hs : (∑ x, p x * ((N x - M x)*(Y x * C x))) +
      (∑ x, p x * ((N x - M x)*(Y x * C x))) ≤
      (∑ x, p x * C x ^ 2) + ∑ x, p x * (N x - M x)^2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [← mul_add, ← mul_add (p x) (C x ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    have hy : (Y x * C x)^2 = C x^2 := by rw [mul_pow, spin x, one_mul]
    nlinarith [sq_nonneg ((N x - M x) - Y x * C x)]
  rw [hcross] at hs
  rw [hvar]
  exact le_of_add_le_add_left hs

theorem second_moment {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (m : ℕ)
    (F : ℕ → Ω → T) (X : Ω → ℝ) (M Y C : ℕ → Ω → ℝ)
    (refines : ∀ i < m, ∀ x y, F (i+1) x = F (i+1) y → F i x = F i y)
    (means : ∀ i ≤ m, given p (F i) X (M i))
    (seen : ∀ i < m, known (F (i+1)) (Y i))
    (spin : ∀ i < m, ∀ x, Y i x ^ 2 = 1)
    (cov : ∀ i < m, given p (F i) (fun x => (X x - M i x) * Y i x) (C i))
    (h0 : ∀ x, |M 0 x| ≤ 1) (hm : ∀ x, |M m x| ≤ 1) :
    (∑ i ∈ range m, ∑ x, p x * C i x ^ 2) ≤
      2 * ∑ x, p x * |M m x - M 0 x| := by
  have hr : ∀ i ≤ m, known (F i) (M 0) := by
    intro i
    induction i with
    | zero => exact fun h => (means 0 h).1
    | succ i ih =>
      intro h x y hxy
      exact ih (by omega) x y (refines i h x y hxy)
  let energy := fun i : ℕ => ∑ x, p x * (M i x - M 0 x)^2
  have he : (∑ i ∈ range m, ∑ x, p x * C i x ^ 2) ≤
      ∑ i ∈ range m, (energy (i+1) - energy i) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact covariance_energy hp (refines i h) (means i h.le) (means (i+1) h)
      (hr i h.le) (seen i h) (spin i h) (cov i h)
  rw [sum_range_sub energy, show energy 0 = 0 by simp [energy], sub_zero] at he
  apply he.trans
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have h : |M m x - M 0 x| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hm x, h0 x])
  rw [mul_left_comm (2:ℝ), ← sq_abs]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  rw [sq]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end
end FinalLayer
