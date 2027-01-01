import Paper.ShellTransferWeights
import Paper.DepthCountShape

/-!
# Exact shape series at the shell activity

This gives the value of the shape series in closed form and connects
the numerical comparison to the rate used in the finite-grid estimates.
The index n is shifted so that the first size is j = n + 1.
-/
set_option autoImplicit false

namespace Paper.ShellTransfer
open Real
noncomputable section

variable {x y : ℝ}

def ratio (x : ℝ) := 64 * √(weight x)

theorem ratio_eq (x : ℝ) : ratio x = DepthCount.y₀ x := by
  rw [ratio,weight_eq]
  rfl

def shapeTerm (y : ℝ) (n : ℕ) : ℝ := (2*((n : ℝ)+1)+1)^2 * y^(n+1)

theorem exact_shape (hy : 0 ≤ y) (h1 : y < 1) :
    HasSum (shapeTerm y) (y * (9 - 2*y + y^2)/(1-y)^3) := by
  have hr : ‖y‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hy]
  have h₂ := (DepthCount.square_series hy h1).mul_left 4
  have h₁ := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left (4*y)
  have h₀ := (hasSum_geometric_of_lt_one hy h1).mul_left y
  convert (h₂.add h₁).add h₀ using 1
  · funext n
    rw [shapeTerm,Nat.choose_one_right,pow_succ]
    push_cast
    ring
  · have hn : 1-y ≠ 0 := (sub_pos.mpr h1).ne'
    norm_num
    field_simp
    ring

theorem shell_shape_series (hx : 1 ≤ x) :
    64 * weight x < 1/2 ∧ ratio x < 0.000284 ∧
    HasSum (shapeTerm (ratio x)) (ratio x * (9 - 2*ratio x + ratio x^2)/(1-ratio x)^3) ∧
    (∑' n : ℕ, shapeTerm (ratio x) n) ≤
      9 * (∑' n : ℕ, ((n:ℝ)+1)^2 * ratio x^(n+1)) ∧
    9 * (∑' n : ℕ, ((n:ℝ)+1)^2 * ratio x^(n+1)) =
      9 * ratio x * (1 + ratio x) / (1 - ratio x)^3 ∧
    9 * ratio x * (1 + ratio x) / (1 - ratio x)^3 < 0.003 ∧ 0.003 < beta x := by
  have hw : weight x = DepthCount.z₀ x := weight_eq x
  rw [ratio_eq,beta_eq hx,hw]
  obtain ⟨hz,hy,_⟩ := DepthCount.activity_bounds hx
  obtain ⟨hs,hm,hb⟩ := DepthCount.small_series hx
  have h₀ : 0 ≤ DepthCount.y₀ x := by unfold DepthCount.y₀; positivity
  have h₁ : DepthCount.y₀ x < 1 := hy.trans (by norm_num)
  rw [(DepthCount.square_series h₀ h₁).tsum_eq]
  refine ⟨hz,hy.trans_eq (by norm_num),exact_shape h₀ h₁,hs.trans_eq (by ring),by ring,
    hm.trans_eq (by norm_num),?_⟩
  exact lt_of_eq_of_lt (by norm_num) hb

end
end Paper.ShellTransfer
