import Paper.BandAssembly
import Paper.BlockDeletion

/-! Choice of contraction parameters before selecting L, w and γ. -/
set_option autoImplicit false
namespace Paper.BandAssembly
open Finset Real
open FinalLayer hiding side
open Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
noncomputable section

/-- Use the slower of the two discounts. The loss comparison only needs
a uniform rate on block sizes in the finite interval from one to D². -/
theorem parameters {d : ℕ} {A B lam v : ℝ} (hd : 1 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ P : Parameters, P.D = side d ∧ P.A = A ∧ P.B = B ∧ P.lam = lam ∧
      P.v = v ∧ ∀ k : ℕ, 0 < k → k ≤ (side d)^2 → P.η ≤ lossRate k P.r := by
  let ξ := max v (exp (-lam/2))
  have hx : ξ < 1 := max_lt hv' (exp_lt_one_iff.mpr (by linarith))
  have hx0 : 0 < ξ := (exp_pos _).trans_le (le_max_right _ _)
  let r := (1+ξ)/2
  have hr : ξ < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  have hside := side_pos hd
  obtain ⟨η,hη,hη',hu⟩ := BlockDeletion.uniform_rate
    (pow_pos (show 0 < side d from hside) 2) (hx0.trans hr) hr'
  exact ⟨⟨side d,A,B,lam,v,ξ,η,r,hside,hA,hB,hlam,hv,le_max_left _ _,le_max_right _ _,
      hη,hη'.le,hr,hr'⟩,rfl,rfl,rfl,rfl,rfl,hu⟩

/-- Explicit choices of the physical window exponent and the discount
for each of the two types of unread blocks. -/
theorem square_parameters {d : ℕ} {A B : ℝ} (hd : 1 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ P : Parameters, P.D = side d ∧ P.A = A ∧ P.B = B ∧
      P.lam = 1/(4*(side d : ℝ)) ∧ P.v = exp (-(1:ℝ)/3) ∧
      ∀ k : ℕ, 0 < k → k ≤ (side d)^2 → P.η ≤ lossRate k P.r := by
  have hD : (0:ℝ) < side d := by exact_mod_cast (show 0 < side d from side_pos hd)
  exact parameters hd hA hB (by positivity) (exp_pos _).le
    (exp_lt_one_iff.mpr (by norm_num))

end
end Paper.BandAssembly
