import Paper.DepthProofReproduction

/-!
# Separate rounding of the three displayed columns of S11

The starting values are the prescribed 19-place pressure ceilings,
then the six phases and all ten margins use exact rational arithmetic.
-/
set_option autoImplicit false
namespace Paper.DepthProof.Precision
open Paper.DepthNumbers
noncomputable section

theorem displayed_columns (b : Band) :
    let r := DepthNumbers.table b
    let Y := baseline r.τ
    let C := wire r.τ
    let H := margin r Y
    (⌈Y⌉:ℚ) = r.Y ∧ (⌈1000*C⌉:ℚ)/1000 = r.C ∧
      (⌊1000*H⌋:ℚ)/1000 = r.Δ := by
  cases b <;> decide +kernel

theorem displayed_empty : ⌈baseline 486⌉ = 1977 := by decide +kernel

end
end Paper.DepthProof.Precision
