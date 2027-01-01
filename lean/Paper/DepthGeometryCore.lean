import Paper.DepthGeometryBoundary
import Paper.DepthGeometryZero

/-!
# The fixed core and the integer cap for the disagreement test
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

/-- Delete `d` sites from every artificial side and leave physical sides intact. -/
def core (L d : ℕ) (V : Box) : Box :=
  ⟨fun b => if 0 < V.lo b then V.lo b + d else V.lo b,
   fun b => if V.hi b + 1 < L then V.hi b - d else V.hi b⟩

def ceilingCap (L : ℕ) (V : Box) : ℕ := ⌈cap L V⌉₊

/-- Extra tangential clearance needed only when all four sides are artificial. -/
def outerBuffer (L d ℓ j : ℕ) (V : Box) : ℕ :=
  if ∀ f : Face, f.artificial L V then j*ℓ-d else 0

theorem core_lo (L d : ℕ) (V : Box) (b : Bool) :
    V.lo b ≤ (core L d V).lo b ∧ (core L d V).lo b ≤ V.lo b + d := by
  simp only [core]
  split <;> omega

theorem core_hi (L d : ℕ) (V : Box) (b : Bool) :
    (core L d V).hi b ≤ V.hi b ∧ V.hi b ≤ (core L d V).hi b + d := by
  simp only [core]
  split <;> omega

theorem core_sub (L d : ℕ) (V : Box) : (core L d V).sites ⊆ V.sites := by
  apply Box.subset
  exact fun b => Icc_subset_Icc (core_lo L d V b).1 (core_hi L d V b).1


end

end Paper.DepthGeometry
