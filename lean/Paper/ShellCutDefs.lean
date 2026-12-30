import Paper.SwapScheduleConcrete
import Mathlib.Data.Nat.Dist

/-!
S11. Input labels retained after imposing the shell record on a Pauli
trajectory. A single allowed output support witnesses all its required
hits, even if the descendants have merged by the time they reach the cut.
-/
set_option autoImplicit false
namespace Paper.ShellCut
open Finset FinalLayer Paper.SwapScheduleConcrete
open scoped Classical
noncomputable section

/-- The input swap set H contains a possible descendant of every non-idle
site of the same allowed output support X. -/
def Good (d : ℕ) (J : Labels) (allowed : Labels → Prop) (H : Labels) : Prop :=
  ∃ X, allowed X ∧ ∀ x ∈ X \ J, ∃ y ∈ H, ∀ b,
    Nat.dist (coord b x) (coord b y) ≤ d / 2 + 1

/-- The list es runs backwards from the measured outputs to the cut. The
initial distribution is supported on subsets of Astar outside the idle J. -/
def mass (d : ℕ) (V Astar J : Labels) (es : List Edge) (allowed : Labels → Prop) : ℝ :=
  ∑ H ∈ V.powerset.filter (Good d J allowed), flowList V es (seedPts V (Astar \ J)) H

theorem mass_nonneg (d : ℕ) (V Astar J : Labels) (es : List Edge) (allowed : Labels → Prop) :
    0 ≤ mass d V Astar J es allowed := by
  exact sum_nonneg fun H hH => flowList_nonneg es (fun S _ =>
    seedPts_nonneg V (Astar \ J) S) H (mem_filter.mp hH).1

end
end Paper.ShellCut
