import Paper.DepthGeometryIntegral
import Paper.DepthGeometryPass

/-!
# The last eligible scaled row and the decreasing endpoint weight
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

open Paper.DepthNumbers Paper.ShellJoint.Stopping

def lowerEndpoint (x : ℝ) (b : Band) :=
  if (table b).a = 10000 then 10000 else ((table b).a : ℝ)*x^2

private theorem bridge {r z : ℝ} (b c : Band) (h : ((table b).a : ℝ) ≤ z)
    (h' : z < r) (n : ℚ) (he : (n:ℝ) = r)
    (hp : ∀ d, (table d).a < n → (table d).a ≤ (table c).a) :
    (table b).a ≤ (table c).a := by
  apply hp
  have hh : ((table b).a : ℝ) < n := by rw [he]; exact h.trans_lt h'
  exact_mod_cast hh

theorem band_max {z : ℝ} (b : Band) (h : ((table b).a:ℝ) ≤ z) :
    (table b).a ≤ (table (bandAt z)).a := by
  unfold bandAt
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact bridge b .b1 h h1 18000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b2 h h2 30000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b3 h h3 50000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b4 h h4 100000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b5 h h5 250000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b6 h h6 1000000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b7 h h7 4000000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b8 h h8 20000000 (by norm_num) (by intro d; cases d <;> decide)
  · exact bridge b .b9 h h9 100000000 (by norm_num) (by intro d; cases d <;> decide)
  · cases b <;> decide

theorem band_lower (z : ℝ) :
    (table (bandAt z)).a = 10000 ∨ ((table (bandAt z)).a:ℝ) ≤ z := by
  unfold bandAt
  split_ifs <;> norm_num [table] <;> linarith


private theorem minimum_a (b : Band) : 10000 ≤ (table b).a := by
  cases b <;> decide

theorem band_price_order (b c : Band) (h : (table b).a ≤ (table c).a) :
    (table b).p ≤ (table c).p := by
  revert h
  cases b <;> cases c <;> decide +kernel

theorem band_even (b : Band) : (table b).τ % 2 = 0 := by
  cases b <;> decide

/-- At a breakpoint the upper row is already eligible. Only the first
printed lower endpoint is left unscaled. -/
theorem scaled_last_row {x F : ℝ} (hx : 1 ≤ x) (hF : 10000 ≤ F) :
    lowerEndpoint x (bandAt (F/x^2)) ≤ F ∧
    ∀ b, lowerEndpoint x b ≤ F → (table b).a ≤ (rowAt x F).a := by
  have hpos : 0 < x := by linarith
  constructor
  · unfold lowerEndpoint
    split
    · exact hF
    · next hh => exact (le_div_iff₀ (by positivity)).mp ((band_lower _).resolve_left hh)
  · intro b hb
    unfold lowerEndpoint at hb
    split at hb
    · next hh => rw [hh]; exact minimum_a _
    · exact band_max b ((le_div_iff₀ (by positivity)).mpr hb)

theorem row_price_mono (x : ℝ) : Monotone (fun t => ((rowAt x t).p:ℝ)) := by
  intro s t hst
  have hs : (rowAt x s).a ≤ (rowAt x t).a := by
    rcases band_lower (s/x^2) with h|h
    · unfold rowAt
      rw [h]
      exact minimum_a _
    · exact band_max _ (h.trans (div_le_div_of_nonneg_right hst (sq_nonneg x)))
  change ((rowAt x s).p:ℝ) ≤ (rowAt x t).p
  exact_mod_cast band_price_order _ _ hs

theorem test_weight_strictAnti (x : ℝ) :
    StrictAntiOn (fun t => 1/(((rowAt x t).p:ℝ)*t)) (Set.Ioi 0) := by
  intro s hs t _ hst
  have h : 0 < ((rowAt x s).p:ℝ) := price_pos _
  apply one_div_lt_one_div_of_lt (mul_pos h hs)
  exact (mul_lt_mul_of_pos_left hst h).trans_le
    (mul_le_mul_of_nonneg_right (row_price_mono x hst.le) (le_trans (le_of_lt hs) hst.le))

end

end Paper.DepthGeometry
