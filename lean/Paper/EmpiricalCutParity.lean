import Paper.EmpiricalTable

/-! # Last-row widths for both parities of every side length at least six -/
set_option autoImplicit false
namespace Paper.Empirical.Cuts

def oddWidth : Setting → ℕ
  | .d4w1 => 12
  | .d4w2 => 20
  | .d4w3 => 20
  | .d6w1 => 20
  | .d6w2 => 32
  | .d8w1 => 32

theorem last_odd {L : ℕ} (hL : 6 ≤ L) (he : L % 2 = 1) (s : Setting) :
    width L (L - 1) (window s) (schedule s) = oddWidth s := by
  rw [width_count (by omega : 2 ≤ L) (by omega : L - 1 < L)]
  cases s <;> simp [count, depth, window, firstRows, secondRows, oddWidth] <;> omega

theorem last_iff_even {L : ℕ} (hL : 6 ≤ L) (s : Setting) :
    width L (L - 1) (window s) (schedule s) = (table s).last ↔ L % 2 = 0 := by
  refine ⟨fun h => ?_,fun he => last_even hL he s⟩
  by_contra hn
  rw [last_odd hL (by omega) s] at h
  cases s <;> contradiction

end Paper.Empirical.Cuts
