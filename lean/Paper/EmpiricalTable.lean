import Paper.EmpiricalCuts

/-!
# SM S10. The six cut rows of the table

The bulk claim holds for both parities of every side length at least 10.
The common last-row numbers hold for even side lengths (the sizes reported
in the study). Odd sizes can give different last-row values.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts

inductive Setting
  | d4w1 | d4w2 | d4w3 | d6w1 | d6w2 | d8w1

def depth : Setting → ℕ
  | .d4w1 | .d4w2 | .d4w3 => 4
  | .d6w1 | .d6w2 => 6
  | .d8w1 => 8

def window : Setting → ℕ
  | .d4w1 | .d6w1 | .d8w1 => 1
  | .d4w2 | .d6w2 => 2
  | .d4w3 => 3

def schedule : Setting → List Bool
  | .d4w1 | .d4w2 | .d4w3 => [true]
  | .d6w1 | .d6w2 => [false, true]
  | .d8w1 => [true, true]

/-- Reverse time in the horizontal even, horizontal odd, vertical even,
vertical odd circuit, stopping after the specified number of layers. -/
def reverseLayers (s : Setting) : List ℕ :=
  (schedule s).flatMap fun v => if v then [3,2,1,0] else [1,0]

theorem schedule_spec (s : Setting) :
    reverseLayers s = ((List.range (depth s)).map (fun i => i % 4)).reverse := by
  cases s <;> decide +kernel

/-- The four printed width columns. -/
structure Row where
  atSix : ℕ
  atEight : ℕ
  bulk : ℕ
  last : ℕ

def table : Setting → Row
  | .d4w1 => ⟨24,24,24,16⟩
  | .d4w2 => ⟨24,24,24,16⟩
  | .d4w3 => ⟨24,24,32,24⟩
  | .d6w1 => ⟨32,32,32,24⟩
  | .d6w2 => ⟨36,36,36,28⟩
  | .d8w1 => ⟨48,56,64,40⟩

/-- Number of active rows after one backwards vertical pair. -/
def firstRows (L r w : ℕ) : ℕ :=
  min L (2 * ((r + 1) / 2) + 2) - 2 * ((r - w - 1) / 2)

/-- The second pair extends two more rows at either end before clipping. -/
def secondRows (L r w : ℕ) : ℕ :=
  min L (2 * ((r + 1) / 2) + 4) - (2 * ((r - w - 1) / 2) - 2)

def count (L r : ℕ) (s : Setting) : ℕ :=
  let w := window s
  if depth s = 4 then 4 * firstRows L r w else
    if depth s = 6 then 4 * (r + 1 - (r - w) + firstRows L r w)
    else 4 * (firstRows L r w + secondRows L r w)

private theorem span_size {L r : ℕ} (hr : r < L) (w : ℕ) :
    (spanBefore L true ⟨r - w,r⟩).size = firstRows L r w := by
  rw [pair_span hr]
  simp only [Span.size, firstRows]
  omega

private theorem two_size {L r : ℕ} (hr : r < L) (w : ℕ) :
    (spanBefore L true (spanBefore L true ⟨r - w,r⟩)).size = secondRows L r w := by
  have h : (spanBefore L true ⟨r - w,r⟩).hi < L := by
    rw [pair_span hr]
    dsimp only
    omega
  rw [pair_span h, pair_span hr]
  simp only [Span.size, secondRows]
  omega

theorem width_count {L r : ℕ} (hL : 2 ≤ L) (hr : r < L) (s : Setting) :
    width L r (window s) (schedule s) = count L r s := by
  rw [width_eq hL hr]
  have hf (t : Span) : spanBefore L false t = t := rfl
  cases s <;>
    simp [count, schedule, depth, window, sumRows, hf, span_size hr, two_size hr] <;> rfl

/-- Only rows with a full window enter the central comparison. -/
noncomputable def central (L : ℕ) (s : Setting) : ℕ :=
  max (if window s ≤ L / 2 - 1 then width L (L / 2 - 1) (window s) (schedule s) else 0)
      (if window s ≤ L / 2 then width L (L / 2) (window s) (schedule s) else 0)

def bulkCount (L : ℕ) (s : Setting) : ℕ :=
  max (if window s ≤ L / 2 - 1 then count L (L / 2 - 1) s else 0)
      (if window s ≤ L / 2 then count L (L / 2) s else 0)

theorem central_count {L : ℕ} (hL : 2 ≤ L) (s : Setting) :
    central L s = bulkCount L s := by
  unfold central bulkCount
  rw [width_count hL (by omega : L / 2 - 1 < L), width_count hL (by omega : L / 2 < L)]

theorem central_small (s : Setting) :
    central 6 s = (table s).atSix ∧ central 8 s = (table s).atEight := by
  rw [central_count (by decide : 2 ≤ 6), central_count (by decide : 2 ≤ 8)]
  cases s <;> decide +kernel

theorem central_large {L : ℕ} (hL : 10 ≤ L) (s : Setting) :
    central L s = (table s).bulk := by
  rw [central_count (by omega : 2 ≤ L)]
  have hu : window s ≤ 3 := by cases s <;> decide
  rw [bulkCount, if_pos (by omega), if_pos (by omega)]
  cases s <;> simp [count, depth, window, firstRows, secondRows, table] <;> omega

theorem last_even {L : ℕ} (hL : 6 ≤ L) (he : L % 2 = 0) (s : Setting) :
    width L (L - 1) (window s) (schedule s) = (table s).last := by
  rw [width_count (by omega : 2 ≤ L) (by omega : L - 1 < L)]
  cases s <;> simp [count, depth, window, firstRows, secondRows, table] <;> omega

theorem table_spec {L : ℕ} (hL : 6 ≤ L) (he : L % 2 = 0) (s : Setting) :
    central L s =
      (if L = 6 then (table s).atSix else if L = 8 then (table s).atEight else (table s).bulk) ∧
    width L (L - 1) (window s) (schedule s) = (table s).last := by
  refine ⟨?_, last_even hL he s⟩
  split_ifs with h₆ h₈
  · subst L
    exact (central_small s).1
  · subst L
    exact (central_small s).2
  · exact central_large (by omega) s

/-- The edge column is not a parity-free formula for untested sizes. -/
theorem odd_last_row :
    width 11 10 (window .d4w1) (schedule .d4w1) = 12 ∧
      (table .d4w1).last = 16 := by
  rw [width_count (by decide : 2 ≤ 11) (by decide : 10 < 11)]
  decide +kernel

end Paper.Empirical.Cuts
