import Paper.EmpiricalCutParity

/-!
# arXiv S11. Changing the order of the two vertical matching layers

The numerical cut generator uses H0,H1,V0,V1. The drawing in Figure 1a
uses H0,H1,V1,V0 with the same zero-based upper-left origin. This file uses
the same active-row definition of a column cut to compare the two schedules.
-/
set_option autoImplicit false
namespace Paper.NewResources.FigureOrder
open Finset Paper.Empirical.Cuts
noncomputable section

/-- In the backward sweep, the even vertical matching now comes first. -/
def before (L : ℕ) (v : Bool) (A : Active) : Active :=
  if v then vertical L 1 (vertical L 0 A) else A

def rows (L : ℕ) (v : Bool) (s : Span) : Span :=
  if v then ⟨2*(s.lo/2)-1, min (L-1) (2*(s.hi/2)+2)⟩ else s

private theorem step {L : ℕ} {A : Active} {s : Span} (h : Profile L A s) (v : Bool) :
    Profile L (before L v A) (rows L v s) := by
  cases v
  · exact h
  have he : rows L true s = expand L 1 (expand L 0 s) := by
    have hs := h.upper
    simp only [rows,ite_true,expand]
    congr 1 <;> split_ifs <;> omega
  rw [he]
  exact (h.vertical_step (by decide : 0 < 2)).vertical_step (by decide : 1 < 2)

def sweep (L c : ℕ) (A : Active) : List Bool → ℕ
  | [] => 0
  | v::vs => (activeRows L c (before L v A)).card +
      sweep L c (afterPair L (before L v A)) vs

def countRows (L : ℕ) (s : Span) : List Bool → ℕ
  | [] => 0
  | v::vs => (rows L v s).size + countRows L (rows L v s) vs

private theorem peak {L : ℕ} {A : Active} {s : Span} (h : Profile L A s)
    (vs : List Bool) (c : ℕ) :
    sweep L c A vs ≤ countRows L s vs ∧ sweep L 0 A vs = countRows L s vs := by
  induction vs generalizing A s with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons v vs ih =>
    have h' := step h v
    have hc := card_le_card (rows_subset h' c)
    rw [Nat.card_Icc] at hc
    obtain ⟨hu,he⟩ := ih ((h'.horizontal_step 1).horizontal_step 0)
    refine ⟨Nat.add_le_add hc hu, ?_⟩
    rw [sweep,countRows,rows_first h',Nat.card_Icc,afterPair,he]
    rfl

def figureWidth (L r : ℕ) (s : Setting) : ℕ :=
  (range (L-1)).sup fun c => 4 * sweep L c (query L r (window s)) (schedule s)

theorem figure_width {L r : ℕ} (hl : 2 ≤ L) (hr : r < L) (s : Setting) :
    figureWidth L r s = 4 * countRows L ⟨r-window s,r⟩ (schedule s) := by
  have h := peak (query_profile hr (window s)) (schedule s)
  apply le_antisymm
  · apply Finset.sup_le
    exact fun c _ => Nat.mul_le_mul_left _ (h c).1
  · rw [← (h 0).2]
    exact le_sup (f := fun c => 4 * sweep L c (query L r (window s)) (schedule s))
      (mem_range.mpr (by omega : 0 < L-1))

/-- The swap of matching orders exchanges the last-row parity classes. -/
theorem last {L : ℕ} (h : 6 ≤ L) (s : Setting) :
    figureWidth L (L-1) s = if L % 2 = 0 then oddWidth s else (table s).last := by
  rw [figure_width (by omega) (by omega)]
  cases s <;> simp [countRows,rows,Span.size,schedule,window,oddWidth,table] <;>
    split <;> omega

theorem table_mismatch {L : ℕ} (h : 6 ≤ L) (s : Setting) :
    figureWidth L (L-1) s ≠ width L (L-1) (window s) (schedule s) := by
  rw [last h]
  split
  · rename_i he
    rw [last_even h he]
    cases s <;> decide
  · rw [last_odd h (by omega)]
    cases s <;> decide

def figureCentral (L : ℕ) (s : Setting) : ℕ :=
  max (if window s ≤ L/2-1 then figureWidth L (L/2-1) s else 0)
      (if window s ≤ L/2 then figureWidth L (L/2) s else 0)

/-- Central counts for the drawing on the two small sides and both sides just
before saturation. Entries are ordered by side 6, 8, 10 and 11. -/
theorem early_counts (s : Setting) :
    (figureCentral 6 s,figureCentral 8 s,figureCentral 10 s,figureCentral 11 s) =
      match s with
      | .d4w1 | .d4w2 => (20,24,24,24)
      | .d4w3 => (20,28,28,28)
      | .d6w1 => (28,32,32,32)
      | .d6w2 => (32,36,36,36)
      | .d8w1 => (44,56,60,60) := by
  have eq (L : ℕ) (hl : 2 ≤ L) :
      figureCentral L s =
        max (if window s ≤ L/2-1 then
          4 * countRows L ⟨L/2-1-window s,L/2-1⟩ (schedule s) else 0)
          (if window s ≤ L/2 then
          4 * countRows L ⟨L/2-window s,L/2⟩ (schedule s) else 0) := by
    rw [figureCentral,figure_width hl (by omega),figure_width hl (by omega)]
  rw [eq 6 (by decide),eq 8 (by decide),eq 10 (by decide),eq 11 (by decide)]
  cases s <;> decide +kernel

/-- Even if the last-row column is dropped, the cited central widths at
side ten depend on which vertical matching is applied first. -/
theorem central_ten :
    central 10 .d4w3 = 32 ∧ figureCentral 10 .d4w3 = 28 ∧
    central 10 .d8w1 = 64 ∧ figureCentral 10 .d8w1 = 60 := by
  have h : 10 ≤ (10:ℕ) := le_rfl
  rw [central_large h,central_large h]
  exact ⟨rfl,congrArg (fun z => z.2.2.1) (early_counts .d4w3),rfl,
    congrArg (fun z => z.2.2.1) (early_counts .d8w1)⟩

private theorem first {L r w : ℕ} (hr : r+5 ≤ L) (hw : w+2 ≤ r) :
    countRows L ⟨r-w,r⟩ [true] = 2*(r/2)+4 - 2*((r-w)/2) := by
  simp [countRows,rows,Span.size]
  omega

private theorem middle {L r w : ℕ} (hr : r+5 ≤ L) (hw : w+2 ≤ r) :
    countRows L ⟨r-w,r⟩ [false,true] = w+1 + (2*(r/2)+4 - 2*((r-w)/2)) := by
  rw [countRows,show rows L false ⟨r-w,r⟩ = ⟨r-w,r⟩ from rfl,first hr hw]
  simp [Span.size]
  omega

private theorem second {L r : ℕ} (hr : r+5 ≤ L) (hw : 5 ≤ r) :
    countRows L ⟨r-1,r⟩ [true,true] = 2*(2*(r/2)+4 - 2*((r-1)/2)) + 4 := by
  have h₀ : min (L-1) (2*(r/2)+2) = 2*(r/2)+2 := by omega
  simp [countRows,rows,Span.size,h₀]
  omega

/-- The two central peak widths agree for every side from twelve onward. -/
theorem central_eventually {L : ℕ} (h : 12 ≤ L) (s : Setting) :
    figureCentral L s = central L s := by
  have hw : window s ≤ 3 := by cases s <;> decide
  rw [central_large (by omega),figureCentral,if_pos (by omega),if_pos (by omega),
    figure_width (by omega) (by omega),figure_width (by omega) (by omega)]
  have h₀ : L/2-1+5 ≤ L := by omega
  have h₁ : L/2+5 ≤ L := by omega
  have h₂ : 5 ≤ L/2-1 := by omega
  have h₃ : 5 ≤ L/2 := by omega
  cases s <;> simp only [schedule,window,table]
  all_goals first
    | rw [first h₀ (by omega),first h₁ (by omega)]
    | rw [middle h₀ (by omega),middle h₁ (by omega)]
    | rw [second h₀ h₂,second h₁ h₃]
  all_goals omega

end
end Paper.NewResources.FigureOrder

namespace Paper.NewResources
open Finset Paper.Empirical.Cuts
noncomputable section

/-- The candidate set in the Exp3b script includes all full-window rows
above the last. Its tie-break does not affect the maximum width. -/
def interior (L : ℕ) (s : Setting) : ℕ :=
  (Icc (window s) (L-2)).sup fun r => width L r (window s) (schedule s)

private theorem interior_eq {L : ℕ} (hl : 2 ≤ L) (s : Setting) :
    interior L s = (Icc (window s) (L-2)).sup fun r => count L r s := by
  apply Finset.sup_congr rfl
  intro r hr
  have := (mem_Icc.mp hr).2
  exact width_count hl (by omega) s

private theorem count_le {L r : ℕ} (s : Setting) (hr : window s ≤ r) :
    count L r s ≤ (table s).bulk := by
  cases s <;> simp [window,count,depth,firstRows,secondRows,table] at hr ⊢ <;> omega

/-- For every L from ten onward the central comparison attains the maximum
over the full interior, for both parities of L. -/
theorem interior_large {L : ℕ} (h : 10 ≤ L) (s : Setting) :
    interior L s = central L s := by
  rw [interior_eq (by omega)]
  apply le_antisymm
  · rw [central_large h]
    exact Finset.sup_le fun r hr => count_le s (mem_Icc.mp hr).1
  · have hw : window s ≤ 3 := by cases s <;> decide
    rw [central_count (by omega),bulkCount,if_pos (by omega),if_pos (by omega)]
    exact max_le (le_sup (f := fun r => count L r s) (mem_Icc.mpr ⟨by omega,by omega⟩))
      (le_sup (f := fun r => count L r s) (mem_Icc.mpr ⟨by omega,by omega⟩))

/-- The two smaller columns agree with the all-interior sweep except at
side eight, depth four, width three. -/
theorem interior_small (s : Setting) :
    interior 6 s = central 6 s ∧
    interior 8 s = (match s with | .d4w3 => 32 | _ => central 8 s) := by
  rw [interior_eq (by decide : 2 ≤ 6),interior_eq (by decide : 2 ≤ 8),
    central_count (by decide : 2 ≤ 6),central_count (by decide : 2 ≤ 8)]
  cases s <;> decide +kernel

/-- The two central rows are 3 and 4. The script can also choose row 5. -/
theorem row_five :
    central 8 .d4w3 = 24 ∧ width 8 5 3 [true] = 32 ∧ interior 8 .d4w3 = 32 := by
  have h : width 8 5 3 [true] = count 8 5 .d4w3 :=
    width_count (by decide : 2 ≤ 8) (by decide : 5 < 8) .d4w3
  exact ⟨(central_small .d4w3).2, h.trans (by decide), (interior_small .d4w3).2⟩

end
end Paper.NewResources
