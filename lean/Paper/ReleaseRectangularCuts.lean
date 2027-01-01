import Paper.EmpiricalParity

/-!
# SM S11, column cuts on the two rectangular strips

The open strip has H physical rows and C columns. The query includes all
previous window rows and a prefix of the target row. This is the geometric
cut model with the numerical order H0, H1, V0, V1. No timing or operation
count follows from the number of binary legs alone.
-/
set_option autoImplicit false
namespace Paper.ReleaseRectangular
open Finset Paper.Empirical.Cuts
open scoped Classical
noncomputable section

variable {H C r w : ℕ} {A : Active} {s : Span}

/-- Each horizontal pair contributes one crossing opportunity per active row.
The vertical and horizontal matchings use different interval lengths. -/
def rows (H C c : ℕ) (A : Active) : Finset ℕ :=
  (range H).filter fun i => atCut C c A i c ∨ atCut C c A i (c+1)

def count (H C c : ℕ) (A : Active) : List Bool → ℕ
  | [] => 0
  | v :: vs => (rows H C c (beforePair H v A)).card +
      count H C c (afterPair C (beforePair H v A)) vs

def peak (H C r w : ℕ) (vs : List Bool) : ℕ :=
  (range (C-1)).sup fun c => 4 * count H C c (query C r w) vs

private theorem horizontal_profile (h : Profile H A s) (C p : ℕ) :
    Profile H (horizontal C p A) s := by
  refine ⟨h.valid, h.upper, ?_, fun i hi => Or.inl (h.first i hi)⟩
  rintro i j (ha | ⟨k,_,ha⟩)
  · exact h.covers i j ha
  · exact h.covers i k ha

private theorem row_profile (h : Profile H A s) (C c : ℕ) :
    Profile H (atCut C c A) s := by
  unfold atCut
  split
  · exact horizontal_profile h _ _
  · exact h

theorem rows_sub (h : Profile H A s) (C c : ℕ) :
    rows H C c A ⊆ Icc s.lo s.hi := by
  intro i hi
  rw [mem_Icc]
  rcases (mem_filter.mp hi).2 with ha | ha
  · exact (row_profile h C c).covers _ _ ha
  · exact (row_profile h C c).covers _ _ ha

theorem rows_zero (h : Profile H A s) (C : ℕ) :
    rows H C 0 A = Icc s.lo s.hi := by
  refine Subset.antisymm (rows_sub h _ _) ?_
  intro i hi
  rw [mem_Icc] at hi
  exact mem_filter.mpr ⟨mem_range.mpr (hi.2.trans_lt h.upper),
    Or.inl ((row_profile h C 0).first _ hi)⟩

/-- Column zero realizes the maximum for the same reason on rectangles
as on squares. The bound holds for any sequence of paired layers. -/
theorem counts (h : Profile H A s) (C : ℕ) (vs : List Bool) :
    (∀ c, count H C c A vs ≤ sumRows H s vs) ∧ count H C 0 A vs = sumRows H s vs := by
  induction vs generalizing A s with
  | nil => exact ⟨fun _ => le_rfl, rfl⟩
  | cons v vs ih =>
    have b := h.before v
    have next : Profile H (afterPair C (beforePair H v A)) (spanBefore H v s) :=
      horizontal_profile (horizontal_profile b C 1) C 0
    obtain ⟨hu,he⟩ := ih next
    constructor
    · intro c
      have hl := card_le_card (rows_sub b C c)
      rw [Nat.card_Icc] at hl
      exact Nat.add_le_add hl (hu c)
    · rw [count, sumRows, rows_zero b C, Nat.card_Icc, he]
      rfl

/-- The reduction to a row interval removes the number of columns entirely. -/
theorem peak_eq (hC : 2 ≤ C) (hr : r < H) (w : ℕ) (vs : List Bool) :
    peak H C r w vs = 4 * sumRows H ⟨r-w,r⟩ vs := by
  have hp : Profile H (query C r w) ⟨r-w,r⟩ := by
    refine ⟨Nat.sub_le _ _, hr, ?_, ?_⟩
    · intro i j h
      simp only [query, Span.has] at *
      omega
    · intro i h
      simp only [query, Span.has] at *
      omega
  obtain ⟨hu,he⟩ := counts hp C vs
  refine le_antisymm (Finset.sup_le fun c _ => Nat.mul_le_mul_left 4 (hu c)) ?_
  rw [← he]
  exact le_sup (f := fun c => 4 * count H C c (query C r w) vs)
    (mem_range.mpr (by omega : 0 < C-1))

theorem square (hC : 2 ≤ C) (hH : 2 ≤ H) (hr : r < H) (w : ℕ) (vs : List Bool) :
    peak H C r w vs = width H r w vs :=
  (peak_eq hC hr w vs).trans (width_eq hH hr w vs).symm

/-- An odd first row only needs three rows up to and including the last
row. The exact endpoint formula for the two matching layers saves one row. -/
theorem paired (hw : w+1 ≤ r) (hr : r+3 ≤ H) (ho : r % 2 = 1) :
    (spanBefore H true ⟨r-w,r⟩).size + (spanBefore H true ⟨r+1-w,r+1⟩).size =
      2*(w+4) := by
  rw [pair_span (s := ⟨r-w,r⟩) (by dsimp; omega),
      pair_span (s := ⟨r+1-w,r+1⟩) (by dsimp; omega)]
  simp only [Span.size]
  omega

/-- The same two rows work for both depths, including H = 24 and w = 20.
The first equality concerns depth four, the second depth six. -/
theorem parity (hC : 2 ≤ C) (hw : w+1 ≤ r) (hr : r+3 ≤ H) (ho : r % 2 = 1) :
    peak H C r w [true] + peak H C (r+1) w [true] = 2*(16+4*w) ∧
    peak H C r w [false,true] + peak H C (r+1) w [false,true] = 2*(20+8*w) := by
  have hf (t : Span) : spanBefore H false t = t := rfl
  have h := paired hw hr ho
  simp only [peak_eq hC (show r < H by omega),peak_eq hC (show r+1 < H by omega),
    sumRows, hf, add_zero]
  simp only [Span.size] at h ⊢
  omega

end
end Paper.ReleaseRectangular
