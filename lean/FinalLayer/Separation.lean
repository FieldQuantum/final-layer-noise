import FinalLayer.Boundary
import FinalLayer.Crossings

/-! Open-grid separation without a planar dual. A long path either has a large marked boundary or its enclosing region contains both a full row and a full column. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def coord (d : Bool) (x : Point) := if d then x.1 else x.2
def atLine (d : Bool) (i j : ℕ) : Point := if d then (i,j) else (j,i)

theorem line_grid {d : Bool} {i j n : ℕ} (hi : i < n) (hj : j < n) :
    atLine d i j ∈ grid n := by
  cases d <;> simp [grid_mem,atLine,hi,hj]

theorem coord_lt {x : Point} {n : ℕ} (d : Bool) (hx : x ∈ grid n) : coord d x < n := by
  rw [grid_mem] at hx
  cases d <;> simp [coord,hx]

variable {d : Bool} {n i R : ℕ} {A V B P : Finset Point} {a b p : Point}

theorem uniform_line (hi : i < n) (he : i ∉ (rim (grid n) V).image (coord d))
    {x y : Point} (hx : x ∈ grid n) (hy : y ∈ grid n)
    (h₁ : coord d x = i) (h₂ : coord d y = i) :
    x ∈ V ↔ y ∈ V := by
  have hh : ∀ j < n, atLine d i j ∈ V ↔ atLine d i 0 ∈ V := by
    intro j
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih =>
      intro hj
      have h : j < n := by omega
      have hs : side (atLine d i j) (atLine d i (j+1)) := by
        cases d <;> simp [side,atLine,touch] <;> omega
      apply Iff.trans _ (ih h)
      constructor
      · intro h₀
        apply Classical.byContradiction
        intro hn
        exact he (mem_image.mpr ⟨_,rim_mem.mpr
          ⟨h₀,_,mem_sdiff.mpr ⟨line_grid (d := d) hi h,hn⟩,side_symm hs⟩,by cases d <;> rfl⟩)
      · intro h₀
        apply Classical.byContradiction
        intro hn
        exact he (mem_image.mpr ⟨_,rim_mem.mpr
          ⟨h₀,_,mem_sdiff.mpr ⟨line_grid (d := d) hi hj,hn⟩,hs⟩,by cases d <;> rfl⟩)
  have hr (z : Point) (hz : z ∈ grid n) (h : coord d z = i) :
      z ∈ V ↔ atLine d i 0 ∈ V := by
    have he' : atLine d i (coord (!d) z) = z := by rw [← h]; cases d <;> rfl
    have hv := hh _ (coord_lt (!d) hz)
    rwa [he'] at hv
  exact (hr x hx h₁).trans (hr y hy h₂).symm

theorem full_line (d : Bool) (hv : V ⊆ grid n)
    (h : (rim (grid n) V).card < (V.image (coord d)).card) :
    ∀ j < n, ∃ x ∈ V, coord (!d) x = j := by
  have hn : ¬ V.image (coord d) ⊆ (rim (grid n) V).image (coord d) :=
    fun hs => (not_lt_of_ge ((card_le_card hs).trans card_image_le)) h
  obtain ⟨i,hi,he⟩ := not_subset.mp hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  intro j hj
  have hh := coord_lt d (hv hx)
  refine ⟨atLine d (coord d x) j,?_,by cases d <;> rfl⟩
  exact (uniform_line hh he (hv hx) (line_grid hh hj) rfl (by cases d <;> rfl)).mp hx

theorem small_rim (hv : V ⊆ grid n) (hp : p ∈ grid n) (hn : p ∉ V)
    (d : Bool) (h : (rim (grid n) V).card < (V.image (coord d)).card) :
    meets p (rim (grid n) V) := by
  have h₁ := full_line d hv h
  have h₂ : (rim (grid n) V).card < (V.image (coord (!d))).card := by
    have hs : V.image (coord d) ⊆ range n := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (coord_lt _ (hv hx))
    exact lt_of_lt_of_le h (card_le_card (hs.trans (fun _ hj =>
      mem_image.mpr (h₁ _ (mem_range.mp hj)))))
  have h₃ := full_line (!d) hv h₂
  simp only [Bool.not_not] at h₃
  have hx (u : Bool) (hu : ∀ j < n, ∃ x ∈ V, coord u x = j) :
      coord u p ∈ (rim (grid n) V).image (coord u) := by
    have hlt := coord_lt u hp
    obtain ⟨x,hx,hx'⟩ := hu _ hlt
    by_contra he
    exact hn ((uniform_line hlt he (hv hx) hp hx' rfl).mp hx)
  have h₄ := hx d h₃
  have h₅ := hx (!d) h₁
  cases d
  · exact ⟨h₅,h₄⟩
  · exact ⟨h₄,h₅⟩

def spanAtLeast (a b : Point) (R : ℕ) :=
  ∃ d : Bool, coord d a + R ≤ coord d b ∨ coord d b + R ≤ coord d a

def markedBoundary (D A B : Finset Point) :=
  ∀ x ∈ A, ∀ y ∈ D \ A, side x y → x ∈ B

theorem separation (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hr : spanAtLeast a b R)
    (hp : P ⊆ grid n \ A) (hm : markedBoundary (grid n) A B) :
    largeEvent R B ∨ holesEvent P B := by
  by_cases h : largeEvent R B
  · exact Or.inl h
  right
  intro p hP
  obtain ⟨V,hv,ha',hb',hn,hconn,hmark,hlink⟩ := enclosing_region ha hb hs hab (hp hP)
  let W := rim (grid n) V
  have hwb : W ⊆ B := by
    intro x hx
    obtain ⟨h₁,y,h₂,h₃⟩ := hmark x hx
    exact hm x h₁ y h₂ h₃
  obtain ⟨d,hd⟩ := hr
  have hf : ∀ x y, touch x y → coord d y ≤ coord d x + 1 := by
    intro x y hxy
    unfold touch at hxy
    cases d <;> simp [coord] <;> omega
  have hspan : R < (V.image (coord d)).card := by
    have hvlink : linked touch V a b := hconn.2 a ha' b hb'
    have h₁ := axis_span _ hf hvlink ha' hb'
    have h₂ := axis_span _ hf (show linked touch V b a from fun _ he =>
      (hvlink _ he).symm) hb' ha'
    omega
  have hw : W.card < (V.image (coord d)).card := by
    by_contra! hw
    exact h ⟨W,hwb,⟨card_pos.mp (by omega),hlink⟩,by omega⟩
  have he := small_rim hv (mem_sdiff.mp (hp hP)).1 hn d hw
  have hne : W.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_image.mp he.1
    exact ⟨x,hx⟩
  exact ⟨W,hwb,⟨hne,hlink⟩,he⟩

end
end FinalLayer
