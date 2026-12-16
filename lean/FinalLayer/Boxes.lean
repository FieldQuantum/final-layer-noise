import FinalLayer.Charges
import FinalLayer.Packing

/-! A witness box of each color and sufficiently few disagreement edges would force their colors to agree at a row-column intersection. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def rectangle (V : Finset Point) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z : Point, x.1 ≤ z.1 → z.1 ≤ y.1 → x.2 ≤ z.2 → z.2 ≤ y.2 → z ∈ V

def crossClosed (V : Finset Point) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, (x.1,y.2) ∈ V

def allSides (V : Finset Point) (E : Finset Edge) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → side x y → (x,y) ∈ E ∨ (y,x) ∈ E

variable {V S : Finset Point} {E : Finset Edge}

theorem interval_constant {a b : ℕ} (f : ℕ → Prop) (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → (f j ↔ f (j+1))) : f a ↔ f b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with e | he
    · rw [e]
    exact (ih (by omega) (fun j hj he => h j hj (by omega))).trans (h b (by omega) (by omega))

theorem line_same {a b : ℕ} (d : Bool) (i : ℕ) (hr : rectangle V)
    (ha : atLine d i a ∈ V) (hb : atLine d i b ∈ V)
    (h : ∀ x ∈ V, ∀ y ∈ V, side x y → coord d x = i → coord d y = i →
      (x ∈ S ↔ y ∈ S)) :
    atLine d i a ∈ S ↔ atLine d i b ∈ S := by
  have hh : ∀ p q : ℕ, p ≤ q → atLine d i p ∈ V → atLine d i q ∈ V →
      (atLine d i p ∈ S ↔ atLine d i q ∈ S) := by
    intro p q hp hx hy
    have hs (j : ℕ) (hl : p ≤ j) (hu : j ≤ q) : atLine d i j ∈ V := by
      apply hr _ hx _ hy
      all_goals cases d <;> simp [atLine,hl,hu]
    apply interval_constant (fun j => atLine d i j ∈ S) hp
    intro j hj hj'
    apply h _ (hs j hj hj'.le) _ (hs (j+1) (by omega) hj')
    · cases d <;> simp [side,touch,atLine] <;> omega
    · cases d <;> rfl
    · cases d <;> rfl
  rcases le_total a b with h₀ | h₀
  · exact hh _ _ h₀ ha hb
  · exact (hh _ _ h₀ hb ha).symm

theorem side_same (h : allSides V E) {x y : Point} (hx : x ∈ V) (hy : y ∈ V)
    (he : side x y) (h₁ : ∀ e ∈ badEdges E S, e.1 ≠ x)
    (h₂ : ∀ e ∈ badEdges E S, e.1 ≠ y) : x ∈ S ↔ y ∈ S := by
  by_cases hxy : x = y
  · subst hxy; rfl
  rcases h _ hx _ hy hxy he with hh | hh
  · exact Classical.byContradiction (fun hn =>
      h₁ (x,y) (mem_filter.mpr ⟨hh,hn⟩) rfl)
  · symm
    exact Classical.byContradiction (fun hn =>
      h₂ (y,x) (mem_filter.mpr ⟨hh,hn⟩) rfl)

structure Boxes (V S : Finset Point) (d k : ℕ) (c : Prop) where
  indices : Finset Point
  box : Point → Finset Point
  count : k ≤ 18*indices.card
  inside : ∀ i ∈ indices, box i ⊆ V
  shape : ∀ i ∈ indices, island side (box i)
  size : ∀ i ∈ indices, ∀ b, d < ((box i).image (coord b)).card
  apart : ∀ i ∈ indices, ∀ j ∈ indices, ∀ x ∈ box i, x ∈ box j → i = j
  witness : ∀ i ∈ indices, i ∈ box i ∧ (i ∈ S ↔ c)

variable {d k : ℕ} {c : Prop}

theorem clean_line (hr : rectangle V) (h : allSides V E)
    (L : Boxes V S d k c) (b : Bool) (hu : (badEdges E S).card < d)
    (hk : 18*(badEdges E S).card < k) :
    ∃ x ∈ V, ∀ y ∈ V, coord b y = coord b x → (y ∈ S ↔ c) := by
  classical
  let U := badEdges E S
  have ex : ∃ i ∈ L.indices, ∀ e ∈ U, e.1 ∉ L.box i := by
    by_contra! hn
    choose! e he hm using hn
    have hi : Set.InjOn e (↑L.indices : Set Point) := by
      intro i hi j hj hij
      exact L.apart i hi j hj _ (hm i hi) (by rw [hij]; exact hm j hj)
    have h₁ := card_le_card_of_injOn e (show Set.MapsTo e (↑L.indices) (↑U) from he) hi
    change L.indices.card ≤ (badEdges E S).card at h₁
    have := L.count
    omega
  obtain ⟨i,hi,hh⟩ := ex
  have hcc : ConstantOnEdges side (L.box i) (fun x => x ∈ S) := by
    intro x hx y hy he
    exact side_same h (L.inside i hi hx) (L.inside i hi hy) he
      (fun e he eq => hh e he (eq.symm ▸ hx)) (fun e he eq => hh e he (eq.symm ▸ hy))
  let r := fun e : Edge => coord b e.1
  have hn : ¬ (L.box i).image (coord b) ⊆ U.image r := fun hsub =>
    (not_lt_of_ge ((card_le_card hsub).trans card_image_le)) (hu.trans (L.size i hi b))
  obtain ⟨u,hu',hr'⟩ := not_subset.mp hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
  have hxv := L.inside i hi hx
  have hc := ((L.shape i hi).2 x hx i (L.witness i hi).1 _ hcc).trans (L.witness i hi).2
  refine ⟨x,hxv,?_⟩
  intro y hy he
  have eq (z : Point) (hz : coord b z = coord b x) :
      atLine b (coord b x) (coord (!b) z) = z := by rw [← hz]; cases b <;> rfl
  have ha := eq y he
  have hb := eq x rfl
  apply Iff.trans _ hc
  have hl := line_same (S := S) (a := coord (!b) y) (b := coord (!b) x) b (coord b x) hr
    (by rw [ha];exact hy) (by rw [hb];exact hxv) (by
      intro v hv w hw hvw hv' hw'
      apply side_same h hv hw hvw
      · intro e he' h₀
        exact hr' (mem_image.mpr ⟨e,he',by unfold r;rw [h₀,hv']⟩)
      · intro e he' h₀
        exact hr' (mem_image.mpr ⟨e,he',by unfold r;rw [h₀,hw']⟩))
  rwa [ha,hb] at hl

theorem many_bad_edges (hr : rectangle V) (hc : crossClosed V) (h : allSides V E)
    (black : Boxes V S d k True) (white : Boxes V S d k False) (hk : k ≤ 18*d) :
    k ≤ 18*(badEdges E S).card := by
  by_contra! hn
  have hu : (badEdges E S).card < d := by omega
  obtain ⟨x,hx,h₁⟩ := clean_line hr h black true hu hn
  obtain ⟨y,hy,h₂⟩ := clean_line hr h white false hu hn
  have hv := hc x hx y hy
  exact (h₂ _ hv rfl).mp ((h₁ _ hv rfl).mpr trivial)

end
end FinalLayer
