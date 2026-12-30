import Paper.ReviewSlideEnlarged

/-!
# Counting mixed enlarged rectangles and mixed lines in the active core
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

namespace Enlarged

def Mixed (A S : Labels) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ¬ (x ∈ S ↔ y ∈ S)

variable {A V S : Labels} {E : Finset Edge}

theorem mixed_edge (h : strictAllSides V E) (ha : A ⊆ V)
    (hi : island strictSide A) (hm : Mixed A S) :
    ∃ e ∈ badEdges E S, e.1 ∈ A ∧ e.2 ∈ A := by
  obtain ⟨x,hx,y,hy,hn⟩ := hm
  by_contra hnone
  refine hn (hi.2 x hx y hy (fun p => p ∈ S) ?_)
  intro z hz w hw hz'
  rcases h _ (ha hz) _ (ha hw) hz' with he | he
  · by_contra hne
    exact hnone ⟨(z,w),mem_filter.mpr ⟨he,hne⟩,hz,hw⟩
  · symm
    by_contra hne
    exact hnone ⟨(w,z),mem_filter.mpr ⟨he,hne⟩,hw,hz⟩

def line (V : Labels) (b : Bool) (i : ℕ) := V.filter fun x => coord b x = i

def mixedLines (V S : Labels) (b : Bool) :=
  (V.image (coord b)).filter fun i => Mixed (line V b i) S

theorem mixed_lines (hr : rectangle V) (h : strictAllSides V E) (b : Bool) :
    (mixedLines V S b).card ≤ (badEdges E S).card := by
  let f := fun e : Edge => coord b e.1
  apply le_trans _ (card_image_le (s := badEdges E S) (f := f))
  apply card_le_card
  intro i hi
  obtain ⟨x,hx,y,hy,hn⟩ := (mem_filter.mp hi).2
  have ⟨hxv,hxi⟩ := mem_filter.mp hx
  have ⟨hyv,hyi⟩ := mem_filter.mp hy
  have point (z : Point) (hz : coord b z = i) :
      atLine b i (coord (!b) z) = z := by rw [← hz]; cases b <;> rfl
  have h₁ := point x hxi
  have h₂ := point y hyi
  by_contra hnone
  apply hn
  rw [← h₁,← h₂]
  apply strict_line_same _ _ hr (by rw [h₁]; exact hxv) (by rw [h₂]; exact hyv)
  intro a ha c hc he hai hci
  apply strict_side_same h ha hc he
  · intro e he' eq
    exact hnone (mem_image.mpr ⟨e,he',by unfold f; rw [eq,hai]⟩)
  · intro e he' eq
    exact hnone (mem_image.mpr ⟨e,he',by unfold f; rw [eq,hci]⟩)

theorem solid_line {c : Prop} (hr : rectangle V) (h : strictAllSides V E)
    (b : Bool) (ha : A ⊆ V) (hc : ∀ p ∈ A, (p ∈ S ↔ c))
    (hlt : (badEdges E S).card < (A.image (coord b)).card) :
    ∃ p ∈ V, ∀ y ∈ V, coord b y = coord b p → (y ∈ S ↔ c) := by
  have hn : ¬ A.image (coord b) ⊆ mixedLines V S b := fun hs =>
    (not_le.mpr hlt) ((card_le_card hs).trans (mixed_lines hr h b))
  obtain ⟨i,hi,hm⟩ := not_subset.mp hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  refine ⟨p,ha hp,fun y hy he => Iff.trans ?_ (hc p hp)⟩
  by_contra hne
  exact hm (mem_filter.mpr ⟨mem_image.mpr ⟨p,ha hp,rfl⟩,y,
    mem_filter.mpr ⟨hy,he⟩,p,mem_filter.mpr ⟨ha hp,rfl⟩,hne⟩)

namespace Rectangle

variable {L M d r₀ r₁ c₀ c₁ k : ℕ}

def mixedCells (L M d r₀ r₁ c₀ c₁ : ℕ) (S : Labels) :=
  (Icc r₀ r₁ ×ˢ Icc c₀ c₁).filter fun u => Mixed (Q L M d r₀ r₁ c₀ c₁ u) S

theorem mixed_count (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (h : strictAllSides (core L M d r₀ r₁ c₀ c₁) E) :
    (mixedCells L M d r₀ r₁ c₀ c₁ S).card ≤ 4*(badEdges E S).card := by
  let T := mixedCells L M d r₀ r₁ c₀ c₁ S
  obtain ⟨U,hu,hs,hc⟩ := choose_residue T 2 (by decide)
  have hedge : ∀ u ∈ U, ∃ e ∈ badEdges E S, e.1 ∈ Q L M d r₀ r₁ c₀ c₁ u := by
    intro u hmem
    have ⟨hcell,hmix⟩ := mem_filter.mp (hu hmem)
    have ⟨hsub,hi,_⟩ := shape hd hw hcell
    obtain ⟨e,he,h₁,_⟩ := mixed_edge h hsub hi hmix
    exact ⟨e,he,h₁⟩
  choose! e he hh using hedge
  have hinj : Set.InjOn e (↑U : Set Point) := by
    intro u hu v hv huv
    exact apart hd hw hs hu hv (hh u hu) (by rw [huv]; exact hh v hv)
  have hcard := card_le_card_of_injOn e (show Set.MapsTo e (↑U) (↑(badEdges E S)) from he) hinj
  exact hc.trans (Nat.mul_le_mul_left 4 hcard)

theorem core_shape (L M d r₀ r₁ c₀ c₁ : ℕ) :
    rectangle (core L M d r₀ r₁ c₀ c₁) ∧ crossClosed (core L M d r₀ r₁ c₀ c₁) := by
  simp only [rectangle, crossClosed, core, coreAxis, mem_product, mem_Icc]
  constructor
  · rintro x ⟨⟨_,_⟩,_,_⟩ y ⟨⟨_,_⟩,_,_⟩ z _ _ _ _
    omega
  · rintro x ⟨hx,_⟩ y ⟨_,hy⟩
    exact ⟨hx,hy⟩

theorem find_line {c : Prop} (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (h : strictAllSides (core L M d r₀ r₁ c₀ c₁) E)
    (ha : A ⊆ Icc r₀ r₁ ×ˢ Icc c₀ c₁)
    (hcolor : ∀ u ∈ A, ∃ x ∈ Q L M d r₀ r₁ c₀ c₁ u, (x ∈ S ↔ c))
    (hm : 4 * (badEdges E S).card < A.card)
    (hl : (badEdges E S).card < 16*d) (b : Bool) :
    ∃ x ∈ core L M d r₀ r₁ c₀ c₁, ∀ y ∈ core L M d r₀ r₁ c₀ c₁,
      coord b y = coord b x → (y ∈ S ↔ c) := by
  have hn : ¬ A ⊆ mixedCells L M d r₀ r₁ c₀ c₁ S := fun hs =>
    (not_le.mpr hm) ((card_le_card hs).trans (mixed_count hd hw h))
  obtain ⟨u,hu,hu'⟩ := not_subset.mp hn
  obtain ⟨x,hx,hc⟩ := hcolor u hu
  have ⟨hsub,_,hlen⟩ := shape hd hw (ha hu)
  refine solid_line (core_shape _ _ _ _ _ _ _).1 h b hsub ?_ (hl.trans_le (hlen b))
  intro y hy
  apply Iff.trans _ hc
  by_contra hne
  exact hu' (mem_filter.mpr ⟨ha hu,y,hy,x,hx,hne⟩)

theorem crossing {B W : Labels} (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (h : strictAllSides (core L M d r₀ r₁ c₀ c₁) E)
    (hb : B ⊆ Icc r₀ r₁ ×ˢ Icc c₀ c₁) (hw' : W ⊆ Icc r₀ r₁ ×ˢ Icc c₀ c₁)
    (black : ∀ u ∈ B, ∃ x ∈ Q L M d r₀ r₁ c₀ c₁ u, x ∈ S)
    (white : ∀ u ∈ W, ∃ x ∈ Q L M d r₀ r₁ c₀ c₁ u, x ∉ S)
    (h₁ : k ≤ 2*B.card) (h₂ : k ≤ 2*W.card) (hk : k ≤ d) :
    k ≤ 8*(badEdges E S).card := by
  by_contra! hn
  have hl : (badEdges E S).card < 16*d := by omega
  obtain ⟨x,hx,hb'⟩ := find_line (c := True) (S := S) hd hw h hb
    (by simpa using black) (by omega) hl true
  obtain ⟨y,hy,hw''⟩ := find_line (c := False) (S := S) hd hw h hw'
    (by simpa using white) (by omega) hl false
  have hz := (core_shape _ _ _ _ _ _ _).2 x hx y hy
  exact (hw'' _ hz rfl).mp ((hb' _ hz rfl).mpr trivial)

end Rectangle
end Enlarged

end
end Paper.ReviewSlide
