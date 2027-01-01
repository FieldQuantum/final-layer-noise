import Paper.ReviewSlideDisagreements

/-!
# SM S3, mixed rows and columns of the active core (lines 988–995)

A mixed row uses a horizontal bad edge and a mixed column a vertical one.
Keeping track of the direction proves the bound for the sum of the two
counts, even if the sweep stores each edge in only one orientation.
-/

set_option autoImplicit false
namespace Paper.ArxivLocalInterface
open Finset FinalLayer Paper.FixedInterfaces
open Paper.ReviewSlide.Enlarged (mixedLines line)
open scoped Classical
noncomputable section

variable {V S A : Labels} {E : Finset Edge} {d : ℕ}

/-- Fixing the first coordinate selects rows, fixing the second columns. -/
def along (E : Finset Edge) (S : Labels) (b : Bool) : Finset Edge :=
  (badEdges E S).filter fun e => coord b e.1 = coord b e.2

theorem mixed_axis (hr : rectangle V) (h : strictAllSides V E) (b : Bool) :
    (mixedLines V S b).card ≤ (along E S b).card := by
  let f := fun e : Edge => coord b e.1
  refine (card_le_card ?_).trans (card_image_le (s := along E S b) (f := f))
  intro i hi
  obtain ⟨x, hx, y, hy, hn⟩ := (mem_filter.mp hi).2
  have ⟨hxv, hxi⟩ := mem_filter.mp hx
  have ⟨hyv, hyi⟩ := mem_filter.mp hy
  have point (z : Point) (hz : coord b z = i) :
      atLine b i (coord (!b) z) = z := by rw [← hz]; cases b <;> rfl
  have h₁ := point x hxi
  have h₂ := point y hyi
  by_contra hnone
  apply hn
  rw [← h₁, ← h₂]
  apply strict_line_same b i hr (by rw [h₁]; exact hxv) (by rw [h₂]; exact hyv)
  intro p hp q hq hpq hpi hqi
  by_contra hne
  rcases h p hp q hq hpq with he | he
  · exact hnone (mem_image.mpr ⟨(p,q), mem_filter.mpr
      ⟨mem_filter.mpr ⟨he, hne⟩, hpi.trans hqi.symm⟩, hpi⟩)
  · exact hnone (mem_image.mpr ⟨(q,p), mem_filter.mpr
      ⟨mem_filter.mpr ⟨he, fun e => hne e.symm⟩, hqi.trans hpi.symm⟩, hqi⟩)

/-- The same disagreement cannot be charged in both directions. -/
theorem mixed_lines_add (hr : rectangle V) (h : strictAllSides V E) :
    (mixedLines V S true).card + (mixedLines V S false).card ≤ (badEdges E S).card := by
  have hd : Disjoint (along E S true) (along E S false) := by
    refine disjoint_left.mpr fun e hx hy => ?_
    have he : e.1 = e.2 := Prod.ext (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact (mem_filter.mp (mem_filter.mp hx).1).2 (by rw [he])
  refine (Nat.add_le_add (mixed_axis hr h true) (mixed_axis hr h false)).trans ?_
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- Each clipped witness box meets a monochromatic line in each direction.
The returned line is constant throughout the core. -/
theorem clear_line (hr : rectangle V) (h : strictAllSides V E)
    (hu : (badEdges E S).card < d) (ha : A ⊆ V)
    (b : Bool) (hsize : d < (A.image (coord b)).card) :
    ∃ x ∈ A, ∀ y ∈ V, coord b y = coord b x → (y ∈ S ↔ x ∈ S) := by
  have hlt := (mixed_axis (S := S) hr h b).trans (card_le_card (filter_subset _ _))
  have hn : ¬ A.image (coord b) ⊆ mixedLines V S b :=
    fun hsub => (not_le.mpr (hu.trans hsize)) ((card_le_card hsub).trans hlt)
  obtain ⟨_, hi, hm⟩ := not_subset.mp hn
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  refine ⟨x, hx, fun y hy he => ?_⟩
  by_contra hne
  exact hm (mem_filter.mpr ⟨mem_image.mpr ⟨x, ha hx, rfl⟩,
    y, mem_filter.mpr ⟨hy, he⟩, x, mem_filter.mpr ⟨ha hx, rfl⟩, hne⟩)

/-- Any full monochromatic row and column agree at their intersection. -/
theorem common_label (hc : crossClosed V) {x y : Point} (hx : x ∈ V) (hy : y ∈ V)
    (hr : ∀ z ∈ V, coord true z = coord true x → (z ∈ S ↔ x ∈ S))
    (hc' : ∀ z ∈ V, coord false z = coord false y → (z ∈ S ↔ y ∈ S)) :
    x ∈ S ↔ y ∈ S :=
  (hr _ (hc x hx y hy) rfl).symm.trans (hc' _ (hc x hx y hy) rfl)

/-- All boxes of the opposite label contain a disagreement. Distinct boxes
of that label charge distinct edges because they are disjoint. -/
theorem opposite_charges {k : ℕ} {c : Prop}
    (hr : rectangle V) (hc : crossClosed V) (h : strictAllSides V E)
    (hu : (badEdges E S).card < d) (W : StrictBoxes V S d k c)
    {y : Point} (hy : y ∈ V) (hne : ¬ (y ∈ S ↔ c))
    (hcol : ∀ z ∈ V, coord false z = coord false y → (z ∈ S ↔ y ∈ S)) :
    k ≤ 18 * (badEdges E S).card := by
  have hedge : ∀ x ∈ W.indices, ∃ e ∈ badEdges E S, e.1 ∈ W.box x := by
    intro x hx
    obtain ⟨z, hz, hrow⟩ := clear_line hr h hu (W.inside x hx) true (W.size x hx true)
    have hz' := common_label hc (W.inside x hx hz) hy hrow hcol
    have hm : ReviewSlide.Enlarged.Mixed (W.box x) S :=
      ⟨z, hz, x, (W.witness x hx).1, fun he =>
        hne (hz'.symm.trans (he.trans (W.witness x hx).2))⟩
    obtain ⟨e, he, he', _⟩ :=
      ReviewSlide.Enlarged.mixed_edge h (W.inside x hx) (W.shape x hx) hm
    exact ⟨e, he, he'⟩
  choose! edge he hm using hedge
  have hi : Set.InjOn edge (↑W.indices : Set Point) := by
    intro x hx y hy heq
    exact W.apart x hx y hy _ (hm x hx) (by rw [heq]; exact hm y hy)
  exact W.count.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn edge
    (show Set.MapsTo edge (↑W.indices) (↑(badEdges E S)) from he) hi))

/-- SM 989–995 including the case of at least d bad edges. -/
theorem disagreement_count {k : ℕ}
    (hr : rectangle V) (hc : crossClosed V) (h : strictAllSides V E)
    (black : StrictBoxes V S d k True) (white : StrictBoxes V S d k False)
    (hk : k ≤ 9*d) : k ≤ 18 * (badEdges E S).card := by
  by_cases hu : (badEdges E S).card < d
  case neg => omega
  rcases black.indices.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · have hz := black.count
    rw [he, card_empty] at hz
    omega
  obtain ⟨y, hy, hcol⟩ := clear_line hr h hu (black.inside x hx) false (black.size x hx false)
  have hy' := black.inside x hx hy
  by_cases hlabel : y ∈ S
  · exact opposite_charges hr hc h hu white hy' (by simp [hlabel]) hcol
  · exact opposite_charges hr hc h hu black hy' (by simp [hlabel]) hcol

end
end Paper.ArxivLocalInterface
