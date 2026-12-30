import Paper.ArxivLocalInterfaceLines
import Paper.ReviewSlideAncestry

/-!
# SM S3, the modulo-three construction of witness boxes (lines 968–1002)

The intermediate rectangle Q from the V2 proof records exactly the possible
witness locations, up to 2d from a cell and inside the active core. Around
the chosen point we now put the manuscript's radius-d clipped box. The
two labels use independent choices of their residue classes.
-/

set_option autoImplicit false
namespace Paper.ArxivLocalInterface
open Finset FinalLayer Paper.FixedInterfaces Paper.LocalGeometry
open Paper.CoarseGrid (axisStart axisStart_mono)
open Paper.ReviewSlide.Enlarged
open Paper.ReviewSlide.Enlarged.Rectangle (Q core mem_Q core_shape)
open scoped Classical
noncomputable section

variable {L M d a b i j r₀ r₁ c₀ c₁ k : ℕ} {u v x y z : Point}

private def lo (L M d a : ℕ) := innerX0 (axisStart L M a) d
private def hi (L M d b : ℕ) := innerX1 L (axisStart L M (b+1)-1) d

private theorem core_length (hd : 1 ≤ d) (hw : 20*d ≤ L/M) (ha : a ≤ b) :
    2*d + 1 ≤ hi L M d b - lo L M d a + 1 := by
  have hs : 16*d ≤ (coreAxis L M d a b).card := by
    refine (retained hd hw (mem_Icc.mpr ⟨le_rfl, ha⟩)).trans (card_le_card ?_)
    intro p hp
    exact ((window_iff hd hw).mp (mem_inter.mp hp).1).1
  change 16*d ≤ (Icc (lo L M d a) (hi L M d b)).card at hs
  rw [Nat.card_Icc] at hs
  omega

/-- Even allowing both witnesses to move by 2d from their cells, they
cannot lie within 2d of each other along a separated axis. -/
theorem axis_gap {p q : ℕ} (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (hp : p ∈ window L M d a b i) (hq : q ∈ window L M d a b j)
    (hij : i+3 ≤ j) : p + 2*d < q := by
  have hg := width hw (i+1)
  have hm := axisStart_mono (L := L) (M := M) (show i+1+1 ≤ j by omega)
  simp only [window, mem_Icc] at hp hq
  omega

private theorem clips_ne {p q t : ℕ} (hsep : p+2*d < q)
    (hp : t ∈ Icc (max a (p-d)) (min b (p+d)))
    (hq : t ∈ Icc (max a (q-d)) (min b (q+d))) : False := by
  simp only [mem_Icc, max_le_iff, le_min_iff] at hp hq
  omega

private theorem clipped_apart {T : Labels} (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (hs : separated 3 T) (hu : u ∈ T) (hv : v ∈ T)
    (hx : x ∈ Q L M d r₀ r₁ c₀ c₁ u) (hy : y ∈ Q L M d r₀ r₁ c₀ c₁ v)
    {a₀ a₁ b₀ b₁ : ℕ}
    (hz : z ∈ clippedWitnessBox a₀ a₁ b₀ b₁ d x)
    (hz' : z ∈ clippedWitnessBox a₀ a₁ b₀ b₁ d y) : u = v := by
  by_contra hne
  have ⟨hx₁, hx₂⟩ := mem_product.mp hx
  have ⟨hy₁, hy₂⟩ := mem_product.mp hy
  have ⟨hz₁, hz₂⟩ := mem_product.mp hz
  have ⟨hz₁', hz₂'⟩ := mem_product.mp hz'
  rcases hs u hu v hv hne with h | h | h | h
  · exact clips_ne (axis_gap hd hw hx₁ hy₁ h) hz₁ hz₁'
  · exact clips_ne (axis_gap hd hw hy₁ hx₁ h) hz₁' hz₁
  · exact clips_ne (axis_gap hd hw hx₂ hy₂ h) hz₂ hz₂'
  · exact clips_ne (axis_gap hd hw hy₂ hx₂ h) hz₂' hz₂

/-- Selecting at least one ninth of the witness cells of one color yields
at least k/18 pairwise disjoint clipped boxes, each meeting >d lines of
either direction. The witness itself is the index of the resulting box. -/
theorem witness_boxes {T S : Labels} {c : Prop} (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (hk : k ≤ 2*T.card)
    (hwit : ∀ u ∈ T, ∃ x ∈ Q L M d r₀ r₁ c₀ c₁ u, (x ∈ S ↔ c)) :
    Nonempty (StrictBoxes (core L M d r₀ r₁ c₀ c₁) S d k c) := by
  obtain ⟨U, hU, hsep, hn⟩ := choose_residue T 3 (by decide)
  choose! w hw' hcolor using hwit
  let C := core L M d r₀ r₁ c₀ c₁
  let A := clippedWitnessBox (lo L M d r₀) (hi L M d r₁) (lo L M d c₀) (hi L M d c₁) d
  have hp (x : Point) (hx : x ∈ C) :
      x ∈ A x ∧ A x ⊆ C ∧ island strictSide (A x) ∧
        ∀ b, d < ((A x).image (coord b)).card :=
    clippedWitnessBox_props (core_length hd hw hr) (core_length hd hw hc) hx
  have hm (u : Point) (hu : u ∈ U) : w u ∈ C := ((mem_Q hd hw).mp (hw' u (hU hu))).1
  have hsub : U.image w ⊆ C := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact hm u hu
  have hinj : Set.InjOn w (↑U : Set Point) := by
    intro u hu v hv he
    apply clipped_apart hd hw hsep hu hv (hw' u (hU hu)) (hw' v (hU hv))
      (hp _ (hm u hu)).1
    rw [he]
    exact (hp _ (hm v hv)).1
  refine ⟨⟨U.image w, A, ?_, fun x hx => (hp x (hsub hx)).2.1,
    fun x hx => (hp x (hsub hx)).2.2.1, fun x hx => (hp x (hsub hx)).2.2.2, ?_, ?_⟩⟩
  · rw [card_image_of_injOn hinj]
    omega
  · intro x hx y hy z hz hz'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact congrArg w (clipped_apart hd hw hsep hu hv (hw' u (hU hu)) (hw' v (hU hv)) hz hz')
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact ⟨(hp _ (hm u hu)).1, hcolor _ (hU hu)⟩

open Paper.Circuit Paper.LightCone Paper.SwapScheduleConcrete
open Paper.ReviewSlide (Box Regime)

/-- SM 968–995. The two finite-propagation estimates are those satisfied
by each time slice of a successful reverse history. -/
theorem slice_disagreements {K s : ℕ} (B : Box L d K) (h : Regime L d K) (hs : s ≤ d)
    {S G : Labels} (hG : B.reaches G) (hsub : S ⊆ B.points)
    (hforward : ∀ x ∈ G, ∃ y ∈ S, ptDist y x ≤ s)
    (hback : ∀ y ∈ S, ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d-s) :
    B.k ≤ 18 * (badEdges (gridNNEdges B.activeCore) S).card := by
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  have hw := (ReviewSlide.cell_width_bounds hd h.hK h.hN).1
  have hB : B.k ≤ 2*(B.occupied \ B.art).card := by
    have hsplit := card_sdiff_add_card_inter B.occupied B.art
    have hb : 2*(B.occupied ∩ B.art).card ≤ B.k := B.boundary
    unfold Box.k at *
    omega
  have hblack : ∀ u ∈ B.occupied \ B.art, ∃ x ∈ B.enlarged u, (x ∈ S ↔ True) := by
    intro u hu
    obtain ⟨x, hx, y, hy, hxy⟩ := hG u hu
    obtain ⟨z, hz, hzy⟩ := hforward y hy
    obtain ⟨w, _, rfl⟩ := mem_image.mp (hsub hz)
    refine ⟨siteToPoint w, B.occupied_witness h hu hx ?_, iff_true_intro hz⟩
    rw [← ptDist_siteToPoint]
    have htri := ptDist_triangle (siteToPoint x) y (siteToPoint w)
    rw [ptDist_symm y (siteToPoint w)] at htri
    omega
  have hwhite : ∀ u ∈ B.cells \ B.occupied, ∃ x ∈ B.enlarged u, (x ∈ S ↔ False) := by
    intro u hu
    have hf (y : Point) (hy : y ∈ S) : ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d := by
      obtain ⟨a, ha, hdist⟩ := hback y hy
      exact ⟨a, ha, hdist.trans (Nat.sub_le _ _)⟩
    obtain ⟨hwit, hzero⟩ := B.empty_witness h hu hf
    exact ⟨_, hwit, iff_false_intro hzero⟩
  obtain ⟨black⟩ := witness_boxes hd hw B.hr B.hc hB hblack
  obtain ⟨white⟩ := witness_boxes hd hw B.hr B.hc B.empty hwhite
  exact disagreement_count (core_shape _ _ _ _ _ _ _).1 (core_shape _ _ _ _ _ _ _).2
    (gridNNEdges_allSides B.activeCore) black white ((B.k_le h).trans (by omega))

end
end Paper.ArxivLocalInterface
