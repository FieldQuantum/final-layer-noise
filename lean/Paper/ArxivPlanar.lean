import Paper.ArxivPlanarMark
import Paper.RouteDualCurve

/-!
# SM S3. Planar separation for the physical dense/sparse marks

The 4-search starts in an unread block. The 8-search uses *all*
remaining blocks. The ordered crossings of a single closed dual curve
give the path-side boundary, including when it meets the open frame.
Neither the search nor the separation lemma needs distinct unread rows.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.CycleCircuit (blockGap blockGap_span)
open Paper.ReviewSlide (block)
open Paper.RouteBond (cut)
open Paper.RouteBond.Curve (center)
open Paper.RouteDual (Drawn Face)
open scoped Classical
noncomputable section

variable {L d K : ℕ} {M : Finset (Site L)} {P : Labels} {a b p : Point}

theorem path_boundary (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (S : Finset ↥M) (ha : a ∈ blocks d K S) (hb : b ∈ blocks d K S)
    (hab : linked touch (blocks d K S) a b) (hp : p ∈ grid (ReviewSlide.count L d K))
    (hu : ∀ x : ↥M, block L d K x.val ≠ p) :
    let n := ReviewSlide.count L d K
    let A := blocks d K S
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let W := V.filter fun x => ∃ y ∈ U, side x y
    W ⊆ A ∩ marks d K S ∧ island touch W ∧
    ∃ (l : List RouteDual.Edge) (start : Face) (γ : Path (center start) (center start))
      (τ : RouteDual.Edge → unitInterval),
      Drawn n V γ l τ ∧ l.Nodup ∧ l.toFinset = cut n V ∧
      (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = W := by
  intro n A U V W
  have he : p ∈ grid n \ A := by
    refine mem_sdiff.mpr ⟨hp,fun h => ?_⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    exact hu x hx
  have hm : markedBoundary (grid n) A (A ∩ marks d K S) :=
    fun x hx y hy h => mem_inter.mpr ⟨hx,marked hd hk hn S x hx y hy h⟩
  obtain ⟨hs,hw,start,l,_,γ,τ,_,_,hl,hcut,_,_,_,_,hdraw,ht,hlw⟩ :=
    RouteDual.path_boundary_curve ha hb (blocks_sub hd hk hn S) hab he hm
  exact ⟨hs,hw,l,start,γ,τ,hdraw,hl,hcut,ht,hlw⟩

/-- The event H uses one point of the witness within its cardinality in
maximum-coordinate distance. The endpoint gap can be zero and P can be empty. -/
theorem planar (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (S : Finset ↥M) (ha : a ∈ blocks d K S) (hb : b ∈ blocks d K S)
    (hab : linked touch (blocks d K S) a b) :
    largeEvent (blockGap a b) (marks d K S) ∨ ReviewWhole.allNear P (marks d K S) :=
  RouteDual.planar ha hb (blocks_sub hd hk hn S) hab (blockGap_span _ _)
    (unread_blocks hp hu S) (marked hd hk hn S)

/-- A literal list of successive steps suffices for the connectivity
test used by the Walsh exchange. Repeated vertices are allowed. -/
theorem path_linked {A : Labels} {l : List Point}
    (hi : ∀ x ∈ a :: l, x ∈ A) (ht : (a :: l).Chain' touch)
    (hl : (a :: l).getLast? = some b) :
    a ∈ A ∧ b ∈ A ∧ linked touch A a b := by
  have ha := hi a (by simp)
  refine ⟨ha,?_⟩
  induction l generalizing a with
  | nil =>
    have h : a = b := Option.some.inj hl
    subst b
    exact ⟨ha,fun _ _ => Iff.rfl⟩
  | cons x l ih =>
    have hx := hi x (by simp)
    obtain ⟨hax,ht⟩ := List.chain'_cons.mp ht
    obtain ⟨hb,hxb⟩ := ih (fun y hy => hi y (List.mem_cons_of_mem _ hy)) ht
      (List.getLast?_cons_cons.symm.trans hl) hx
    exact ⟨hb,fun f hf => (hf _ ha _ hx hax).trans (hxb f hf)⟩

/-- Literal two-copy statement. Both the path and the defect events
are evaluated directly on the two physical cell patterns. -/
theorem planar_pair (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (s : SupportPair ↥M) (i j : ↥M) (l : List Point) :
    let n := ReviewSlide.count L d K
    let A := ArxivBoundaryMark.occupied n K (cells d K s.1) (cells d K s.2)
    let D := ArxivBoundaryMark.defects n K (cells d K s.1) (cells d K s.2)
    let u := block L d K i.val
    let v := block L d K j.val
    (∀ x ∈ u :: l, x ∈ A) → (u :: l).Chain' touch → (u :: l).getLast? = some v →
    largeEvent (blockGap u v) D ∨ ReviewWhole.allNear P D := by
  intro n A D u v hi ht hl
  obtain ⟨ha,hb,hab⟩ := path_linked hi ht hl
  have he : A = blocks d K (occupied s) := (blocks_pair hd hk hn s).symm
  rw [he] at ha hb hab
  rw [show D = marks d K (occupied s) from (marks_pair d K s).symm]
  exact planar hd hk hn hp hu _ ha hb hab

/-- The implementation allows a stationary step in each component search.
Deleting all self-loops preserves the functions constant on edges. -/
theorem strict_linked (E : Point → Point → Prop) (A : Labels) (x y : Point) :
    linked (fun u v => u ≠ v ∧ E u v) A x y ↔ linked E A x y := by
  refine ⟨fun h f hf => h f (fun u hu v hv e => hf u hu v hv e.2),?_⟩
  intro h f hf
  apply h f
  intro u hu v hv e
  by_cases he : u = v
  · rw [he]
  exact hf u hu v hv ⟨he,e⟩

theorem strict_piece (E : Point → Point → Prop) (A : Labels) (x : Point) :
    piece (fun u v => u ≠ v ∧ E u v) A x = piece E A x := by
  ext y
  rw [piece_mem,piece_mem,strict_linked]

/-- Exact agreement of U, V and W with the strict 4- and 8-neighbor
searches. A side contact between U and V always has distinct endpoints. -/
theorem strict_searches (n : ℕ) (A : Labels) (p a : Point) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let U' := piece (fun u v => u ≠ v ∧ side u v) (grid n \ A) p
    let V' := piece (fun u v => u ≠ v ∧ touch u v) (grid n \ U') a
    U' = U ∧ V' = V ∧ (V'.filter fun x => ∃ y ∈ U', x ≠ y ∧ side x y) =
      (V.filter fun x => ∃ y ∈ U, side x y) := by
  intro U V U' V'
  have hu : U' = U := strict_piece _ _ _
  have hv : V' = V := by unfold V' V; rw [hu,strict_piece]
  refine ⟨hu,hv,?_⟩
  rw [hu,hv]
  ext x
  rw [mem_filter,mem_filter]
  refine and_congr_right fun hx => ⟨fun ⟨y,hy,_,e⟩ => ⟨y,hy,e⟩,?_⟩
  rintro ⟨y,hy,e⟩
  exact ⟨y,hy,fun he => (mem_sdiff.mp (piece_subset hx)).2 (he.symm ▸ hy),e⟩

/-- Every occurrence of `island touch` in G, H and the boundary lemma
means nonempty and connected by strict simple paths of at most |A|-1 steps. -/
theorem strict_paths (A : Labels) :
    island touch A ↔ A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, ∃ l,
      RouteBond.SimplePath (fun u v => u ≠ v ∧ touch u v) A x y l ∧ l.length ≤ A.card - 1 := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h x hx y hy
    have hl := (strict_linked touch A x y).mpr (h x hx y hy)
    obtain ⟨l,hs⟩ := RouteBond.simple_path (fun h => ⟨Ne.symm h.1,touch_symm h.2⟩) hl hy
    exact ⟨l,hs,hs.steps_le⟩
  · intro h x hx y hy
    obtain ⟨_,hs,_⟩ := h x hx y hy
    exact (path_linked hs.inside (hs.edges.imp (fun _ _ e => e.2)) hs.last).2.2

end
end Paper.ArxivPlanar
