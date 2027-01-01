import Paper.ReviewSlideIterate

/-!
# Cut edges and the component count of the growing active region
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

namespace Growing

def components (V : Labels) := V.image (piece strictSide V)

theorem component_count {V R : Labels} {E : Finset Edge}
    (h : strictSpans V E R) : (components V).card ≤ R.card := by
  have hsub : components V ⊆ R.image (piece strictSide V) := by
    intro C hC
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
    obtain ⟨r,hr,hl⟩ := h.2 x hx
    refine mem_image.mpr ⟨r,hr,?_⟩
    ext y
    rw [piece_mem,piece_mem]
    exact and_congr_right fun _ =>
      ⟨fun h' f hf => (hl f hf).trans (h' f hf),
        fun h' f hf => (hl f hf).symm.trans (h' f hf)⟩
  exact (card_le_card hsub).trans card_image_le

theorem edge_distance {L : ℕ} {x y : Site L} {V : Labels}
    (h : (siteToPoint x,siteToPoint y) ∈ gridNNEdges V) : gridDist x y = 1 := by
  apply (gridDist_eq_one_iff_strictSide x y).mpr
  rw [strictSide_iff]
  rcases (mem_filter.mp h).2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨Or.inl h₁,h₂⟩
  · exact Or.inr ⟨h₁,Or.inl h₂⟩

def shell {L : ℕ} (V W : Finset (Site L)) (n : ℕ) :=
  V.filter fun x => (∀ p ∈ W, n ≤ gridDist x p) ∧ ∃ p ∈ W, gridDist x p = n

theorem endpoint {L d s : ℕ} {V W : Finset (Site L)} {x y : Site L}
    (hx : x ∈ growRegion V W d s) (hy : y ∈ V) (hn : y ∉ growRegion V W d s)
    (he : gridDist x y = 1) :
    y ∈ shell V W (d-s) := by
  have hfar := (mem_filter.mp hx).2
  have hb (p : Site L) (hp : p ∈ W) : d-s ≤ gridDist y p := by
    have h := hfar p hp
    have hh := gridDist_triangle x y p
    omega
  refine mem_filter.mpr ⟨hy,hb,?_⟩
  by_contra! hnone
  apply hn
  refine mem_filter.mpr ⟨hy,fun p hp => ?_⟩
  exact lt_of_le_of_ne (hb _ hp) (Ne.symm (hnone p hp))

theorem cut_card {L : ℕ} (V W : Finset (Site L)) (d s : ℕ) :
    (badEdges (gridNNEdges (V.image siteToPoint))
      ((growRegion V W d s).image siteToPoint)).card ≤ 4*(shell V W (d-s)).card := by
  let E := gridNNEdges (V.image siteToPoint)
  let R := growRegion V W d s
  let T := (shell V W (d-s)).image siteToPoint
  have he : badEdges E (R.image siteToPoint) ⊆ T.biUnion (incident E) := by
    rintro ⟨a,b⟩ hab
    have ⟨hm,hn⟩ := mem_filter.mp hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (gridNNEdges_mem_left hm)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (gridNNEdges_mem_right hm)
    have hd := edge_distance hm
    have hmem (z : Site L) : siteToPoint z ∈ R.image siteToPoint ↔ z ∈ R :=
      by
        refine ⟨?_,mem_image_of_mem _⟩
        intro h
        obtain ⟨w,hw,he⟩ := mem_image.mp h
        exact siteToPoint_injective L he ▸ hw
    change ¬ (siteToPoint x ∈ R.image siteToPoint ↔ siteToPoint y ∈ R.image siteToPoint) at hn
    rw [hmem,hmem] at hn
    by_cases hz : x ∈ R
    · have hny : y ∉ R := fun h => hn (iff_of_true hz h)
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (endpoint hz hy hny hd),
        mem_filter.mpr ⟨hm,Or.inr rfl⟩⟩
    · have hny : y ∈ R := by
        by_contra h
        exact hn (iff_of_false hz h)
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (endpoint hny hx hz
        (by rw [gridDist_symm,hd])),mem_filter.mpr ⟨hm,Or.inl rfl⟩⟩
  refine (card_le_card he).trans card_biUnion_le |>.trans ?_
  apply le_trans (b := ∑ _ ∈ T, 4)
  · exact sum_le_sum (fun p _ => gridNNEdges_degree_le_four _ p)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ card_image_le

end Growing

namespace Box
open Growing
variable {L d K : ℕ} (B : Box L d K)

theorem shell_card (h : Regime L d K) (s : ℕ) :
    (shell B.sites B.wall (d-s)).card ≤ 192*B.b*d := by
  have hd := h.hd
  obtain ⟨Is,hc,he,hi,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  unfold shell sites
  rw [physRect_eq_boxSites (by omega) h.hK h.hN]
  refine (exact_shell_card_le (by omega : 1 ≤ d) B.wall Is he hi hl (Nat.sub_le d s)).trans ?_
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  change 4*B.b*(48*d) = _
  ring

theorem crossing_edges (h : Regime L d K) (s : ℕ) :
    (badEdges (gridNNEdges B.points) (B.region s)).card ≤ 768*B.b*d := by
  apply (cut_card B.sites B.wall d s).trans
  exact (Nat.mul_le_mul_left 4 (B.shell_card h s)).trans_eq (by ring)

theorem components_le (h : Regime L d K) {s : ℕ} (hs : 1 ≤ s) :
    (components (B.region s)).card ≤ 1+192*B.b*d := by
  have hd := h.hd
  obtain ⟨hx,hxL⟩ := endpoints h B.hr B.hrM
  obtain ⟨hy,hyL⟩ := endpoints h B.hc B.hcM
  obtain ⟨Is,hc,he,hi,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  unfold region sites
  rw [physRect_eq_boxSites (by omega) h.hK h.hN]
  obtain ⟨R,hR,hspan⟩ := forward_roots_exist (by omega : 1 ≤ d) hs
    (le_trans (Nat.le_succ _) hx) (le_trans (Nat.le_succ _) hy) hxL hyL B.wall Is hc he hi hl
  exact (component_count hspan).trans hR

theorem empty_wall (hw : B.wall = ∅) (s : ℕ) : B.region s = B.points := by
  unfold region points growRegion
  rw [hw,filter_true_of_mem (fun x _ => farFrom_empty _ x)]

end Box

end
end Paper.ReviewSlide
