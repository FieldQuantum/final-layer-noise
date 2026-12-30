import Paper.ReviewWholeOne
import Paper.ShellJointNeighbors

/-! # SM S3, exact occupied-block tests for the enlarged partition -/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.CycleCircuit.Exposed
open Paper.ReviewSlide (siteCell block block_in_grid siteCell_in_grid Box boxCost)
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}

open ShellJoint (pick pick_contract)

def region (M : Finset (Site L)) (d K : ℕ) (v : Point) : Finset ↥M :=
  univ.filter fun x => block L d K x.1 = v

def active (d K : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  S.image fun x => block L d K x.1

def defects (d K : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  (active d K S).filter fun v => ∃ u ∈ grid (ReviewSlide.count L d K), side v u ∧ u ∉ active d K S

variable {M : Finset (Site L)}

theorem mem_active (S : Finset ↥M) (v : Point) :
    v ∈ active d K S ↔ ¬Disjoint (region M d K v) S := by
  rw [active,mem_image,not_disjoint_iff]
  exact ⟨fun ⟨x,hx,he⟩ => ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩,hx⟩,
    fun ⟨x,hx,he⟩ => ⟨x,he,(mem_filter.mp hx).2⟩⟩

theorem not_mem_active (S : Finset ↥M) (v : Point) :
    v ∉ active d K S ↔ Disjoint (region M d K v) S := by
  rw [mem_active,not_not]

theorem pattern_hits (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ ReviewSlide.count L d K) (S : Finset ↥M) (v : Point) :
    (pattern d K S ∩ blockCells (K) v).Nonempty ↔ v ∈ active d K S := by
  have he (x : Site L) : block L d K x = v ↔ siteCell L d K x ∈ blockCells (K) v :=
    LocalEstimateConcrete.cellBlock_eq_iff_mem_blockCells (hK) (siteCell_in_grid hd hK hN x)
  rw [active,mem_image]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hy,hc⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,(he x.1).mpr hc⟩
  · rintro ⟨x,hx,hc⟩
    exact ⟨_,mem_inter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,(he x.1).mp hc⟩⟩

theorem selected_iff_active (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ ReviewSlide.count L d K)
    (S : Finset ↥M) (v u : Point) :
    selected (K) v u (pattern d K S) ↔ v ∈ active d K S ∧ u ∉ active d K S := by
  unfold CycleCircuit.Exposed.selected
  rw [pattern_hits hd hK hN,←pattern_hits hd hK hN S u,not_nonempty_iff_eq_empty,
    disjoint_iff_inter_eq_empty]

theorem one_copy_extra (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) :
    avgNorm (circuitFlipMeasure L d M)
      (pick (circuitSignedWalsh L d M) (fun S => W ⊆ active d K S ∧ Disjoint D S)) ≤
      exp (W.card * (-(d:ℝ)/92160)) := by
  rw [exp_nat_mul]
  refine le_trans (pick_contract (circuitSignedWalsh_flipLaw L d M) D ?_)
    (one_copy H hN M W U hw hsep hu hs)
  intro S
  simp only [selected_iff_active (le_trans (by decide) (depth_large H.deep)) H.positive hN,
    not_mem_active]
  exact ⟨fun ⟨h,h'⟩ => ⟨fun v hv => ⟨h hv,h'.mono_left (hD v hv)⟩,h'⟩,
    fun ⟨h,h'⟩ => ⟨fun v hv => (h v hv).1,h'⟩⟩

theorem defects_iff (W : Labels) (S : Finset ↥M) :
    W ⊆ defects d K S ↔ ShellJoint.pending (ReviewSlide.count L d K) W W ∅ (active d K S) := by
  constructor
  · intro h
    refine ⟨fun v hv => (mem_filter.mp (h hv)).1,?_,by simp⟩
    intro v hv
    obtain ⟨ha,w,hw,hs,hn⟩ := mem_filter.mp (h hv)
    exact ⟨w,ShellJoint.mem_neighbors.mpr ⟨hw,fun he => hn (he.symm ▸ ha),hs⟩,hn⟩
  · intro h v hv
    obtain ⟨w,hw,hn⟩ := h.2.1 v hv
    obtain ⟨hw,_,hs⟩ := ShellJoint.mem_neighbors.mp hw
    exact mem_filter.mpr ⟨h.1 hv,w,hw,hs,hn⟩

end
end Paper.ReviewWhole.Variable
