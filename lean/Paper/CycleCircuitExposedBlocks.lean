import Paper.CycleCircuitExposedOne
import Paper.ShellJointNeighbors

/-!
# Block tests on the actual measured support
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


open ShellJoint (pick pick_contract)

def region (M : Finset (Site L)) (d : ℕ) (v : Point) : Finset ↥M :=
  univ.filter fun x => blockOf L d x.1 = v

def active (d : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  S.image fun x => blockOf L d x.1

def defects (d : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  (active d S).filter fun v => ∃ u ∈ grid (N_of_Ld L d), side v u ∧ u ∉ active d S

variable {M : Finset (Site L)}

theorem mem_active (S : Finset ↥M) (v : Point) :
    v ∈ active d S ↔ ¬Disjoint (region M d v) S := by
  rw [active,mem_image,not_disjoint_iff]
  exact ⟨fun ⟨x,hx,he⟩ => ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩,hx⟩,
    fun ⟨x,hx,he⟩ => ⟨x,he,(mem_filter.mp hx).2⟩⟩

theorem not_mem_active (S : Finset ↥M) (v : Point) :
    v ∉ active d S ↔ Disjoint (region M d v) S := by
  rw [mem_active,not_not]

theorem pattern_hits (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (S : Finset ↥M) (v : Point) :
    (pattern d S ∩ blockCells (K_of_d d) v).Nonempty ↔ v ∈ active d S := by
  have he (x : Site L) : blockOf L d x = v ↔ cellOf L d x ∈ blockCells (K_of_d d) v :=
    LocalEstimateConcrete.cellBlock_eq_iff_mem_blockCells (K_of_d_pos hd) (cellOf_in_grid hd hN x)
  rw [active,mem_image]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hy,hc⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,(he x.1).mpr hc⟩
  · rintro ⟨x,hx,hc⟩
    exact ⟨_,mem_inter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,(he x.1).mp hc⟩⟩

theorem selected_iff_active (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (S : Finset ↥M) (v u : Point) :
    selected (K_of_d d) v u (pattern d S) ↔ v ∈ active d S ∧ u ∉ active d S := by
  unfold selected
  rw [pattern_hits hd hN,←pattern_hits hd hN S u,not_nonempty_iff_eq_empty,
    disjoint_iff_inter_eq_empty]

theorem one_copy_extra (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (N_of_Ld L d)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d (U v) ⊆ D) :
    avgNorm (circuitFlipMeasure L d M)
      (pick (circuitSignedWalsh L d M) (fun S => W ⊆ active d S ∧ Disjoint D S)) ≤
      exp (W.card * (-(d:ℝ)/100000)) := by
  rw [exp_nat_mul]
  refine le_trans (pick_contract (circuitSignedWalsh_flipLaw L d M) D ?_)
    (one_copy hd hN M W U hw hsep hu hs)
  intro S
  simp only [selected_iff_active (le_trans (by decide) (depth_large hd)) hN,
    not_mem_active]
  exact ⟨fun ⟨h,h'⟩ => ⟨fun v hv => ⟨h hv,h'.mono_left (hD v hv)⟩,h'⟩,
    fun ⟨h,h'⟩ => ⟨fun v hv => (h v hv).1,h'⟩⟩

theorem defects_iff (W : Labels) (S : Finset ↥M) :
    W ⊆ defects d S ↔ ShellJoint.pending (N_of_Ld L d) W W ∅ (active d S) := by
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
end Paper.CycleCircuit.Exposed
