import Paper.ShellJointRecordNumbers
import Paper.DepthGeometryCounts
import Paper.ShellTransferGeometry

/-!
# Record tests on physical supports

The first passing radius can be found inside its own rectangle.
All assigned hit shells lie inside that rectangle. The missed shell is
split into its interior test and an independent exterior averaging mask.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real FinalLayer Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {P : Partition L (N*K) ℓ} {v : Point}
  {A : Finset ℕ} {Z X : Finset Point} {ξ η : Record}

theorem records_spec (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hξ : ξ ∈ records P d v A Z) :
    ξ.j < K ∧ ξ.k ∈ counts K ξ.I ∧ ξ.I ⊆ incidences P v ξ.j ∧
      (incidences P v ξ.j).card ≤ 9*K := by
  obtain ⟨Y,_,_,_,_,hj,he⟩ := mem_records.mp hξ
  have hj' := hj.2.1
  refine ⟨by omega, ?_, ?_, incidences_card P hK hv hj'⟩
  · rw [← he]
    by_cases hi : (record P v Y ξ.j).I = ∅
    · simp [counts,hi,record_zero P v Y ξ.j hi]
    · rw [counts, if_neg hi, mem_Icc]
      exact record_positive P hℓ hK hv Y hj' hi
  · rw [← congrArg Record.I he]
    exact record_incidence_sub P hℓ hK hv Y ξ.j

theorem records_sum {x : ℝ} (P : Partition L (N*K) ℓ) (d : ℕ)
    (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hx : 1 ≤ x) (hk : (K:ℝ) ≤ 140*1321*x) (hl : 1320*x ≤ (ℓ:ℝ))
    (A : Finset ℕ) (Z : Finset Point) :
    (∑ ξ ∈ records P d v A Z, recordWeight x ℓ A.card ξ) ≤
      exp (x/2*(2200 - 15*(A.card:ℝ))) :=
  recordWeight_sum A.card hx hk hl _ (incidences P v)
    (fun _ hξ => records_spec hℓ hK hv hξ)

def assignedPhysical (P : Partition L (N*K) ℓ) (v : Point) (A : Finset ℕ) (Z X : Finset Point) :=
  (∀ a ∈ A, ∃ x ∈ X, blockDist K v (P.cell x) = 2*a) ∧ Disjoint Z X

def interior (P : Partition L (N*K) ℓ) (d : ℕ) (v : Point) (A : Finset ℕ)
    (Z : Finset Point) (ξ : Record) (X : Finset Point) :=
  allowed P d v A Z ξ (X ∩ (DepthGeometry.region P v ξ.j).sites)

def exterior (P : Partition L (N*K) ℓ) (v : Point) (Z : Finset Point) (ξ : Record) :=
  Z \ (DepthGeometry.region P v ξ.j).sites

theorem interior_unique (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hξ : interior P d v A Z ξ X) (hη : interior P d v A Z η X) : ξ = η := by
  obtain ⟨_,_,_,hf,he⟩ := hξ
  obtain ⟨_,_,_,hf',he'⟩ := hη
  have hj := First.unique ((first_restrict P hℓ hK hv).mp hf)
    ((first_restrict P hℓ hK hv).mp hf')
  rw [record_restrict] at he he'
  rw [hj] at he
  exact he.symm.trans he'

theorem record_projection (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hA : A ⊆ Icc 1 6000) (hX : X ⊆ grid L)
    (hpass : assignedPhysical P v A Z X → ∃ j, First P d v X j) :
    assignedPhysical P v A Z X ↔
      ∃ ξ ∈ records P d v A Z, interior P d v A Z ξ X ∧ Disjoint (exterior P v Z ξ) X := by
  constructor
  · intro ha
    obtain ⟨j,hj⟩ := hpass ha
    have hm : Disjoint Z (X ∩ (DepthGeometry.region P v j).sites) :=
      ha.2.mono_right inter_subset_left
    have hi : interior P d v A Z (record P v X j) X := by
      refine ⟨eligible_of_record inter_subset_right hm (record_restrict P v X j),
        ?_,hm,(first_restrict P hℓ hK hv).mpr hj, record_restrict P v X j⟩
      intro a h
      obtain ⟨x,hx,he⟩ := ha.1 a h
      exact ⟨x, mem_inter.mpr ⟨hx, shell_in_region hℓ hK hv hj.1
        (mem_Icc.mp (hA h)).2 (hX hx) he⟩,he⟩
    exact ⟨record P v X j,mem_records.mpr ⟨_,inter_subset_left.trans hX,hi⟩, hi,
      ha.2.mono_left sdiff_subset⟩
  · rintro ⟨ξ,_,⟨_,hh,hm,_,_⟩,he⟩
    constructor
    · intro a h
      obtain ⟨x,hx,hxe⟩ := hh a h
      exact ⟨x,(mem_inter.mp hx).1,hxe⟩
    · refine disjoint_left.mpr fun x hz hx => ?_
      by_cases hr : x ∈ (DepthGeometry.region P v ξ.j).sites
      · exact disjoint_left.mp hm hz (mem_inter.mpr ⟨hx,hr⟩)
      · exact disjoint_left.mp he (mem_sdiff.mpr ⟨hz,hr⟩) hx

variable {I : Type*} [Fintype I] {site : I → Point}

/-- Pull a set of physical sites back to the measured outcomes. -/
def observed (site : I → Point) (Y : Finset Point) : Finset I :=
  univ.filter fun i => site i ∈ Y

theorem observed_disjoint (site : I → Point) (Y : Finset Point) (S : Finset I) :
    Disjoint (observed site Y) S ↔ Disjoint Y (S.image site) := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h y hy hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    exact h (mem_filter.mpr ⟨mem_univ _,hy⟩) hi
  · intro h i hi hS
    exact h (mem_filter.mp hi).2 (mem_image_of_mem site hS)

theorem observed_shell (P : Partition L (N*K) ℓ) (hs : ∀ i, site i ∈ grid L)
    (v : Point) (a : ℕ) :
    observed site (fullShell P v a) = ShellTransfer.shell K (P.cell ∘ site) v a := by
  ext i
  simp [observed, fullShell, ShellTransfer.shell, hs]

omit [Fintype I] in
theorem image_subset_grid (hs : ∀ i, site i ∈ grid L) (S : Finset I) :
    S.image site ⊆ grid L := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact hs i

theorem observed_assigned (P : Partition L (N*K) ℓ) (hs : ∀ i, site i ∈ grid L)
    (v : Point) (A : Finset ℕ) (Z : Finset Point) (S : Finset I) :
    ((∀ a ∈ A, ¬Disjoint (ShellTransfer.shell K (P.cell ∘ site) v a) S) ∧
      Disjoint (observed site Z) S) ↔ assignedPhysical P v A Z (S.image site) := by
  simp_rw [← observed_shell P hs, observed_disjoint]
  refine and_congr_left' (forall_congr' fun a => forall_congr' fun _ => ?_)
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨x,hx,hS⟩
    exact ⟨x,hS,(mem_filter.mp hx).2⟩
  · rintro ⟨x,hx,hS⟩
    exact ⟨x,mem_filter.mpr ⟨image_subset_grid hs S hx,hS⟩,hx⟩

end
end Paper.ShellJoint
