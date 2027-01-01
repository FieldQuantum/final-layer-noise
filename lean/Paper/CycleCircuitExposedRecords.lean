import Paper.CycleCircuitExposedStop

/-!
# Disjoint decomposition of an exposed-side event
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


abbrev Record := ℕ × Labels

def records (N K : ℕ) (v u : Point) : Finset Record :=
  ((Icc 1 (K/8)).biUnion fun j =>
    (tiles N K v u j).powerset.image fun X => (j,X)).filter fun ξ =>
    selected K v u ξ.2 ∧ First N K v u ξ.2 ξ.1

def fits (N K : ℕ) (v u : Point) (ξ : Record) (A : Labels) :=
  occ N K v u A ξ.1 = ξ.2

variable {A : Labels} {ξ η : Record}

theorem mem_records : ξ ∈ records N K v u ↔
    1 ≤ ξ.1 ∧ ξ.1 ≤ K/8 ∧ ξ.2 ⊆ tiles N K v u ξ.1 ∧
      selected K v u ξ.2 ∧ First N K v u ξ.2 ξ.1 := by
  constructor
  · intro h
    obtain ⟨h,ha,hf⟩ := mem_filter.mp h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    exact ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,mem_powerset.mp hX,ha,hf⟩
  · rintro ⟨h₁,h₂,h₃,ha,hf⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨h₁,h₂⟩,
      mem_image.mpr ⟨_,mem_powerset.mpr h₃,Prod.eta _⟩⟩,ha,hf⟩

theorem occ_record (hξ : ξ ∈ records N K v u) : occ N K v u ξ.2 ξ.1 = ξ.2 :=
  inter_eq_left.mpr (mem_records.mp hξ).2.2.1

theorem first_of_fits (hK : 0 < K) (hv : v ∈ grid N)
    (hξ : ξ ∈ records N K v u) (h : fits N K v u ξ A) : First N K v u A ξ.1 :=
  (first_local hK hv (h.trans (occ_record hξ).symm)).mpr (mem_records.mp hξ).2.2.2.2

theorem unique_record (hK : 0 < K) (hv : v ∈ grid N)
    (hξ : ξ ∈ records N K v u) (h : fits N K v u ξ A)
    (hη : η ∈ records N K v u) (h' : fits N K v u η A) : ξ = η := by
  have he := first_unique (first_of_fits hK hv hξ h) (first_of_fits hK hv hη h')
  exact Prod.ext he (h.symm.trans ((congrArg (occ N K v u A) he).trans h'))

theorem selected_iff (hK : 8 ≤ K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (hs : side v u) :
    selected K v u A ↔ ∃ ξ ∈ records N K v u, fits N K v u ξ A := by
  have hk : 0 < K := by omega
  constructor
  · intro ha
    obtain ⟨j,hj,hf⟩ := first_exists hK hv hu hs ha
    have he : occ N K v u A j = occ N K v u (occ N K v u A j) j :=
      (inter_eq_left.mpr (show occ N K v u A j ⊆ tiles N K v u j from inter_subset_right)).symm
    exact ⟨(j,occ N K v u A j),mem_records.mpr ⟨hf.1.1,hj,inter_subset_right,
      (selected_occ hk hv hu j).mpr ha,(first_local hk hv he).mp hf⟩,rfl⟩
  · rintro ⟨ξ,hξ,h⟩
    apply (selected_occ hk hv hu ξ.1).mp
    rw [show occ N K v u A ξ.1 = ξ.2 from h]
    exact (mem_records.mp hξ).2.2.2.1

theorem records_card (hK : 0 < K) (hv : v ∈ grid N) (hs : side v u) :
    (records N K v u).card ≤ (K/8)*2^(3*K^2) := by
  unfold records
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 2^(3*K^2)) fun j hj => ?_).trans ?_
  · refine card_image_le.trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (tiles_area hK hv hs (mem_Icc.mp hj).2).le
  · rw [sum_const,smul_eq_mul,Nat.card_Icc]
    simp

end
end Paper.CycleCircuit.Exposed
