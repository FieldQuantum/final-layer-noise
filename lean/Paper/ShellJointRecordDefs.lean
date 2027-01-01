import Paper.DepthGeometryRecord

/-! First-passing records and their interior support tests in SM S11. -/
set_option autoImplicit false
namespace Paper.ShellJoint
open FinalLayer Finset Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L N K ℓ : ℕ}

/-- A physical shell, before clipping to the measured outcomes. -/
def fullShell (P : Partition L (N*K) ℓ) (v : Point) (a : ℕ) : Finset Point :=
  (grid L).filter fun x => blockDist K v (P.cell x) = 2*a

/-- Interior Walsh projection for a single record. X is the restriction of
the physical support to the region of the recorded radius. -/
def allowed (P : Partition L (N*K) ℓ) (d : ℕ) (v : Point) (A : Finset ℕ)
    (Z : Finset Point) (ξ : Record) (X : Finset Point) : Prop :=
  X ⊆ eligible P v Z ξ ∧
    (∀ a ∈ A, ∃ x ∈ X, blockDist K v (P.cell x) = 2*a) ∧
    Disjoint Z X ∧ First P d v X ξ.j ∧ record P v X ξ.j = ξ

/-- The finite family of records that have at least one allowed support.
No count of interior patterns is included in the operator estimate. -/
def records (P : Partition L (N*K) ℓ) (d : ℕ) (v : Point) (A : Finset ℕ)
    (Z : Finset Point) : Finset Record :=
  ((range K).biUnion fun j => (grid L).powerset.image (fun X => record P v X j)).filter
    fun ξ => ∃ X ⊆ grid L, allowed P d v A Z ξ X

theorem mem_records {P : Partition L (N*K) ℓ} {d : ℕ} {v : Point}
    {A : Finset ℕ} {Z : Finset Point} {ξ : Record} :
    ξ ∈ records P d v A Z ↔ ∃ X ⊆ grid L, allowed P d v A Z ξ X := by
  unfold records
  rw [mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨X,hX,_,_,_,hj,he⟩ := h
  exact mem_biUnion.mpr ⟨ξ.j, mem_range.mpr (by have := hj.1; have := hj.2.1; omega),
    mem_image.mpr ⟨X, mem_powerset.mpr hX, he⟩⟩

end
end Paper.ShellJoint
