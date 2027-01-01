import Paper.DepthGeometry

/-!
# Cell grids, block distances and concentric shells
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


/-- Distance in cells to a zero-indexed block interval. -/
def axisDist (K v i : ℕ) : ℕ := max (v*K-i) (i+1-(v+1)*K)

/-- Maximum-coordinate distance to a block in cell coordinates. -/
def blockDist (K : ℕ) (v p : Point) : ℕ :=
  max (axisDist K v.1 p.1) (axisDist K v.2 p.2)

/-- Axis partitions of a square lattice. Every cell uses a half-open interval.
The first axis is selected by `true`. -/
structure Partition (L M ℓ : ℕ) where
  cut : Bool → ℕ → ℕ
  loc : Bool → ℕ → ℕ
  start : ∀ b, cut b 0 = 0
  finish : ∀ b, cut b M = L
  width : ∀ b i, i < M → cut b i + ℓ ≤ cut b (i+1) ∧ cut b (i+1) ≤ cut b i + ℓ + 3
  locate : ∀ b i, i < L →
    loc b i < M ∧ cut b (loc b i) ≤ i ∧ i < cut b (loc b i+1)

variable {L M ℓ : ℕ}

def Partition.cell (P : Partition L M ℓ) (p : Point) : Point :=
  (P.loc true p.1,P.loc false p.2)

@[simp] theorem Partition.coord_cell (P : Partition L M ℓ) (p : Point) (b : Bool) :
    coord b (P.cell p) = P.loc b (coord b p) := by cases b <;> rfl

theorem Partition.cell_mem (P : Partition L M ℓ) {p : Point} (hp : p ∈ grid L) :
    P.cell p ∈ grid M :=
  grid_mem.mpr ⟨(P.locate true p.1 (grid_mem.mp hp).1).1,
    (P.locate false p.2 (grid_mem.mp hp).2).1⟩


end

end Paper.DepthGeometry
