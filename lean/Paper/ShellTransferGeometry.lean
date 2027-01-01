import Paper.DepthGeometryGrid
import Paper.DepthProofShells
import FinalLayer.JointPair

/-!
# Active shells along a connected site component

The connectivity relation lives on sites. Its only geometric input is that
an edge moves each cell coordinate by at most one. The image in block space
lies entirely in the active set once the endpoints are three blocks apart.
Consequently the signed union of the two planar events is one on every
support containing an endpoint path.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open Finset FinalLayer Paper.DepthGeometry Paper.DepthProof
noncomputable section

variable {I : Type*} {K N R : ℕ} {p q v : Point}

/-- Zero-based parent block of a cell, also used with side three for groups. -/
def parent (K : ℕ) (p : Point) : Point := (p.1 / K, p.2 / K)

/-- The shell within the measured set. Clipping is implicit in the domain of cell. -/
def shell [Fintype I] (K : ℕ) (cell : I → Point) (v : Point) (a : ℕ) : Finset I :=
  univ.filter fun x => blockDist K v (cell x) = 2*a

theorem parent_mem (hK : 0 < K) (hp : p ∈ grid (N*K)) :
    parent K p ∈ grid N :=
  grid_mem.mpr ⟨(Nat.div_lt_iff_lt_mul hK).mpr (grid_mem.mp hp).1,
    (Nat.div_lt_iff_lt_mul hK).mpr (grid_mem.mp hp).2⟩

theorem parent_interval (hK : 0 < K) (n : ℕ) :
    n / K * K ≤ n ∧ n < (n / K + 1) * K :=
  ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)⟩

theorem dist_self (hK : 0 < K) (p : Point) : blockDist K (parent K p) p = 0 := by
  have hx := parent_interval hK p.1
  have hy := parent_interval hK p.2
  simp only [blockDist, parent, axisDist]
  omega

theorem axis_step (K a : ℕ) {i j : ℕ} (hi : i ≤ j+1) (hj : j ≤ i+1) :
    axisDist K a i ≤ axisDist K a j + 1 := by
  unfold axisDist
  omega

theorem dist_step (K : ℕ) (v : Point) (ht : touch p q) :
    blockDist K v p ≤ blockDist K v q + 1 := by
  unfold blockDist
  exact max_le ((axis_step K v.1 ht.1 ht.2.1).trans (Nat.add_le_add_right (le_max_left _ _) _))
    ((axis_step K v.2 ht.2.2.1 ht.2.2.2).trans (Nat.add_le_add_right (le_max_right _ _) _))

theorem div_step (hK : 0 < K) {i j : ℕ} (h : i ≤ j+1) : i/K ≤ j/K+1 := by
  have h₁ := (parent_interval hK j).2
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hK, Nat.succ_mul]
  omega

theorem parent_touch (hK : 0 < K) (ht : touch p q) : touch (parent K p) (parent K q) :=
  ⟨div_step hK ht.1, div_step hK ht.2.1, div_step hK ht.2.2.1, div_step hK ht.2.2.2⟩

theorem axis_near (hK : 0 < K) {a i : ℕ} (h : axisDist K a i < K) :
    a ≤ i/K+1 ∧ i/K ≤ a+1 := by
  unfold axisDist at h
  have hi := parent_interval hK i
  constructor
  · by_contra! hlt
    have hd := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hd
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hK, Nat.succ_mul]
    omega

theorem near_touch (hK : 0 < K) (h : blockDist K v p < K) : touch v (parent K p) := by
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h
  exact ⟨(axis_near hK hx).1, (axis_near hK hx).2, axis_near hK hy⟩

/-- One of the two endpoints is at least K cells away from the block. -/
theorem far_endpoint (hK : 0 < K) (hr : 3 ≤ R)
    (hs : spanAtLeast (parent K p) (parent K q) R) (v : Point) :
    K ≤ blockDist K v p ∨ K ≤ blockDist K v q := by
  by_contra! h
  have h₁ := near_touch hK h.1
  have h₂ := near_touch hK h.2
  obtain ⟨b, hb⟩ := hs
  unfold touch at h₁ h₂
  cases b <;> simp [coord] at hb <;> omega

/-- A one-Lipschitz integer distance along edges cannot skip a level.
The argument uses the cut at the missing level. -/
theorem crosses {E : I → I → Prop} {W : Finset I} {x y : I} {t : ℕ}
    (f : I → ℕ) (hstep : ∀ u v, E u v → f u ≤ f v + 1 ∧ f v ≤ f u + 1)
    (hxy : linked E W x y) (hx : f x < t) (hy : t ≤ f y) :
    ∃ z ∈ W, f z = t := by
  by_contra! h
  have hc : ConstantOnEdges E W (fun u => f u < t) := by
    intro u hu v hv he
    have := h u hu
    have := h v hv
    have := hstep u v he
    omega
  exact not_lt_of_ge hy ((hxy _ hc).mp hx)

end
end Paper.ShellTransfer
