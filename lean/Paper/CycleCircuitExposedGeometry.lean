import Paper.CycleCircuitLocal

/-!
# Rectangles grown from a hit block and an empty side neighbor

Clipping is performed at the cell-grid boundary. A clipped side that
does not move cannot charge a cell on the artificial boundary.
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

def lo (K a b j : ℕ) := min a b * K - j

def hi (N K a b j : ℕ) := min (N*K) ((max a b + 1)*K + j) - 1

def strip (N K a b j : ℕ) := Icc (lo K a b j) (hi N K a b j)

def tiles (N K : ℕ) (v u : Point) (j : ℕ) :=
  strip N K v.1 u.1 j ×ˢ strip N K v.2 u.2 j

theorem strip_bounds (hK : 0 < K) (ha : a < N) (j : ℕ) (b : ℕ) :
    lo K a b j ≤ hi N K a b j ∧ hi N K a b j < N*K := by
  have h₁ := Nat.mul_le_mul_right K (show min a b + 1 ≤ N by omega)
  have h₂ := Nat.mul_le_mul_right K (show min a b + 1 ≤ max a b + 1 by omega)
  simp only [Nat.add_mul, one_mul] at h₁ h₂
  unfold lo hi
  rw [Nat.add_mul,one_mul]
  omega

theorem mem_strip (hK : 0 < K) (ha : a < N) {x : ℕ} :
    x ∈ strip N K a b j ↔ min a b * K ≤ x+j ∧ x < N*K ∧ x < (max a b + 1)*K+j := by
  have h := strip_bounds hK ha j b
  have h₁ := Nat.mul_le_mul_right K (show 1 ≤ N by omega)
  have h₂ := Nat.mul_le_mul_right K (show 1 ≤ max a b + 1 by omega)
  simp only [one_mul] at h₁ h₂
  unfold strip lo hi
  rw [mem_Icc]
  omega

theorem strip_length (hK : 0 < K) (ha : a < N) {q : ℕ} (hq : max a b ≤ min a b + q) :
    (strip N K a b j).card ≤ (q+1)*K + 2*j := by
  have h := (strip_bounds hK ha j b).2
  have h₁ := Nat.mul_le_mul_right K (show max a b + 1 ≤ min a b + (q+1) by omega)
  have h₂ := Nat.mul_le_mul_right K (show 1 ≤ max a b + 1 by omega)
  rw [Nat.add_mul (min a b)] at h₁
  rw [one_mul] at h₂
  unfold strip
  rw [Nat.card_Icc]
  unfold hi lo
  omega

theorem strip_width (hK : 0 < K) (ha : a < N) (hab : a ≤ b+1) (hba : b ≤ a+1)
    (hj : j ≤ K/8) :
    hi N K a b j - lo K a b j + 1 ≤ 3*K := by
  have h := strip_length (j := j) hK ha (show max a b ≤ min a b + 1 by omega)
  unfold strip at h
  rw [Nat.card_Icc] at h
  have h₁ := (strip_bounds hK ha j b).1
  omega

theorem strip_contains (hK : 0 < K) (ha : a < N) (hb : b < N) (j : ℕ) {x : ℕ}
    (hx : x ∈ Ico (a*K) ((a+1)*K) ∨ x ∈ Ico (b*K) ((b+1)*K)) :
    x ∈ strip N K a b j := by
  rw [mem_strip hK ha]
  have h₁ := Nat.mul_le_mul_right K (show max a b + 1 ≤ N by omega)
  have h₂ := Nat.mul_le_mul_right K (show a+1 ≤ max a b + 1 by omega)
  have h₃ := Nat.mul_le_mul_right K (show b+1 ≤ max a b + 1 by omega)
  have h₄ := Nat.mul_le_mul_right K (min_le_left a b)
  have h₅ := Nat.mul_le_mul_right K (min_le_right a b)
  simp only [mem_Ico] at hx
  omega

theorem contains (hK : 0 < K) (hv : v ∈ grid N) (hu : u ∈ grid N) (j : ℕ) :
    blockCells K v ∪ blockCells K u ⊆ tiles N K v u j := by
  obtain ⟨hv₁,hv₂⟩ := grid_mem.mp hv
  obtain ⟨hu₁,hu₂⟩ := grid_mem.mp hu
  intro x hx
  simp only [mem_union,blockCells,mem_product] at hx
  exact mem_product.mpr ⟨strip_contains hK hv₁ hu₁ j (by tauto),
    strip_contains hK hv₂ hu₂ j (by tauto)⟩

theorem tiles_mono (hK : 0 < K) (hv : v ∈ grid N) (h : j ≤ s) :
    tiles N K v u j ⊆ tiles N K v u s := by
  obtain ⟨hv₁,hv₂⟩ := grid_mem.mp hv
  intro x hx
  simp only [tiles,mem_product,mem_strip hK hv₁,mem_strip hK hv₂] at hx ⊢
  omega

theorem boundary_new (hK : 0 < K) (hv : v ∈ grid N) (u : Point) (j : ℕ) :
    artificialCells (N*K) (tiles N K v u (j+1)) ⊆ tiles N K v u (j+1) \ tiles N K v u j := by
  intro x hx
  obtain ⟨hx,y,hy,hxy⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hx, fun hold => (mem_sdiff.mp hy).2 ?_⟩
  have hyg := grid_mem.mp (mem_sdiff.mp hy).1
  have ht := hxy.1.1
  obtain ⟨hv₁,hv₂⟩ := grid_mem.mp hv
  simp only [tiles,mem_product,mem_strip hK hv₁,mem_strip hK hv₂] at hold ⊢
  unfold touch at ht
  omega

theorem tiles_area (hK : 0 < K) (hv : v ∈ grid N) (hs : side v u) (hj : j ≤ K/8) :
    (tiles N K v u j).card < 3*K^2 := by
  obtain ⟨hv₁,hv₂⟩ := grid_mem.mp hv
  have ht := hs.1
  unfold touch at ht
  have hmul : (K+2*j)*(2*K+2*j) < 3*K^2 := by
    have h₀ : 8*j ≤ K := by omega
    have h₁ := Nat.mul_le_mul (show 4*(K+2*j) ≤ 5*K by omega) (show 4*(2*K+2*j) ≤ 9*K by omega)
    nlinarith [show 0 < K^2 by positivity]
  rw [tiles, card_product]
  rcases hs.2 with he | he
  · exact lt_of_le_of_lt (Nat.mul_le_mul
      (strip_length hK hv₁ (show max v.1 u.1 ≤ min v.1 u.1 + 0 by omega))
      (strip_length hK hv₂ (show max v.2 u.2 ≤ min v.2 u.2 + 1 by omega)))
      (by simpa using hmul)
  · rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul
      (strip_length hK hv₂ (show max v.2 u.2 ≤ min v.2 u.2 + 0 by omega))
      (strip_length hK hv₁ (show max v.1 u.1 ≤ min v.1 u.1 + 1 by omega)))
      (by simpa using hmul)

end
end Paper.CycleCircuit.Exposed
