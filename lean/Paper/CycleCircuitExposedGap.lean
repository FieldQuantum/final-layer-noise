import Paper.CycleCircuitExposedGeometry

/-!
# Separation and counts for clipped stopping rectangles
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

theorem strip_gap {a' b' x y : ℕ} (hK : 0 < K)
    (ha : a < N) (ha' : a' < N) (hb : b ≤ a+1) (hb' : a' ≤ b'+1)
    (hgap : a+5 ≤ a') (hx : x ∈ strip N K a b j) (hy : y ∈ strip N K a' b' s) :
    x + 2*K + 1 ≤ y + j + s := by
  have h₁ := ((mem_strip hK ha).mp hx).2.2
  have h₂ := ((mem_strip hK ha').mp hy).1
  have h₃ := Nat.mul_le_mul_right K (show (max a b+1)+2 ≤ min a' b' by omega)
  rw [Nat.add_mul (max a b+1)] at h₃
  omega

theorem tiles_gap {w t x y : Point} (hK : 8 ≤ K) (hv : v ∈ grid N) (hw : w ∈ grid N)
    (hu : side v u) (ht : side w t)
    (hgap : v.1+5 ≤ w.1 ∨ w.1+5 ≤ v.1 ∨ v.2+5 ≤ w.2 ∨ w.2+5 ≤ v.2)
    (hj : j ≤ K/8) (hs : s ≤ K/8)
    (hx : x ∈ tiles N K v u j) (hy : y ∈ tiles N K w t s) :
    x.1+2 ≤ y.1 ∨ y.1+2 ≤ x.1 ∨ x.2+2 ≤ y.2 ∨ y.2+2 ≤ x.2 := by
  obtain ⟨hv₁,hv₂⟩ := grid_mem.mp hv
  obtain ⟨hw₁,hw₂⟩ := grid_mem.mp hw
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have h : 0 < K := by omega
  rcases hgap with hgap|hgap|hgap|hgap
  · have := strip_gap h hv₁ hw₁ hu.1.2.1 ht.1.1 hgap hx₁ hy₁
    omega
  · have := strip_gap h hw₁ hv₁ ht.1.2.1 hu.1.1 hgap hy₁ hx₁
    omega
  · have := strip_gap h hv₂ hw₂ hu.1.2.2.2 ht.1.2.2.1 hgap hx₂ hy₂
    omega
  · have := strip_gap h hw₂ hv₂ ht.1.2.2.2 hu.1.2.2.1 hgap hy₂ hx₂
    omega

theorem physical_gap (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (x y : Site L)
    (hgap : (cellOf L d x).1 + 2 ≤ (cellOf L d y).1 ∨
      (cellOf L d y).1 + 2 ≤ (cellOf L d x).1 ∨
      (cellOf L d x).2 + 2 ≤ (cellOf L d y).2 ∨
      (cellOf L d y).2 + 2 ≤ (cellOf L d x).2) :
    2*d < gridDist x y := by
  let M := N_of_Ld L d * K_of_d d
  have hM : 0 < M := Nat.mul_pos hN (K_of_d_pos hd)
  have hq : 20*d ≤ L/M := (cell_width_bounds hd hN).1
  have hq' : 0 < L/M := by omega
  have haxis (a b : Fin L) (h : axisIndex L M a + 2 ≤ axisIndex L M b) :
      2*d < natDist a b := by
    have he := (axis_gap_physical_dist hM hq' a.2 b.2 (le_refl 2) h).1
    unfold natDist
    omega
  rw [gridDist_eq_natDist]
  rcases hgap with h|h|h|h
  · exact (haxis x.1 y.1 h).trans_le (Nat.le_add_right _ _)
  · rw [natDist_comm x.1 y.1]
    exact (haxis y.1 x.1 h).trans_le (Nat.le_add_right _ _)
  · exact (haxis x.2 y.2 h).trans_le (Nat.le_add_left _ _)
  · rw [natDist_comm x.2 y.2]
    exact (haxis y.2 x.2 h).trans_le (Nat.le_add_left _ _)

def selected (K : ℕ) (v u : Point) (A : Labels) :=
  (A ∩ blockCells K v).Nonempty ∧ Disjoint A (blockCells K u)

def occ (N K : ℕ) (v u : Point) (A : Labels) (j : ℕ) := A ∩ tiles N K v u j

def chargeCells (N K : ℕ) (v u : Point) (A : Labels) (j : ℕ) :=
  occ N K v u A j ∩ artificialCells (N*K) (tiles N K v u j)

variable {A : Labels}

theorem occupied_pos (hK : 0 < K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (ha : selected K v u A) (j : ℕ) : 1 ≤ (occ N K v u A j).card := by
  obtain ⟨x,hx⟩ := ha.1
  obtain ⟨hx,hb⟩ := mem_inter.mp hx
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,contains hK hv hu j (mem_union_left _ hb)⟩⟩

theorem empty_count (hK : 0 < K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (ha : selected K v u A) (j : ℕ) :
    K^2 ≤ (tiles N K v u j \ occ N K v u A j).card := by
  rw [← blockCells_card K u]
  refine card_le_card fun x hx => mem_sdiff.mpr ⟨contains hK hv hu j (mem_union_right _ hx),?_⟩
  exact fun he => disjoint_left.mp ha.2 (mem_inter.mp he).1 hx

theorem occupied_le (hK : 0 < K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (hs : side v u) (ha : selected K v u A) (hj : j ≤ K/8) :
    (occ N K v u A j).card ≤ 2*K^2 := by
  have h := tiles_area hK hv hs hj
  have hc := empty_count hK hv hu ha j
  rw [card_sdiff (show occ N K v u A j ⊆ tiles N K v u j from inter_subset_right)] at hc
  have : 0 < K^2 := by positivity
  omega

theorem charge_count (hK : 0 < K) (hv : v ∈ grid N) (u : Point) (A : Labels) (j : ℕ) :
    (chargeCells N K v u A (j+1)).card + (occ N K v u A j).card ≤
      (occ N K v u A (j+1)).card := by
  have hsub : chargeCells N K v u A (j+1) ⊆ occ N K v u A (j+1) \ occ N K v u A j := by
    intro x hx
    obtain ⟨ho,ha⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨ho,fun he => (mem_sdiff.mp (boundary_new hK hv u j ha)).2
      (mem_inter.mp he).2⟩
  have hm : occ N K v u A j ⊆ occ N K v u A (j+1) :=
    inter_subset_inter (Subset.refl _) (tiles_mono hK hv (Nat.le_succ _))
  have hc := card_le_card hsub
  rw [card_sdiff hm] at hc
  have := card_le_card hm
  omega

end
end Paper.CycleCircuit.Exposed
