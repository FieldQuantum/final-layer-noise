import Paper.DepthGeometryGrid
import Paper.DepthGeometrySchedule

/-!
# Metric properties of the nonuniform cell grid
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {L M ℓ : ℕ} {i j : ℕ} {p q : Point}

theorem Partition.gap (P : Partition L M ℓ) (b : Bool) (hij : i ≤ j) (hj : j ≤ M) :
    P.cut b i + (j-i)*ℓ ≤ P.cut b j ∧
    P.cut b j ≤ P.cut b i + (j-i)*(ℓ+3) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have ht := P.width b j hj
    rw [show j + 1 - i = j - i + 1 by omega,add_mul,add_mul,one_mul,one_mul]
    omega

theorem Partition.monotone (P : Partition L M ℓ) (b : Bool)
    (hij : i ≤ j) (hj : j ≤ M) : P.cut b i ≤ P.cut b j :=
  (Nat.le_add_right _ _).trans (P.gap b hij hj).1

theorem Partition.cut_le (P : Partition L M ℓ) (b : Bool)
    (hj : j ≤ M) : P.cut b j ≤ L :=
  (P.monotone b hj le_rfl).trans_eq (P.finish b)

theorem Partition.loc_eq_iff (P : Partition L M ℓ) (b : Bool) (hi : i < L) (hj : j < M) :
    P.loc b i = j ↔ P.cut b j ≤ i ∧ i < P.cut b (j+1) := by
  obtain ⟨hl,hlo,hhi⟩ := P.locate b i hi
  constructor
  · rintro rfl
    exact ⟨hlo,hhi⟩
  · rintro ⟨hu,hv⟩
    rcases lt_trichotomy (P.loc b i) j with h | h | h
    · have := P.monotone b (show P.loc b i + 1 ≤ j from h) hj.le
      omega
    · exact h
    · have := P.monotone b (show j + 1 ≤ P.loc b i from h) hl.le
      omega

theorem Partition.loc_close (P : Partition L M ℓ) (b : Bool) (hi : i < L)
    (hj : j < L) (hd : Nat.dist i j ≤ ℓ) : P.loc b i ≤ P.loc b j + 1 := by
  obtain ⟨hli,hlo,_⟩ := P.locate b i hi
  obtain ⟨_,_,hhi⟩ := P.locate b j hj
  by_contra! h
  have hh := (P.width b (P.loc b j+1) (by omega)).1
  have ht := P.monotone b (show P.loc b j + 1 + 1 ≤ P.loc b i from h) hli.le
  unfold Nat.dist at hd
  omega


theorem Partition.cell_close (P : Partition L M ℓ) (hp : p ∈ grid L)
    (hq : q ∈ grid L) (b : Bool) (hd : Nat.dist (coord b p) (coord b q) ≤ ℓ) :
    Nat.dist (coord b (P.cell p)) (coord b (P.cell q)) ≤ 1 := by
  have h₁ := P.loc_close b (coord_lt b hp) (coord_lt b hq) hd
  have h₂ := P.loc_close b (coord_lt b hq) (coord_lt b hp) (by rw [Nat.dist_comm]; exact hd)
  simp only [coord_cell,Nat.dist]
  omega

/-- Physical interval box occupied by a cell. -/
def Partition.tile (P : Partition L M ℓ) (c : Point) : Box :=
  ⟨fun b => P.cut b (coord b c), fun b => P.cut b (coord b c+1) - 1⟩

theorem Partition.tile_axis (P : Partition L M ℓ) (hℓ : 0 < ℓ)
    {c : Point} (hc : c ∈ grid M) (b : Bool) :
    ℓ ≤ ((P.tile c).axis b).card ∧ ((P.tile c).axis b).card ≤ ℓ+3 := by
  have := P.width b (coord b c) (coord_lt b hc)
  rw [Box.card_axis]
  simp only [tile]
  omega

theorem Partition.tile_mem (P : Partition L M ℓ) (hℓ : 0 < ℓ)
    {c : Point} (hc : c ∈ grid M) :
    p ∈ (P.tile c).sites ↔ p ∈ grid L ∧ P.cell p = c := by
  have haxis (b : Bool) : coord b p ∈ (P.tile c).axis b ↔
      coord b p < L ∧ coord b (P.cell p) = coord b c := by
    have hv := coord_lt b hc
    have := P.width b (coord b c) hv
    have ht := P.cut_le b (show coord b c + 1 ≤ M from hv)
    simp only [Box.mem_axis,tile,coord_cell]
    constructor
    · intro h
      have hu : coord b p < L := by omega
      exact ⟨hu,(P.loc_eq_iff b hu hv).mpr (by omega)⟩
    · rintro ⟨hu,h⟩
      have := (P.loc_eq_iff b hu hv).mp h
      omega
  rw [Box.mem_sites, Bool.forall_bool,haxis,haxis, grid_mem, Prod.ext_iff]
  simp only [coord, Bool.false_eq_true,↓reduceIte]
  tauto


end

end Paper.DepthGeometry
