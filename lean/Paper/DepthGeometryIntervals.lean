import Paper.DepthGeometryCounts

/-!
# Physical widths and separation of the side intervals
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {L M N K ℓ j : ℕ} {P : Partition L (N*K) ℓ}
  {v c : Point} {i i' : Incidence} {f : Face}

theorem region_width (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (j : ℕ) (b : Bool) :
    ((window N K v j).axis b).card * ℓ ≤ ((region P v j).axis b).card ∧
    ((region P v j).axis b).card ≤ ((window N K v j).axis b).card * (ℓ+3) := by
  obtain ⟨hl,hm,hu,hn⟩ := block_bounds hK (coord_lt b hv) j
  have h₁ := P.gap b ((hl.trans hm.le).trans hu) hn
  have h₂ := (region_limits P hℓ hK hv b j).2.1
  rw [Box.card_axis,Box.card_axis,h₂]
  change (upperCell N K (coord b v) j - 1 + 1 - lowerCell K (coord b v) j)*ℓ ≤
    P.cut b (upperCell N K (coord b v) j) - P.cut b (lowerCell K (coord b v) j) ∧
    P.cut b (upperCell N K (coord b v) j) - P.cut b (lowerCell K (coord b v) j) ≤
    (upperCell N K (coord b v) j - 1 + 1 - lowerCell K (coord b v) j)*(ℓ+3)
  rw [Nat.sub_add_cancel (show 1 ≤ upperCell N K (coord b v) j by omega)]
  omega

theorem region_wide (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (j : ℕ) (b : Bool) :
    K*ℓ ≤ ((region P v j).axis b).card :=
  (Nat.mul_le_mul_right ℓ (window_width hK hv j b).1).trans
    (region_width P hℓ hK hv j b).1

theorem artificial_iff (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (f : Face) (j : ℕ) :
    f.artificial L (region P v j) ↔ f.artificial (N*K) (window N K v j) := by
  let b := f.normal
  obtain ⟨hl,hm,hu,hn⟩ := block_bounds hK (coord_lt b hv) j
  have hh := (region_limits P hℓ hK hv b j).2.1
  unfold Face.artificial
  split
  · change (region P v j).hi b + 1 < L ↔ upperCell N K (coord b v) j - 1 + 1 < N*K
    rw [hh,Nat.sub_add_cancel (show 1 ≤ upperCell N K (coord b v) j by omega)]
    rcases hn.eq_or_lt with he | he
    · rw [he,P.finish]; simp
    · have hh' := P.strict b he le_rfl
      rw [P.finish] at hh'
      omega
  · change 0 < P.cut b (lowerCell K (coord b v) j) ↔ 0 < lowerCell K (coord b v) j
    rcases Nat.eq_zero_or_pos (lowerCell K (coord b v) j) with he | he
    · rw [he,P.start]
    · have hh' := P.strict b he (by omega)
      omega

theorem incidence_artificial (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hi : i ∈ incidences P v j) : i.face.artificial L (region P v j) := by
  obtain ⟨f,c,_,hf,rfl⟩ := mem_signs.mp hi
  exact (artificial_iff P hℓ hK hv f j).mpr hf.1

theorem incidence_width (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hi : i ∈ incidences P v j) : i.lo + ℓ ≤ i.hi + 1 ∧ i.hi + 1 ≤ i.lo + ℓ + 3 := by
  obtain ⟨f,c,hc,_,rfl⟩ := mem_signs.mp hi
  have := P.width (!f.normal) _ (coord_lt (!f.normal) (window_sub_grid hK hv j hc))
  simp only [Partition.incidence, Partition.tile]
  omega



/-- A tile either abuts the region's end or leaves at least one full cell
of clearance. This holds in both coordinates, including physical sides. -/
theorem tile_limits (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (hc : c ∈ (window N K v j).sites) (b : Bool) :
    ((P.tile c).lo b = (region P v j).lo b ∨
      (region P v j).lo b + ℓ ≤ (P.tile c).lo b) ∧
    ((P.tile c).hi b = (region P v j).hi b ∨
      (P.tile c).hi b + ℓ ≤ (region P v j).hi b) := by
  have hh := block_bounds hK (coord_lt b hv) j
  have h := Box.mem_axis.mp (Box.mem_sites.mp hc b)
  simp only [window] at h
  have hg := coord_lt b (window_sub_grid hK hv j hc)
  have hw := P.width b _ hg
  simp only [Partition.tile, region]
  constructor
  · rcases h.1.eq_or_lt with he | he
    · left; rw [he]
    · right; exact P.strict b he hg.le
  · have ht : coord b c + 1 ≤ upperCell N K (coord b v) j := by omega
    rcases ht.eq_or_lt with he | he
    · left; rw [he]
    · right; have := P.strict b he hh.2.2.2; omega

theorem incidence_limits (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hi : i ∈ incidences P v j) :
    (i.lo = (region P v j).lo (!i.face.normal) ∨
      (region P v j).lo (!i.face.normal) + ℓ ≤ i.lo) ∧
    (i.hi = (region P v j).hi (!i.face.normal) ∨
      i.hi + ℓ ≤ (region P v j).hi (!i.face.normal)) := by
  obtain ⟨f,c,hc,_,rfl⟩ := mem_signs.mp hi
  exact tile_limits P hℓ hK hv hc (!f.normal)

theorem incidence_separation (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hi : i ∈ incidences P v j) (hi' : i' ∈ incidences P v j)
    (hf : i.face = i'.face) (hgap : i.hi + 1 < i'.lo) : i.hi + ℓ + 1 ≤ i'.lo := by
  obtain ⟨f,c,hc,_,rfl⟩ := mem_signs.mp hi
  obtain ⟨f',c',hc',_,rfl⟩ := mem_signs.mp hi'
  change f = f' at hf
  subst f'
  let b := !f.normal
  have h₁ := coord_lt b (window_sub_grid hK hv j hc)
  have h₂ := coord_lt b (window_sub_grid hK hv j hc')
  have hw := P.width b _ h₁
  change P.cut b (coord b c+1) - 1 + 1 < P.cut b (coord b c') at hgap
  change P.cut b (coord b c+1) - 1 + ℓ + 1 ≤ P.cut b (coord b c')
  rcases lt_or_ge (coord b c + 1) (coord b c') with h | h
  · have := P.strict b h h₂.le
    omega
  · have := P.monotone b h h₁
    omega


end

end Paper.DepthGeometry
