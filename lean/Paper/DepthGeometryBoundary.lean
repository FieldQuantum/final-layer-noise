import Paper.DepthGeometryIntervals

/-!
# Covering the allowed outputs and controlling the artificial perimeter
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {L N K ℓ j : ℕ} {P : Partition L (N*K) ℓ} {v p : Point} {f : Face}

theorem onFace_of_shallow (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hp : p ∈ (region P v j).sites) (hf : f.artificial L (region P v j))
    (hd : f.depth (region P v j) p < ℓ) : onFace N K v j f (P.cell p) := by
  refine ⟨(artificial_iff P hℓ hK hv f j).mp hf,?_⟩
  let b := f.normal
  obtain ⟨hpg,hc⟩ := (region_cell P hℓ hK hv).mp hp
  have hcm := Box.mem_axis.mp (Box.mem_sites.mp hc b)
  have hg := coord_lt b (P.cell_mem hpg)
  have hvp := P.locate b _ (coord_lt b hpg)
  rw [← P.coord_cell] at hvp
  have hu := (block_bounds hK (coord_lt b hv) j).2.2.2
  simp only [window] at hcm
  unfold Face.bound
  unfold Face.depth at hd
  split_ifs at hd ⊢
  · change coord b (P.cell p) = upperCell N K (coord b v) j-1
    change P.cut b (upperCell N K (coord b v) j) - 1 - coord b p < ℓ at hd
    by_contra hne
    have hle : coord b (P.cell p)+1 < upperCell N K (coord b v) j := by omega
    have := P.strict b hle hu
    omega
  · change coord b (P.cell p) = lowerCell K (coord b v) j
    change coord b p - P.cut b (lowerCell K (coord b v) j) < ℓ at hd
    by_contra hne
    have hle : lowerCell K (coord b v) j < coord b (P.cell p) := by omega
    have := P.strict b hle hg.le
    omega

theorem eligible_covers (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (Z : Finset Point) (ξ : Record) :
    Covers L ℓ (region P v ξ.j) (eligible P v Z ξ) ξ.I := by
  intro p hp f hf hd
  obtain ⟨hpv,_,hi⟩ := mem_filter.mp hp
  refine ⟨P.incidence f (P.cell p),hi f (onFace_of_shallow hℓ hK hv hpv hf hd),rfl,?_⟩
  have hpg := region_sub_grid P hℓ hK hv ξ.j hpv
  have ht := (P.tile_mem hℓ (P.cell_mem hpg)).mpr ⟨hpg,rfl⟩
  simpa only [Incidence.contains,Partition.incidence,Nat.add_zero] using
    Box.mem_axis.mp (Box.mem_sites.mp ht (!f.normal))



/-- Every artificial incidence accounts for at least `ℓ` sites of the
artificial perimeter. This includes both incidences of a corner. -/
theorem signs_perimeter (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) {D : Finset Point}
    (hD : D ⊆ (window N K v j).sites) :
    (signs P v j D).card * ℓ ≤ perimeter L (region P v j) := by
  unfold signs
  apply (Nat.mul_le_mul_right ℓ card_biUnion_le).trans
  rw [sum_mul]
  apply sum_le_sum
  intro f _
  split
  · apply (Nat.mul_le_mul_right ℓ (card_image_le.trans (face_cells_le f hD))).trans
    exact (region_width P hℓ hK hv j (!f.normal)).1
  · rename_i hf
    have hn : ¬ f.artificial (N*K) (window N K v j) :=
      mt (artificial_iff P hℓ hK hv f j).mpr hf
    simp [filter_eq_empty_iff,onFace,hn]

theorem incidence_perimeter (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) {I : Finset Incidence}
    (hI : I ⊆ incidences P v j) : I.card * ℓ ≤ perimeter L (region P v j) :=
  (Nat.mul_le_mul_right _ (card_le_card hI)).trans
    (signs_perimeter P hℓ hK hv (Subset.refl _))

theorem incidence_eq_on_face {c c' : Point} (hℓ : 0 < ℓ) (hc : c ∈ grid (N*K))
    (hc' : c' ∈ grid (N*K)) (hh : coord f.normal c = coord f.normal c')
    (hi : P.incidence f c = P.incidence f c') : c = c' := by
  have hl := congrArg Incidence.lo hi
  let b := !f.normal
  change P.cut b (coord b c) = P.cut b (coord b c') at hl
  have he : coord b c = coord b c' := by
    rcases lt_trichotomy (coord b c) (coord b c') with h | h | h
    · have := P.strict b h (coord_lt b hc').le
      omega
    · exact h
    · have := P.strict b h (coord_lt b hc).le
      omega
  rw [← line_coord f.normal c,← line_coord f.normal c',hh,he]


end

end Paper.DepthGeometry
