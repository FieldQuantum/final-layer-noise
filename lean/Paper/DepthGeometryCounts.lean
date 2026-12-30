import Paper.DepthGeometryRegion

/-!
# The number of possible boundary incidences and populations
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical
variable {N K L ℓ j : ℕ} {P : Partition L (N*K) ℓ} {v : Point} {X D E : Finset Point}

theorem signs_mono (he : D ⊆ E) :
    signs P v j D ⊆ signs P v j E := by
  intro i hi
  obtain ⟨f,c,hc,hf,h⟩ := mem_signs.mp hi
  exact mem_signs.mpr ⟨f,c,he hc,hf,h⟩

theorem record_incidence_sub (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (X : Finset Point) (j : ℕ) :
    (record P v X j).I ⊆ incidences P v j :=
  signs_mono (occupied_sub P hℓ hK hv X j)

theorem face_cells_le (f : Face) (hd : D ⊆ (window N K v j).sites) :
    (D.filter (onFace N K v j f)).card ≤ ((window N K v j).axis (!f.normal)).card := by
  refine card_le_card_of_injOn (coord (!f.normal)) ?_ ?_
  · intro c hc
    exact Box.mem_sites.mp (hd (mem_filter.mp hc).1) _
  · intro c hc c' hc' he
    have hn := (mem_filter.mp hc).2.2.trans (mem_filter.mp hc').2.2.symm
    rw [← line_coord f.normal c, ← line_coord f.normal c', hn, he]

theorem card_faces : faces.card = 4 := by decide

theorem incidences_card (P : Partition L (N*K) ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hj : j ≤ 49*K/100) : (incidences P v j).card ≤ 9*K := by
  have hface (f : Face) (_ : f ∈ faces) :
      (((window N K v j).sites.filter (onFace N K v j f)).image (P.incidence f)).card ≤
      2*K := by
    apply card_image_le.trans
    apply (face_cells_le f (Subset.refl _)).trans
    have := (window_width hK hv j (!f.normal)).2
    omega
  have hh := card_biUnion_le.trans (sum_le_sum hface)
  rw [sum_const,card_faces,smul_eq_mul] at hh
  exact hh.trans (by omega)

theorem window_card (hK : 0 < K) (hv : v ∈ grid N)
    (hj : j ≤ 49*K/100) : (window N K v j).sites.card ≤ 4*K^2 := by
  have h (b : Bool) : ((window N K v j).axis b).card ≤ 2*K := by
    have := (window_width hK hv j b).2
    omega
  rw [Box.card_sites]
  exact (Nat.mul_le_mul (h true) (h false)).trans_eq (by ring)

theorem record_zero (P : Partition L (N*K) ℓ) (v : Point) (X : Finset Point) (j : ℕ)
    (he : (record P v X j).I = ∅) : (record P v X j).k = 0 := if_pos he

theorem record_positive (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (X : Finset Point) (hj : j ≤ 49*K/100)
    (hne : (record P v X j).I ≠ ∅) :
    1 ≤ (record P v X j).k ∧ (record P v X j).k ≤ 4*K^2 := by
  have he : (record P v X j).k = (occupied P v X j).card := if_neg hne
  rw [he]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨_,c,hc,_⟩ := mem_signs.mp hi
  exact ⟨card_pos.mpr ⟨c,hc⟩,
    (card_le_card (occupied_sub P hℓ hK hv X j)).trans (window_card hK hv hj)⟩


end

end Paper.DepthGeometry
