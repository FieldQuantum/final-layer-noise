import Paper.DepthGeometryBoundary

/-!
# Occupied boundary cells, corner multiplicities and growth across radii
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

def boundaryCells (N K : ℕ) (v : Point) (j : ℕ) (D : Finset Point) : Finset Point :=
  D.filter fun c => ∃ f, onFace N K v j f c

def axisBoundary (N K : ℕ) (v : Point) (j : ℕ) (D : Finset Point) (b : Bool) : Finset Point :=
  D.filter fun c => ∃ f, f.normal = b ∧ onFace N K v j f c

variable {L N K ℓ j : ℕ} {P : Partition L (N*K) ℓ} {v p c : Point}
  {D X : Finset Point}

theorem boundary_le_signs (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (hD : D ⊆ (window N K v j).sites) :
    (boundaryCells N K v j D).card ≤ (signs P v j D).card := by
  letI : Inhabited Face := ⟨⟨true,true⟩⟩
  have hh : ∀ c ∈ boundaryCells N K v j D, ∃ f, onFace N K v j f c :=
    fun _ h => (mem_filter.mp h).2
  choose! f hf using hh
  refine card_le_card_of_injOn (fun c => P.incidence (f c) c) ?_ ?_
  · intro c hc
    exact mem_signs.mpr ⟨f c,c,(mem_filter.mp hc).1,hf c hc,rfl⟩
  · intro c hc c' hc' he
    have heq : f c = f c' := congrArg Incidence.face he
    have hfc := hf c hc
    rw [heq] at hfc
    dsimp only at he
    rw [heq] at he
    exact incidence_eq_on_face hℓ (window_sub_grid hK hv j (hD (mem_filter.mp hc).1))
      (window_sub_grid hK hv j (hD (mem_filter.mp hc').1))
      (hfc.2.trans (hf c' hc').2.symm) he

theorem boundary_axes (N K : ℕ) (v : Point) (j : ℕ) (D : Finset Point) :
    boundaryCells N K v j D =
      axisBoundary N K v j D true ∪ axisBoundary N K v j D false := by
  ext c
  simp only [boundaryCells,axisBoundary,mem_filter,mem_union]
  constructor
  · rintro ⟨hc,f,hf⟩
    cases h : f.normal
    · exact Or.inr ⟨hc,f,h,hf⟩
    · exact Or.inl ⟨hc,f,h,hf⟩
  · rintro (⟨hc,f,_,hf⟩|⟨hc,f,_,hf⟩) <;> exact ⟨hc,f,hf⟩

theorem boundary_corners (N K : ℕ) (v : Point) (j : ℕ) (D : Finset Point) :
    (axisBoundary N K v j D true ∩ axisBoundary N K v j D false).card ≤ 4 := by
  let R := window N K v j
  let ends := fun b => ({R.lo b,R.hi b} : Finset ℕ)
  have hi (b : Bool) (c : Point) (hc : c ∈ axisBoundary N K v j D b) :
      coord b c ∈ ends b := by
    obtain ⟨f,rfl,hf⟩ := (mem_filter.mp hc).2
    rw [hf.2]
    simp only [ends,R,Face.bound,mem_insert,mem_singleton]
    split <;> simp
  have hs : axisBoundary N K v j D true ∩ axisBoundary N K v j D false ⊆
      ends true ×ˢ ends false := fun c hc =>
    mem_product.mpr ⟨hi true c (mem_inter.mp hc).1,hi false c (mem_inter.mp hc).2⟩
  apply (card_le_card hs).trans
  rw [card_product]
  exact Nat.mul_le_mul card_le_two card_le_two



theorem onFace_unique (hK : 2 ≤ K) (hv : v ∈ grid N)
    {f g : Face} (hf : onFace N K v j f c) (hg : onFace N K v j g c)
    (he : f.normal = g.normal) : f = g := by
  obtain ⟨b,f⟩ := f
  obtain ⟨b',g⟩ := g
  change b = b' at he
  subst b'
  have hs := (window_width (by omega : 0 < K) hv j b).1
  rw [Box.card_axis] at hs
  have hh := hf.2.symm.trans hg.2
  cases f <;> cases g <;> simp only [Face.bound,Bool.false_eq_true,↓reduceIte] at hh ⊢ <;> omega

theorem signs_axes (P : Partition L (N*K) ℓ) (hK : 2 ≤ K) (hv : v ∈ grid N)
    (j : ℕ) (D : Finset Point) :
    (signs P v j D).card ≤
      (axisBoundary N K v j D true).card + (axisBoundary N K v j D false).card := by
  let T := fun b => ({b} : Finset Bool) ×ˢ axisBoundary N K v j D b
  have hh (i : Incidence) (hi : i ∈ signs P v j D) :
      ∃ c ∈ D, onFace N K v j i.face c ∧ P.incidence i.face c = i := by
    obtain ⟨f,c,hc,hf,rfl⟩ := mem_signs.mp hi
    exact ⟨c,hc,hf,rfl⟩
  choose! c hc hf he using hh
  have hs : (signs P v j D).card ≤ (T true ∪ T false).card := by
    refine card_le_card_of_injOn (fun i => (i.face.normal,c i)) ?_ ?_
    · intro i hi
      have hm : (i.face.normal,c i) ∈ T i.face.normal :=
        mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨hc i hi,i.face,rfl,hf i hi⟩⟩
      change (i.face.normal,c i) ∈ T true ∪ T false
      cases heq : i.face.normal
      · rw [heq] at hm; exact mem_union_right _ hm
      · rw [heq] at hm; exact mem_union_left _ hm
    · intro i hi k hk hik
      obtain ⟨hn,hc'⟩ := Prod.mk.inj hik
      have hfi := hf i hi
      rw [hc'] at hfi
      have heq := onFace_unique hK hv hfi (hf k hk) hn
      have hie := he i hi
      rw [hc',heq,he k hk] at hie
      exact hie.symm
  simpa only [T,card_product,card_singleton,one_mul] using hs.trans (card_union_le _ _)


theorem signs_cost (P : Partition L (N*K) ℓ) (hK : 2 ≤ K) (hv : v ∈ grid N)
    (j : ℕ) (D : Finset Point) :
    (signs P v j D).card ≤ 2 * (boundaryCells N K v j D).card ∧
    (signs P v j D).card ≤ (boundaryCells N K v j D).card + 4 := by
  rw [boundary_axes]
  have hs := signs_axes P hK hv j D
  have hc := boundary_corners N K v j D
  have he := card_union_add_card_inter (axisBoundary N K v j D true) (axisBoundary N K v j D false)
  have hh := card_le_card (show axisBoundary N K v j D true ∩ axisBoundary N K v j D false ⊆
      axisBoundary N K v j D true ∪ axisBoundary N K v j D false from
      inter_subset_left.trans subset_union_left)
  omega



/-- A boundary cell on an artificial side is a newly entered cell. -/
theorem onFace_new (hK : 0 < K) {f : Face} (h : onFace N K v (j+1) f c) :
    c ∉ (window N K v j).sites := by
  intro hc
  have hm := Box.mem_axis.mp (Box.mem_sites.mp hc f.normal)
  simp only [onFace, Face.artificial, Face.bound, window, lowerCell, upperCell] at h
  simp only [window, lowerCell, upperCell] at hm
  have hpos : 0 < (coord f.normal v + 1)*K := Nat.mul_pos (Nat.succ_pos (coord f.normal v)) hK
  split_ifs at h <;> omega

theorem occupied_mono (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (X : Finset Point) {t : ℕ} (ht : t ≤ j) :
    occupied P v X t ⊆ occupied P v X j := by
  apply image_subset_image
  exact inter_subset_inter (Subset.refl _) (region_mono P hℓ hK hv ht)

theorem occupied_growth (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (X : Finset Point) (j : ℕ) :
    (boundaryCells N K v (j+1) (occupied P v X (j+1))).card ≤
      (occupied P v X (j+1)).card - (occupied P v X j).card := by
  have hs := occupied_mono P hℓ hK hv X (show j ≤ j+1 by omega)
  rw [← card_sdiff hs]
  apply card_le_card
  intro c hc
  obtain ⟨h₁,f,hf⟩ := mem_filter.mp hc
  exact mem_sdiff.mpr ⟨h₁, fun hmem => onFace_new hK hf (occupied_sub P hℓ hK hv X j hmem)⟩

theorem record_growth (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 2 ≤ K) (hv : v ∈ grid N) (X : Finset Point) (j : ℕ) :
    let B := (record P v X (j+1)).I.card
    let δ := (occupied P v X (j+1)).card - (occupied P v X j).card
    B ≤ 2*δ ∧ B ≤ δ+4 := by
  have h := occupied_growth P hℓ (by omega) hv X j
  have hh := signs_cost P hK hv (j+1) (occupied P v X (j+1))
  exact ⟨hh.1.trans (Nat.mul_le_mul_left _ h),hh.2.trans (Nat.add_le_add_right h _)⟩


end

end Paper.DepthGeometry
