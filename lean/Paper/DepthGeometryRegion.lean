import Paper.DepthGeometryRecord

/-!
# Clipped physical rectangles and locality of the first stopping record
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset
open scoped Classical

noncomputable section


variable {N K L ℓ j t d : ℕ} {P : Partition L (N*K) ℓ} {w : ℕ} {v p : Point}
  {X Y Z : Finset Point}

theorem block_bounds (hK : 0 < K) (hw : w < N) (j : ℕ) :
    lowerCell K w j ≤ w*K ∧ w*K < (w+1)*K ∧
    (w+1)*K ≤ upperCell N K w j ∧ upperCell N K w j ≤ N*K := by
  have h := Nat.mul_le_mul_right K (show w+1 ≤ N from hw)
  unfold lowerCell upperCell
  rw [Nat.succ_mul] at h ⊢
  omega

theorem window_axis (hK : 0 < K) (hv : v ∈ grid N) (b : Bool) (j i : ℕ) :
    i ∈ (window N K v j).axis b ↔
    i < N*K ∧ axisDist K (coord b v) i ≤ j := by
  have hh := block_bounds hK (coord_lt b hv) j
  unfold lowerCell upperCell at hh
  simp only [Box.mem_axis,window,lowerCell,upperCell,axisDist]
  omega

theorem mem_window (hK : 0 < K) (hv : v ∈ grid N) :
    p ∈ (window N K v j).sites ↔ p ∈ grid (N*K) ∧ blockDist K v p ≤ j := by
  rw [Box.mem_sites, Bool.forall_bool,window_axis hK hv,window_axis hK hv,grid_mem]
  simp only [coord, Bool.false_eq_true,↓reduceIte,blockDist,max_le_iff]
  tauto

theorem window_sub_grid (hK : 0 < K) (hv : v ∈ grid N) (j : ℕ) :
    (window N K v j).sites ⊆ grid (N*K) := fun _ hp => ((mem_window hK hv).mp hp).1

theorem window_width (hK : 0 < K) (hv : v ∈ grid N) (j : ℕ) (b : Bool) :
    K ≤ ((window N K v j).axis b).card ∧
    ((window N K v j).axis b).card ≤ K + 2*j := by
  have hh := block_bounds hK (coord_lt b hv) j
  simp only [lowerCell,upperCell,Nat.succ_mul] at hh
  simp only [Box.card_axis,window,lowerCell,upperCell,Nat.succ_mul]
  omega

theorem Partition.strict {M : ℕ} (Q : Partition L M ℓ) (b : Bool)
    {i j : ℕ} (hi : i < j) (hj : j ≤ M) : Q.cut b i + ℓ ≤ Q.cut b j :=
  (Q.width b i (hi.trans_le hj)).1.trans (Q.monotone b hi hj)

theorem region_limits (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (b : Bool) (j : ℕ) :
    (region P v j).lo b + ℓ ≤ P.cut b (upperCell N K (coord b v) j) ∧
    (region P v j).hi b + 1 = P.cut b (upperCell N K (coord b v) j) ∧
    (region P v j).hi b < L := by
  obtain ⟨hl,hm,hu,hn⟩ := block_bounds hK (coord_lt b hv) j
  have h := P.strict b ((hl.trans_lt hm).trans_le hu) hn
  have := P.cut_le b hn
  simp only [region]
  omega



theorem region_sub_grid (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (j : ℕ) :
    (region P v j).sites ⊆ grid L := by
  intro p hp
  have hh (b : Bool) := (Box.mem_axis.mp (Box.mem_sites.mp hp b)).2.trans_lt
    (region_limits P hℓ hK hv b j).2.2
  exact grid_mem.mpr ⟨hh true,hh false⟩

theorem Partition.loc_mono {M : ℕ} (Q : Partition L M ℓ) (b : Bool)
    {i k : ℕ} (hi : i ≤ k) (hk : k < L) : Q.loc b i ≤ Q.loc b k := by
  obtain ⟨hu,hl,_⟩ := Q.locate b i (hi.trans_lt hk)
  obtain ⟨_,_,hr⟩ := Q.locate b k hk
  by_contra! h
  exact not_le.mpr hr ((Q.monotone b (show Q.loc b k+1 ≤ Q.loc b i from h) hu.le).trans
    (hl.trans hi))

theorem region_axis (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (b : Bool) {i : ℕ} (hi : i < L) :
    i ∈ (region P v j).axis b ↔ P.loc b i ∈ (window N K v j).axis b := by
  obtain ⟨hl,hm,hu,hn⟩ := block_bounds hK (coord_lt b hv) j
  obtain ⟨hiM,hlo,hhi⟩ := P.locate b i hi
  have hs := region_limits P hℓ hK hv b j
  let l := lowerCell K (coord b v) j
  let u := upperCell N K (coord b v) j
  have hlu : l < u := (hl.trans_lt hm).trans_le hu
  have ho : (region P v j).lo b = P.cut b l := rfl
  have he : (region P v j).hi b + 1 = P.cut b u := hs.2.1
  have hh : 0 < u := Nat.zero_lt_of_lt hlu
  rw [Box.mem_axis,Box.mem_axis]
  change _ ↔ l ≤ P.loc b i ∧ P.loc b i ≤ u-1
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · by_contra! h
      have := P.monotone b (show P.loc b i+1 ≤ l from h) (hlu.le.trans hn)
      omega
    · by_contra! h
      have := P.monotone b (show u ≤ P.loc b i by omega) hiM.le
      omega
  · rintro ⟨h₁,h₂⟩
    have hg := P.monotone b h₁ hiM.le
    have ht := P.monotone b (show P.loc b i+1 ≤ u by omega) (show u ≤ N*K from hn)
    omega



theorem region_cell (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) :
    p ∈ (region P v j).sites ↔ p ∈ grid L ∧ P.cell p ∈ (window N K v j).sites := by
  constructor
  · intro hp
    have hg := region_sub_grid P hℓ hK hv j hp
    exact ⟨hg,Box.mem_sites.mpr fun b => by
      rw [P.coord_cell,← region_axis P hℓ hK hv b (coord_lt b hg)]
      exact Box.mem_sites.mp hp b⟩
  · rintro ⟨hg,hp⟩
    apply Box.mem_sites.mpr
    intro b
    rw [region_axis P hℓ hK hv b (coord_lt b hg),← P.coord_cell]
    exact Box.mem_sites.mp hp b

theorem mem_region (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) :
    p ∈ (region P v j).sites ↔ p ∈ grid L ∧ blockDist K v (P.cell p) ≤ j := by
  rw [region_cell P hℓ hK hv,mem_window hK hv]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,P.cell_mem h.1,h.2⟩⟩

theorem shell_in_region (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hj : 12003 ≤ j) {a : ℕ} (ha : a ≤ 6000) (hp : p ∈ grid L)
    (hs : blockDist K v (P.cell p) = 2*a) : p ∈ (region P v j).sites :=
  (mem_region P hℓ hK hv).mpr ⟨hp,by omega⟩

theorem region_mono (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (ht : t ≤ j) : (region P v t).sites ⊆ (region P v j).sites := by
  intro p hp
  obtain ⟨hg,hh⟩ := (mem_region P hℓ hK hv).mp hp
  exact (mem_region P hℓ hK hv).mpr ⟨hg,hh.trans ht⟩

theorem occupied_sub (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) (X : Finset Point) (j : ℕ) :
    occupied P v X j ⊆ (window N K v j).sites := by
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  exact ((region_cell P hℓ hK hv).mp (mem_inter.mp hp).2).2

theorem record_local (he : X ∩ (region P v j).sites = Y ∩ (region P v j).sites) :
    record P v X j = record P v Y j := by
  simp only [record,occupied,he]

theorem record_restrict (P : Partition L (N*K) ℓ) (v : Point) (X : Finset Point) (j : ℕ) :
    record P v (X ∩ (region P v j).sites) j = record P v X j :=
  record_local (by simp [inter_assoc])

theorem pass_local (he : X ∩ (region P v j).sites = Y ∩ (region P v j).sites) :
    Pass P d v X j ↔ Pass P d v Y j := by
  simp only [Pass,record_local he]



theorem first_local (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (he : X ∩ (region P v j).sites = Y ∩ (region P v j).sites) :
    First P d v X j ↔ First P d v Y j := by
  have hh {t : ℕ} (ht : t ≤ j) : Pass P d v X t ↔ Pass P d v Y t := by
    apply pass_local
    have hsub := region_mono P hℓ hK hv ht
    simpa only [inter_assoc,inter_eq_right.mpr hsub] using
      congrArg (fun D => D ∩ (region P v t).sites) he
  unfold First
  simp only [hh (t := j) le_rfl]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hlt => not_congr (hh hlt.le)

theorem first_restrict (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hv : v ∈ grid N) :
    First P d v (X ∩ (region P v j).sites) j ↔ First P d v X j :=
  first_local hℓ hK hv (by simp [inter_assoc])

theorem mem_signs {D : Finset Point} {i : Incidence} :
    i ∈ signs P v j D ↔
    ∃ f, ∃ c ∈ D, onFace N K v j f c ∧ P.incidence f c = i := by
  simp only [signs, mem_biUnion,mem_faces,true_and,mem_image,mem_filter]
  simp only [and_assoc]

theorem eligible_of_record {ξ : Record} (hX : X ⊆ (region P v ξ.j).sites)
    (hz : Disjoint Z X) (he : record P v X ξ.j = ξ) : X ⊆ eligible P v Z ξ := by
  intro p hp
  refine mem_filter.mpr ⟨hX hp,fun h => disjoint_left.mp hz h hp,?_⟩
  intro f hf
  have hI : signs P v ξ.j (occupied P v X ξ.j) = ξ.I := congrArg Record.I he
  rw [← hI]
  exact mem_signs.mpr ⟨f,P.cell p,mem_image.mpr ⟨p,mem_inter.mpr ⟨hp,hX hp⟩,rfl⟩,hf,rfl⟩

theorem eligible_sub (P : Partition L (N*K) ℓ) (v : Point) (Z : Finset Point) (ξ : Record) :
    eligible P v Z ξ ⊆ (region P v ξ.j).sites := filter_subset _ _


end

end Paper.DepthGeometry
