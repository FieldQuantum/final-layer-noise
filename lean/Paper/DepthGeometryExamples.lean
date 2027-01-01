import Paper.DepthGeometryExact
import Paper.DepthGeometryPositive
import Paper.ShellJointStop
import Paper.ShellJointRecordOne
import Paper.ShellTransferPartition

/-!
# Both stopping branches occur with six thousand required shell hits
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

open Paper.ShellJoint Paper.ShellCut Paper.ShellTransfer

variable {L N K ℓ d j M : ℕ}

/-- Every cell has a physical site at the lower corner of its tile. -/
theorem Partition.realized (P : Partition L M ℓ) (hℓ : 0 < ℓ)
    {c : Point} (hc : c ∈ grid M) : ∃ p ∈ grid L, P.cell p = c := by
  have aux (b : Bool) (k : ℕ) (hk : k < M) :
      P.cut b k < L ∧ P.loc b (P.cut b k) = k := by
    have hlt : P.cut b k < P.cut b (k+1) := by have := (P.width b k hk).1; omega
    have h := hlt.trans_le (P.cut_le b hk)
    exact ⟨h,(P.loc_eq_iff b h hk).mpr ⟨le_rfl,hlt⟩⟩
  obtain ⟨h₁,h₁'⟩ := aux true c.1 (grid_mem.mp hc).1
  obtain ⟨h₂,h₂'⟩ := aux false c.2 (grid_mem.mp hc).2
  exact ⟨(P.cut true c.1,P.cut false c.2),grid_mem.mpr ⟨h₁,h₂⟩,Prod.ext h₁' h₂'⟩

namespace Examples

/-- Use the neighboring block to hit the center's shells while missing
the neighbor's own first shell. The truncated support is interior. -/
def support (P : Partition L (N*K) ℓ) (dense : Bool) : Finset Point :=
  (grid L).filter fun x => blockDist K (1,0) (P.cell x) = 0 ∧
    (dense = true ∨ blockDist K (0,0) (P.cell x) ≤ 12000)

private theorem axis_hit (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hN : 3 ≤ N) (h₁ : 1 ≤ j) (h₂ : j ≤ K)
    {dense : Bool} (h : dense = true ∨ j ≤ 12000) :
    ∃ p ∈ support P dense, P.cell p = (K+j-1,0) ∧
      blockDist K (0,0) (P.cell p) = j := by
  have hn := Nat.mul_le_mul_right K hN
  obtain ⟨p,hp,he⟩ := P.realized hℓ (show (K+j-1,0) ∈ grid (N*K) from
    grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩)
  have hw : blockDist K (1,0) (P.cell p) = 0 := by
    simp only [he,blockDist,axisDist,zero_mul,one_mul]
    omega
  have hv : blockDist K (0,0) (P.cell p) = j := by
    simp only [he,blockDist,axisDist,zero_mul,one_mul]
    omega
  exact ⟨p,mem_filter.mpr ⟨hp,hw,by rw [hv]; exact h⟩,he,hv⟩

private theorem dense_boundary (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hN : 3 ≤ N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    (record P (0,0) (support P true) j).I.Nonempty := by
  have hn := Nat.mul_le_mul_right K hN
  have hv : (0,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  obtain ⟨p,hp,he,hd⟩ := axis_hit P hℓ hN (by omega : 1 ≤ j) (by omega) (Or.inl rfl)
  have hr : p ∈ (region P (0,0) j).sites :=
    (mem_region P hℓ hK hv).mpr ⟨(mem_filter.mp hp).1,hd.le⟩
  have ho : P.cell p ∈ occupied P (0,0) (support P true) j :=
    mem_image.mpr ⟨p,mem_inter.mpr ⟨hp,hr⟩,rfl⟩
  have hf : onFace N K (0,0) j ⟨true,true⟩ (P.cell p) := by
    simp only [onFace,Face.artificial,Face.bound,he,window,upperCell,coord,↓reduceIte,one_mul]
    omega
  exact ⟨_,mem_signs.mpr ⟨_,_,ho,hf,rfl⟩⟩

private theorem sparse_boundary (P : Partition L (N*K) ℓ)
    (hK : 0 < K) (hN : 3 ≤ N) (hj : 12003 ≤ j) :
    (record P (0,0) (support P false) j).I = ∅ := by
  have hv : (0,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨i,hi⟩
  obtain ⟨f,c,hc,hf,_⟩ := mem_signs.mp hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨hg,_,hs⟩ := mem_filter.mp (mem_inter.mp hp).1
  have hb : blockDist K (0,0) (P.cell p) ≤ 12000 := hs.resolve_left (by decide)
  have ht : onFace N K (0,0) (j-1+1) f (P.cell p) := by
    rwa [Nat.sub_add_cancel (by omega)]
  exact onFace_new hK ht ((mem_window hK hv).mpr ⟨P.cell_mem hg,by omega⟩)

/-- A corner block with all six thousand required shell hits, a specified
miss at its neighbor, and either type of first passing record. -/
theorem both_records (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N) (dense : Bool) :
    let Z := fullShell P (1,0) 1
    prescribed P (0,0) Z ∧
      ∃ ξ ∈ records P d (0,0) (Icc 1 6000) Z, (ξ.I.Nonempty ↔ dense = true) := by
  have hv : (0,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have hw : (1,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  refine ⟨⟨(1,0),hw,Or.inr (by simp [side,touch]),1,mem_Icc.mpr (by omega),rfl⟩,?_⟩
  obtain ⟨j,hj⟩ := exists_first P hd hℓ hK hN hv (support P dense)
  let X := support P dense ∩ (region P (0,0) j).sites
  have hz : Disjoint (fullShell P (1,0) 1) X := by
    apply disjoint_left.mpr
    intro x hx hx'
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp (mem_inter.mp hx').1).2.1
    omega
  have he := record_restrict P (0,0) (support P dense) j
  refine ⟨record P (0,0) (support P dense) j,mem_records.mpr ⟨X,?_,?_,?_,hz,?_,he⟩,?_⟩
  · exact inter_subset_left.trans (filter_subset _ _)
  · exact eligible_of_record inter_subset_right hz he
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    obtain ⟨p,hp,_,ht⟩ := axis_hit P hl hN (by omega : 1 ≤ 2*a) (by omega)
      (dense := dense) (Or.inr (by omega))
    have hj' := hj.1
    have hr := (mem_region P hl hk hv (j := j)).mpr
      ⟨(mem_filter.mp hp).1,by omega⟩
    exact ⟨p,mem_inter.mpr ⟨hp,hr⟩,ht⟩
  · exact (first_restrict P hl hk hv).mpr hj
  · cases dense
    · rw [sparse_boundary P hk hN hj.1]
      simp
    · exact iff_of_true (dense_boundary P hl hk hN hj.1 hj.2.1) rfl

open Paper.DepthProof

/-- Both branches occur on the same physical tiling, at a corner of the
grid. Each example has a retained history with at least 91248
disagreements over four consecutive aligned slices. -/
def Witness (P : Partition L (N*K) ℓ) (σ : ℕ → Fin 4) (d : ℕ) (dense : Bool) : Prop :=
  let A := Icc 1 6000
  let Z := fullShell P (1,0) 1
  prescribed P (0,0) Z ∧
    ∃ ξ ∈ records P d (0,0) A Z,
      let V := region P (0,0) ξ.j
      let U := eligible P (0,0) Z ξ
      let J := idle σ L d V ξ.I U
      let ok := allowed P d (0,0) A Z ξ
      (ξ.I.Nonempty ↔ dense = true) ∧
      0 < ShellCut.mass d V.sites U J (backward σ L d V ξ.I) ok ∧
      ∃ S, History V.sites (reverseLayers σ L d V ξ.I) d S ∧
        S 0 ⊆ U \ J ∧ Good d J ok (S d) ∧
        ∀ t, 1 ≤ t → t+3 ≤ d →
          91248 ≤ ∑ i ∈ range 4, disagreements (core L d V).sites (S (t+i))

theorem witness (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    {σ : ℕ → Fin 4} (hσ : Cyclic σ) (dense : Bool) : Witness P σ d dense := by
  have hv : (0,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  obtain ⟨hZ,ξ,hξ,hI⟩ := both_records P hd hℓ hK hN dense
  obtain ⟨hm,S,hh,h₀,hg⟩ := positive_record σ hξ
  refine ⟨hZ,ξ,hξ,hI,hm,S,hh,h₀,hg,?_⟩
  intro t ht hu
  have h := (all_slice_bounds P hd hℓ hK hN hσ hv Subset.rfl hZ hξ S hh h₀ hg).2 t ht hu
  simp only [Nat.card_Icc] at h
  omega

theorem physical_witness (hd : 550 ≤ d) (hN : 3*(ell d+1) ≤ blocks L d)
    {σ : ℕ → Fin 4} (hσ : Cyclic σ) :
    ∃ P : Partition L (blocks L d*cells d) (ell d),
      NoSplit P (σ (d-1)) ∧ ∀ dense, Witness P σ d dense := by
  obtain ⟨P,hP⟩ := partition_exists hd hN (σ (d-1))
  exact ⟨P,hP,witness P hd rfl rfl (by omega) hσ⟩

theorem ell_ceiling (d : ℕ) : ell d = ⌈12*(d:ℝ)/5⌉₊ := by
  obtain ⟨hlo,hhi⟩ := ell_bounds d
  apply le_antisymm
  · have hl : (5:ℝ)*ell d < 12*d + 5 := by exact_mod_cast hhi
    have h₁ := Nat.le_ceil (12*(d:ℝ)/5)
    have h₂ : (ell d:ℝ) < (⌈12*(d:ℝ)/5⌉₊:ℝ)+1 := by linarith
    have h₃ : ell d < ⌈12*(d:ℝ)/5⌉₊+1 := by exact_mod_cast h₂
    omega
  · have hu : 12*(d:ℝ) ≤ 5*ell d := by exact_mod_cast hlo
    exact Nat.ceil_le.mpr (by linarith)

theorem side_length_550 : cells 550 * ell 550 = 243936000 := by decide

theorem witness550 {σ : ℕ → Fin 4} (hσ : Cyclic σ) :
    ∃ P : Partition 967450730400 (blocks 967450730400 550*cells 550) (ell 550),
      NoSplit P (σ (550-1)) ∧ ∀ dense, Witness P σ 550 dense :=
  physical_witness (by decide) (by decide) hσ

end Examples

end

end Paper.DepthGeometry
