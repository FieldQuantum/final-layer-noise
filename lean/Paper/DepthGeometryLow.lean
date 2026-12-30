import Paper.DepthGeometryExactRetention

/-!
# The shell bound need not hold on a single aligned slice
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.DepthProof Paper.ShellJoint Paper.ShellCut Paper.SwapScheduleConcrete
open Paper.ShellTransfer Paper.CycleCircuit
open scoped Classical

namespace Examples

variable {L N K ℓ d j : ℕ} {P : Partition L (N*K) ℓ} {σ : ℕ → Fin 4}
  {V : Box} {I : Finset Incidence} {p : Point}

/-- Place a site in the first assigned shell and on the physical end
line unpaired by the final odd matching. -/
theorem end_site (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 2 ≤ K) (hN : 3 ≤ N) :
    ∃ p ∈ grid L, p.2 = 0 ∧ blockDist K (0,0) (P.cell p) = 2 ∧
      blockDist K (1,0) (P.cell p) = 0 := by
  have hn := Nat.mul_le_mul_right K hN
  have aux (b : Bool) (k : ℕ) (hk : k < N*K) :
      P.cut b k < L ∧ P.loc b (P.cut b k) = k := by
    have hlt : P.cut b k < P.cut b (k+1) := by have := (P.width b k hk).1; omega
    have h := hlt.trans_le (P.cut_le b hk)
    exact ⟨h,(P.loc_eq_iff b h hk).mpr ⟨le_rfl,hlt⟩⟩
  obtain ⟨hx,hx'⟩ := aux true (K+1) (by omega)
  obtain ⟨hy,hy'⟩ := aux false 0 (by omega)
  refine ⟨(P.cut true (K+1),P.cut false 0),grid_mem.mpr ⟨hx,hy⟩,P.start _ ,?_⟩
  simp only [Partition.cell,blockDist,axisDist,hx',hy',zero_mul,one_mul]
  omega

theorem singleton_record (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N) :
    let Z := fullShell P (1,0) 1
    prescribed P (0,0) Z ∧ ∃ ξ ∈ records P d (0,0) {1} Z, ξ.I = ∅ ∧
      ∃ p, p.2 = 0 ∧ allowed P d (0,0) {1} Z ξ {p} := by
  have hv : (0,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have hw : (1,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨p,hg,hp,hs,hm⟩ := end_site P hl (by omega) hN
  let ξ := record P (0,0) {p} 12003
  have hr : p ∈ (region P (0,0) 12003).sites :=
    (mem_region P hl hk hv).mpr ⟨hg,by omega⟩
  have hi : Interior N K (0,0) 12003 (P.cell p) :=
    shell_interior hk hv le_rfl (P.cell_mem hg) (a := 1) (by decide) hs
  have hI : ξ.I = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,h⟩
    obtain ⟨f,c,hc,hf,_⟩ := mem_signs.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
    obtain rfl := mem_singleton.mp (mem_inter.mp hq).1
    exact hi.2 f hf
  have hz : Disjoint (fullShell P (1,0) 1) {p} := by
    rw [disjoint_singleton_right]
    intro h
    have := (mem_filter.mp h).2
    omega
  have ha : allowed P d (0,0) {1} (fullShell P (1,0) 1) ξ {p} := by
    have he : record P (0,0) {p} ξ.j = ξ := rfl
    refine ⟨eligible_of_record (singleton_subset_iff.mpr hr) hz he,?_,hz,?_,he⟩
    · intro a h
      obtain rfl := mem_singleton.mp h
      exact ⟨p,mem_singleton_self _,hs⟩
    · change First P d (0,0) {p} 12003
      exact ⟨le_rfl,by omega,Or.inl hI,fun t ht ht' => absurd ht' (not_lt.mpr ht)⟩
  exact ⟨⟨(1,0),hw,Or.inr (by simp [side,touch]),1,mem_Icc.mpr (by omega),rfl⟩,
    ξ,mem_records.mpr ⟨{p},singleton_subset_iff.mpr hg,ha⟩,hI,p,hp,ha⟩

theorem prefix_flow {W : Labels} {E : Layers} {S : ℕ → Labels} {n : ℕ}
    {a : Labels → ℝ} (h : History W E n S) (he : ∀ i, Internal W (E i))
    (ha : ∀ T ∈ W.powerset, 0 ≤ a T) (h₀ : 0 < a (S 0)) :
    0 < flowList W (through E n) a (S n) := by
  induction n with
  | zero => simpa [through,flowList] using h₀
  | succ n ih =>
    rw [through_succ,flowList_append,flow_value (he n) _ (h.inside _ le_rfl)]
    have hpos := mul_pos (ih (h.truncate (Nat.le_succ _))) (h.move n (Nat.lt_succ_self n))
    exact hpos.trans_le (single_le_sum
      (fun T hT => mul_nonneg (flowList_nonneg _ ha T hT)
        (DepthProof.kernel_nonneg (E n) T (h.inside (n+1) le_rfl)))
      (h.inside n (Nat.le_succ n)))

/-- The low slice is aligned, lies on a positive physical history and
satisfies the exact restricted coefficient test at the same terminal label. -/
def LowSlice (P : Partition L (N*K) ℓ) (σ : ℕ → Fin 4) (d : ℕ) : Prop :=
  let Z := fullShell P (1,0) 1
  prescribed P (0,0) Z ∧
    ∃ ξ ∈ records P d (0,0) {1} Z,
      let V := region P (0,0) ξ.j
      let U := eligible P (0,0) Z ξ
      let J := idle σ L d V ξ.I U
      let ok := allowed P d (0,0) {1} Z ξ
      let R := core L d V
      ∃ S, History V.sites (reverseLayers σ L d V ξ.I) d S ∧
        S 0 ⊆ U \ J ∧ Good d J ok (S d) ∧
        0 < flowList V.sites (backward σ L d V ξ.I) (seedPts V.sites (U \ J)) (S d) ∧
        Aligned R.sites (S 1) (σ (d-1)) ∧
        (disagreements R.sites (S 1) : ℝ) < 379/100 ∧
        (∀ t, 1 ≤ t → t+3 ≤ d → 16 ≤ ∑ i ∈ range 4, disagreements R.sites (S (t+i))) ∧
        ∃ (F : Family L d ℓ (Fin 1)) (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ),
          F.V 0 = V ∧ F.A 0 = U ∧ F.I 0 = ξ.I ∧
          let C := F.cut σ hw
          ∃ h : Nonempty C.Wire,
            ∃ A ∈ retainedLabels (C.inputCoeff univ (F.Accept (fun _ => ok)) h ∅),
              A.image C.point = S d

theorem low_slice (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hσ : Cyclic σ) (hlast : σ (d-1) = 1) : LowSlice P σ d := by
  let Z := fullShell P (1,0) 1
  have hv : (0,0) ∈ grid N := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hd' : 4 ≤ d := by omega
  obtain ⟨hZ,ξ,hξ,hI,p,hp,hX⟩ := singleton_record P hd hℓ hK hN
  let V := region P (0,0) ξ.j
  let U := eligible P (0,0) Z ξ
  let J := idle σ L d V ξ.I U
  let ok := allowed P d (0,0) {1} Z ξ
  let E := reverseLayers σ L d V ξ.I
  have hV : V.sites ⊆ grid L := region_sub_grid P hl hk hv ξ.j
  have hwide : 2 ≤ (V.axis false).card :=
    (by omega : 2 ≤ d*2+200).trans (record_wide P hd hℓ hK hv ξ.j false)
  have hpU : p ∈ U := hX.1 (mem_singleton_self _)
  have hpV : p ∈ V.sites := eligible_sub _ _ _ _ hpU
  have hpJ : p ∉ J := by
    intro h
    apply idle_not_active hσ hd' hV hwide h
    exact mem_active.mpr ⟨hpV,by simp [hI]⟩
  have he : ∀ i, Internal V.sites (E i) := reverseLayers_internal _ _ _ _ _
  have hh : History V.sites E 1 (fun _ => {p}) := by
    refine ⟨fun _ _ => mem_powerset.mpr (singleton_subset_iff.mpr hpV),?_⟩
    intro i hi
    obtain rfl := (show i = 0 by omega)
    rw [constant_kernel (he 0) hpV (first_unpaired hlast hV hp ξ.I)]
    exact zero_lt_one
  obtain ⟨S,hS,hs,hpS⟩ := complete_prefix hh he (show 1 ≤ d by omega)
  have hs₀ : S 0 ⊆ U \ J := by
    rw [hs 0 (by decide)]
    exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hpU,hpJ⟩)
  have hg : Good d J ok (S d) :=
    ⟨{p},hX,fun x hx => ⟨x,hpS (mem_sdiff.mp hx).1,fun _ => by simp⟩⟩
  refine ⟨hZ,ξ,hξ,S,hS,hs₀,hg,?_,?_,?_,?_,?_⟩
  · rw [← through_reverseLayers]
    exact prefix_flow hS he (fun _ _ => seedPts_nonneg _ _ _)
      (by rw [seedPts,if_pos hs₀]; positivity)
  · apply history_aligned hS hV (by omega : 0 < d)
    intro x hx
    exact mem_active.mpr ⟨core_sub _ _ _ hx,by simp [hI]⟩
  · rw [hs 1 le_rfl]
    have hu : (disagreements (core L d V).sites {p} : ℝ) ≤ 3 := by
      exact_mod_cast singleton_changes hp (core L d V).sites
    exact hu.trans_lt (by norm_num)
  · intro t ht ht'
    have ha : ({1} : Finset ℕ) ⊆ Icc 1 6000 := singleton_subset_iff.mpr (mem_Icc.mpr (by omega))
    have h := (all_slice_bounds P hd hℓ hK hN hσ hv ha hZ hξ S hS hs₀ hg).2 t ht ht'
    simp only [card_singleton] at h
    omega
  · let F : Family L d ℓ (Fin 1) := {
      V := fun _ => V
      A := fun _ => U
      I := fun _ => ξ.I
      hV := fun _ => hV
      hA := fun _ => eligible_sub _ _ _ _
      hc := fun _ => eligible_covers P hl hk hv Z ξ
      sep := fun i j hij => (hij (Subsingleton.elim i j)).elim }
    have hw := hσ.remaining_clearance hd (by omega : 12*d ≤ 5*ℓ)
    exact ⟨F,hw,rfl,rfl,rfl,cut_retains F hσ hw hd' hI hwide ok hX hpU
      (S d) (mem_powerset.mp (hS.inside d le_rfl)) (hpS (mem_singleton_self _))⟩

/-- A concrete admissible side length and cyclic schedule at depth 550.
The first aligned slice has fewer than 3.79 disagreements but every
four consecutive aligned slices contribute at least sixteen. -/
theorem low_slice_550 :
    ∃ σ, Cyclic σ ∧ ∃ P : Partition 967450730400 (blocks 967450730400 550*cells 550)
      (ell 550), NoSplit P (σ (550-1)) ∧ LowSlice P σ 550 := by
  let σ := ending (Equiv.refl (Fin 4)) 1 550
  have hσ : Cyclic σ := ending_cyclic _ _ _
  have hn : 3*(ell 550+1) ≤ blocks 967450730400 550 := by decide
  obtain ⟨P,hP⟩ := partition_exists (by decide : 550 ≤ 550) hn (σ (550-1))
  exact ⟨σ,hσ,P,hP,low_slice P (by decide) rfl rfl (by omega) hσ
    (ending_last (Equiv.refl (Fin 4)) 1 550)⟩

end Examples

end

end Paper.DepthGeometry
