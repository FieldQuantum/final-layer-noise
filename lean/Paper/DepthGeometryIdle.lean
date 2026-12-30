import Paper.DepthGeometryRelease
import Paper.ShellCutGeometry
import Paper.CycleCircuit

/-!
# Untouched sites at the final matching
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellCut Paper.CycleCircuit

variable {V : Box} {L d t : ℕ} {A : Finset Point} {I : Finset Incidence}
  {p q : Point} {σ : ℕ → Fin 4}

theorem active_time (σ : ℕ → Fin 4) {s : ℕ} (hs : s ≤ t) (ht : t ≤ d) (V : Box)
    (I : Finset Incidence) :
    active V I (remaining σ d s) ⊆ active V I (remaining σ d t) := by
  rw [remaining_add σ hs ht]
  exact active_mono fun _ => Nat.le_add_left _ _

theorem active_after (ht : t < d) (hp : p ∈ active V I (remaining σ d t))
    (hq : q ∈ V.sites) (h : Reach (step (σ t)) p q) :
    q ∈ active V I (remaining σ d (t+1)) := by
  rw [remaining_step σ ht] at hp
  exact active_forward hp hq h

theorem layer_in_backward (ht : t < d) {e : Edge} (he : e ∈ layers σ L d V I t) :
    e ∈ backward σ L d V I :=
  mem_backward.mpr ⟨t,ht,mem_layers.mp he⟩

private theorem idle_inc (hp : p ∈ idle σ L d V I A) (hV : V.sites ⊆ grid L)
    (ht : t < d) (hq : q ∈ active V I (remaining σ d (t+1)))
    (hinc : inc (fixedAxis (σ t)) q ∈ active V I (remaining σ d (t+1)))
    (hpar : coord (!(fixedAxis (σ t))) q % 2 = (σ t).val % 2)
    (he : p = q ∨ p = inc (fixedAxis (σ t)) q) : False := by
  have hh := layer_in_backward ht ((mem_layers_iff hV).mpr ⟨hq,hinc,rfl,hpar⟩)
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hp).2 _ hh
  exact he.elim h₁ h₂

/-- Every site of a nondegenerate rectangle belongs to one internal horizontal edge. -/
theorem row_neighbor (hw : 2 ≤ (V.axis false).card) (hp : p ∈ V.sites) :
    ∃ q ∈ V.sites, inc true q ∈ V.sites ∧ (p = q ∨ p = inc true q) := by
  have hr := Box.mem_sites.mp hp true
  have hc : V.lo false ≤ coord false p ∧ coord false p ≤ V.hi false :=
    Box.mem_axis.mp (Box.mem_sites.mp hp false)
  rw [Box.card_axis] at hw
  by_cases h : coord false p < V.hi false
  · exact ⟨p,hp,Box.mem_line.mpr ⟨hr,Box.mem_axis.mpr ⟨by simp only [Bool.not_true]; omega,h⟩⟩,Or.inl rfl⟩
  · let q := atLine true (coord true p) (coord false p-1)
    have hq : q ∈ V.sites := Box.mem_line.mpr ⟨hr,Box.mem_axis.mpr ⟨by simp only [Bool.not_true]; omega,by simp only [Bool.not_true]; omega⟩⟩
    have he : inc true q = p := by
      unfold q
      rw [inc_line,Nat.sub_add_cancel (by omega)]
      exact line_coord true p
    exact ⟨q,hq,he.symm ▸ hp,Or.inr he.symm⟩



theorem idle_not_active (hσ : Cyclic σ) (hd : 4 ≤ d) (hV : V.sites ⊆ grid L)
    (hw : 2 ≤ (V.axis false).card) (hp : p ∈ idle σ L d V I A) :
    p ∉ active V I (remaining σ d (d-4)) := by
  intro hact
  obtain ⟨q,hq,hq',he⟩ := row_neighbor hw (active_subset _ _ _ hact)
  let m : Fin 4 := ⟨coord false q % 2,by omega⟩
  have hfix : fixedAxis m = true := by simp [fixedAxis,m]; omega
  obtain ⟨j,hj,_,hjd,hσj⟩ :=
    matching_occurs hσ (show d-4+4 ≤ d by omega) m
  have hnow := active_time σ hj hjd.le V I hact
  have hfix' : fixedAxis (σ j) = true := by rw [hσj,hfix]
  have hr := fixed_reach (σ j) q
  rw [hfix'] at hr
  have hpair : q ∈ active V I (remaining σ d (j+1)) ∧
      inc true q ∈ active V I (remaining σ d (j+1)) := by
    rcases he with rfl | rfl
    · exact ⟨active_time σ (Nat.le_succ j) hjd _ _ hnow, active_after hjd hnow hq' hr⟩
    · exact ⟨active_after hjd hnow hq hr.symm, active_time σ (Nat.le_succ j) hjd _ _ hnow⟩
  apply idle_inc hp hV hjd hpair.1
  · rw [hfix']; exact hpair.2
  · rw [hfix',hσj]
    simp [m]
  · rw [hfix']; exact he



theorem line_in_grid {b : Bool} {i j : ℕ} (hi : i < L) (hj : j < L) :
    atLine b i j ∈ grid L := by
  cases b <;> exact grid_mem.mpr (by simp [atLine,hi,hj])

/-- If no final gate crosses the rectangle, any untouched output lies at
an unpaired physical endpoint of the final matching. -/
theorem idle_endpoint (hd : 0 < d) (hV : V.sites ⊆ grid L)
    (hlast : Aligned (grid L) V.sites (σ (d-1)))
    (hp : p ∈ idle σ L d V I A) (hpv : p ∈ V.sites) :
    coord (!(fixedAxis (σ (d-1)))) p ∈ ({0,L-1} : Finset ℕ) := by
  let b := fixedAxis (σ (d-1))
  have hg := hV hpv
  have hi := coord_lt b hg
  have hj := coord_lt (!b) hg
  have ht : d-1 < d := by omega
  have hl : active V I (remaining σ d (d-1+1)) = V.sites := by
    rw [Nat.sub_add_cancel hd,remaining_end,active_zero]
  change coord (!b) p ∈ ({0,L-1} : Finset ℕ)
  by_contra hm
  simp only [mem_insert,mem_singleton] at hm
  by_cases he : coord (!b) p % 2 = (σ (d-1)).val % 2
  · have hq : inc b p ∈ grid L := line_in_grid hi (by omega)
    have hqv : inc b p ∈ V.sites := (hlast p hg hq he).mp hpv
    exact idle_inc hp hV ht (hl.symm ▸ hpv) (hl.symm ▸ hqv) he (Or.inl rfl)
  · let q := atLine b (coord b p) (coord (!b) p - 1)
    have hq : q ∈ grid L := line_in_grid hi (by omega)
    have hqp : inc b q = p := by
      unfold q
      rw [inc_line,Nat.sub_add_cancel (by omega),line_coord]
    have hpar : coord (!b) q % 2 = (σ (d-1)).val % 2 := by
      simp only [q,coord_other]
      omega
    have hqv : q ∈ V.sites :=
      (hlast q hq (hqp.symm ▸ hg : inc b q ∈ grid L) hpar).mpr
        (hqp.symm ▸ hpv : inc b q ∈ V.sites)
    exact idle_inc hp hV ht (hl.symm ▸ hqv) (by rw [hl]; exact hqp.symm ▸ hpv)
      hpar (Or.inr hqp.symm)



theorem Face.shallow_not_end {f : Face} (hf : f.artificial L V)
    (hV : V.sites ⊆ grid L) (hw : 3 ≤ (V.axis f.normal).card)
    (hp : p ∈ V.sites) (hd : f.depth V p < 2) :
    coord f.normal p ∉ ({0,L-1} : Finset ℕ) := by
  have h := Box.mem_axis.mp (Box.mem_sites.mp hp f.normal)
  have hi : V.hi f.normal < L := by
    have hm : V.hi f.normal ∈ V.axis f.normal := Box.mem_axis.mpr ⟨by omega,le_rfl⟩
    have := coord_lt f.normal (hV (Box.mem_line.mpr
      ⟨hm,Box.mem_sites.mp hp (!f.normal)⟩))
    simpa only [coord_line] using this
  rw [Box.card_axis] at hw
  simp only [mem_insert,mem_singleton]
  unfold Face.depth at hd
  unfold Face.artificial at hf
  split_ifs at hd hf <;> omega

theorem idle_shallow (hσ : Cyclic σ) (hd : 4 ≤ d) (hV : V.sites ⊆ grid L)
    (hw : 2 ≤ (V.axis false).card) (hp : p ∈ idle σ L d V I A) (hpv : p ∈ V.sites) :
    ∃ i ∈ I, i.face.depth V p < 2 := by
  have hn := idle_not_active hσ hd hV hw hp
  rw [mem_active] at hn
  have hh : ¬ ∀ i ∈ I, ¬ i.omits V (remaining σ d (d-4)) p := fun h => hn ⟨hpv,h⟩
  push_neg at hh
  obtain ⟨i,hi,h⟩ := hh
  have hc := hσ.period (d-4) i.face.normal
  rw [Nat.sub_add_cancel hd] at hc
  exact ⟨i,hi,h.1.trans_eq hc⟩

/-- The last four matchings and the aligned final cuts leave at most four
untouched wires per occupied boundary incidence, including corner cells. -/
theorem idle_bound (hσ : Cyclic σ) (hd : 4 ≤ d) (hV : V.sites ⊆ grid L)
    (hw : ∀ b, 3 ≤ (V.axis b).card)
    (hlast : Aligned (grid L) V.sites (σ (d-1)))
    (hI : ∀ i ∈ I, i.face.artificial L V) (hA : A ⊆ V.sites) :
    (idle σ L d V I A).card ≤ 4 * I.card := by
  let C := range 2 ×ˢ ({0,L-1} : Finset ℕ)
  let T := fun i : Incidence => V.sites.filter fun p => i.face.encode V p ∈ C
  have hs : idle σ L d V I A ⊆ I.biUnion T := by
    intro p hp
    have hpv := hA ((idle_subset _ _ _ _ _ _) hp)
    obtain ⟨i,hi,hdepth⟩ := idle_shallow hσ hd hV ((by decide : 2 ≤ 3).trans (hw false)) hp hpv
    have hend := idle_endpoint (by omega) hV hlast hp hpv
    have he : fixedAxis (σ (d-1)) = i.face.normal := by
      by_contra hn
      have hdiff := (Bool.eq_not_of_ne (Ne.symm hn)).symm
      rw [hdiff] at hend
      exact Face.shallow_not_end (hI i hi) hV (hw _) hpv hdepth hend
    rw [he] at hend
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hpv,mem_product.mpr
      ⟨mem_range.mpr hdepth,hend⟩⟩⟩
  have hc : C.card ≤ 4 := by
    unfold C; rw [card_product,card_range]
    exact Nat.mul_le_mul_left 2 card_le_two
  have ht (i : Incidence) (_ : i ∈ I) : (T i).card ≤ 4 :=
    (encoded_card _ _ C).trans hc
  simpa only [sum_const,smul_eq_mul,mul_comm] using
    (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum ht))


end

end Paper.DepthGeometry
