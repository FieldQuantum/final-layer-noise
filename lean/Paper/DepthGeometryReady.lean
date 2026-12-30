import Paper.DepthGeometryPass
import Paper.DepthGeometryIdle
import Paper.ShellTransferPartition
import Paper.ShellJointRecordDefs

/-!
# Geometric data shared by all histories of a record
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellCut Paper.ShellJoint

variable {L N K ℓ d j : ℕ} {v p : Point} {X Z : Finset Point} {A : Finset ℕ}
  {P : Partition L (N*K) ℓ} {ξ : Record} {σ : ℕ → Fin 4}

theorem core_clearance {V : Box} (hw : ∀ b, d < (V.axis b).card)
    (hp : p ∈ (core L d V).sites) {f : Face} (hf : f.artificial L V) :
    d ≤ f.depth V p := by
  have h := Box.mem_axis.mp (Box.mem_sites.mp hp f.normal)
  have hh := hw f.normal
  rw [Box.card_axis] at hh
  unfold Face.artificial at hf
  unfold Face.depth
  simp only [core] at h
  split_ifs at hf h ⊢ <;> omega

theorem core_active {V : Box} {I : Finset Incidence}
    (hw : ∀ b, d < (V.axis b).card)
    (hI : ∀ i ∈ I, i.face.artificial L V) {a : Bool → ℕ} (ha : ∀ b, a b ≤ d) :
    (core L d V).sites ⊆ active V I a := by
  intro p hp
  refine mem_active.mpr ⟨core_sub _ _ _ hp,?_⟩
  intro i hi ho
  exact not_lt.mpr ((ha _).trans (core_clearance hw hp (hI i hi))) ho.1

theorem core_active_time {V : Box} {I : Finset Incidence}
    (hw : ∀ b, d < (V.axis b).card)
    (hI : ∀ i ∈ I, i.face.artificial L V) (σ : ℕ → Fin 4) (t : ℕ) :
    (core L d V).sites ⊆ active V I (remaining σ d t) :=
  core_active hw hI fun b => (remaining_length _ _ _ b).trans (Nat.sub_le _ _)

theorem region_aligned {m : Fin 4} (hs : Paper.ShellTransfer.NoSplit P m)
    (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N) (j : ℕ) :
    Aligned (grid L) (region P v j).sites m := by
  intro p hp hq hpar
  obtain ⟨x,hx⟩ := from_grid hp
  obtain ⟨y,hy⟩ := from_grid hq
  have he : (x,y) ∈ Paper.Circuit.matchingEdges L m :=
    matching_inc_iff.mpr ⟨by rw [hx,hy],by rw [hx]; exact hpar⟩
  have hc : P.cell p = P.cell (inc (fixedAxis m) p) := by
    have hh : P.cell (Paper.LocalGeometry.siteToPoint x) =
        P.cell (Paper.LocalGeometry.siteToPoint y) := hs (x,y) he
    rwa [hx,hy] at hh
  rw [region_cell P hℓ hK hv,region_cell P hℓ hK hv,hc]
  exact and_congr (iff_of_true hp hq) Iff.rfl



theorem record_facts (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hξ : ξ ∈ records P d v A Z) :
    12003 ≤ ξ.j ∧ ξ.j ≤ 49*K/100 ∧ ξ.I ⊆ incidences P v ξ.j := by
  obtain ⟨Y,_,_,_,_,hj,he⟩ := mem_records.mp hξ
  have hI : (record P v Y ξ.j).I = ξ.I := congrArg Record.I he
  exact ⟨hj.1,hj.2.1,hI ▸ record_incidence_sub P hℓ hK hv Y ξ.j⟩

theorem record_wide (P : Partition L (N*K) ℓ)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hv : v ∈ grid N) (j : ℕ) (b : Bool) :
    d*2 + 200 ≤ ((region P v j).axis b).card := by
  have hk : 0 < K := by omega
  have hmul := Nat.mul_le_mul_right ℓ hk
  rw [Nat.one_mul] at hmul
  exact le_trans (by omega) (hmul.trans (region_wide P (by omega) hk hv j b))

theorem ready_record (P : Partition L (N*K) ℓ)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hσ : Cyclic σ) (hfinal : Paper.ShellTransfer.NoSplit P (σ (d-1)))
    (hv : v ∈ grid N) (hξ : ξ ∈ records P d v A Z) :
    let V := region P v ξ.j
    let J := idle σ L d V ξ.I (eligible P v Z ξ)
    ∃ τ, Paper.DepthProof.Passes (Paper.DepthProof.scale d) ℓ ξ.I.card (score P v ξ) τ ∧
      (∀ t, (core L d V).sites ⊆ active V ξ.I (remaining σ d t)) ∧ J.card ≤ 4*ξ.I.card := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨_,_,hi⟩ := record_facts hl hk hv hξ
  have hI := fun i h => incidence_artificial hl hk hv (hi (a := i) h)
  have hw := record_wide P hd hℓ hK hv ξ.j
  obtain ⟨Y,_,_,_,_,hj,he⟩ := mem_records.mp hξ
  obtain ⟨τ,hp⟩ := pass_choice hd hj.2.2.1
  rw [he] at hp
  refine ⟨τ,hp,core_active_time (fun b => ?_) hI σ,
    idle_bound hσ (by omega) (region_sub_grid P hl hk hv ξ.j) (fun b => ?_)
      (region_aligned hfinal hl hk hv _) hI (eligible_sub P v Z ξ)⟩
  · have := hw b; omega
  · have := hw b; omega


end

end Paper.DepthGeometry
