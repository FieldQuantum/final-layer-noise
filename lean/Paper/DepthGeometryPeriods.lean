import Paper.DepthGeometryCells
import Paper.DepthGeometryHistory
import Paper.DepthProofReverse
import Paper.CycleCircuitMiss
import Paper.ShellJointRecordOne

/-!
# The period price on every accepted physical swap history
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellJoint Paper.ShellCut Paper.DepthProof Paper.CycleCircuit

variable {L N K ℓ d n q t : ℕ} {P : Partition L (N*K) ℓ}
  {v : Point} {X Z J : Finset Point} {A : Finset ℕ} {ξ : Record}
  {σ : ℕ → Fin 4} {S : ℕ → Labels}

theorem record_miss (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hN : 3 ≤ N) (hσ : Cyclic σ)
    (hv : v ∈ grid N) (hZ : prescribed P v Z) (hξ : ξ ∈ records P d v A Z)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d S)
    (h₀ : S 0 ⊆ eligible P v Z ξ \ J) (ht : t ≤ d) :
    Miss (core L d (region P v ξ.j)) (S t) (ceilingCap L (region P v ξ.j)) := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨hj,hu,_⟩ := record_facts hl hk hv hξ
  obtain ⟨w,hw,ha,a,h₁,rfl⟩ := hZ
  have hV := region_sub_grid P hl hk hv ξ.j
  apply miss_of_reach P hd hℓ hK hN hv hj hu hw ha h₁
  intro p hp
  obtain ⟨y,hy,hr⟩ := history_displacement hh hσ hV (Nat.zero_le t) ht hp
  have he := (mem_sdiff.mp (h₀ hy)).1
  classical
  exact ⟨y,hV (eligible_sub _ _ _ _ he),(mem_filter.mp he).2.1,hr⟩

/-- Alignment of slice s after s completed backward layers. The preceding
matching has physical index d-s when 1 ≤ s ≤ d. -/
def preceding (σ : ℕ → Fin 4) (d n t : ℕ) : Fin 4 :=
  reverseAt σ (d+1) (n+t)

theorem preceding_cyclic (hσ : Cyclic σ) (d n : ℕ) : Cyclic (preceding σ d n) := by
  intro t
  obtain ⟨π,hπ⟩ := reverseAt_cyclic hσ (d+1) (n+t)
  exact ⟨π,fun i => by simpa [preceding,Nat.add_assoc] using hπ i⟩



theorem record_aligned (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hξ : ξ ∈ records P d v A Z)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d S)
    (ht : 1 ≤ n+t) (hu : n+t ≤ d) :
    Aligned (core L d (region P v ξ.j)).sites (S (n+t)) (preceding σ d n t) := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨_,_,hi⟩ := record_facts hl hk hv hξ
  have hI := fun i h => incidence_artificial hl hk hv (hi (a := i) h)
  have hw := record_wide P hd hℓ hK hv ξ.j
  have hc := core_active_time (fun b => (by omega : d < d*2+200).trans_le (hw b)) hI σ
  have ha := history_aligned hh (region_sub_grid P hl hk hv ξ.j)
    (show n+t-1 < d by omega) (hc _)
  rw [Nat.sub_add_cancel ht, show d-1-(n+t-1) = d-(n+t) by omega] at ha
  rw [preceding,reverseAt_eq hσ (by omega : n+t < d+1),Nat.add_sub_cancel]
  exact ha

theorem record_witnesses (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hξ : ξ ∈ records P d v A Z)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d S)
    (hg : Good d (idle σ L d (region P v ξ.j) ξ.I (eligible P v Z ξ))
      (allowed P d v A Z ξ) (S d)) :
    ∃ X, allowed P d v A Z ξ X ∧ ∀ t ≤ d, Witnesses P v d ξ.j X (S t) := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hV := region_sub_grid P hl hk hv ξ.j
  obtain ⟨_,_,hI⟩ := record_facts hl hk hv hξ
  obtain ⟨X,hX,hw⟩ := history_good hh hσ hV hg
  refine ⟨X,hX,?_⟩
  intro t ht x hx hi
  have hgrid := hV (eligible_sub _ _ _ _ (hX.1 hx))
  have htile := (P.tile_mem hl (P.cell_mem hgrid)).mpr ⟨hgrid,rfl⟩
  have hn := hi.not_idle P hσ hd hℓ hK hv hI (eligible P v Z ξ) htile
  obtain ⟨p,hp,hr⟩ := hw t ht x (mem_sdiff.mpr ⟨hx,hn⟩)
  exact ⟨p,hp,hV ((mem_powerset.mp (hh.inside t ht)) hp),hr⟩



/-- The full history-dependent lower bound used by the input segment.
The hypotheses mention the physical schedule and an actual passing record.
In particular no per-history energy or occupation bound is required. -/
theorem record_periods (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N) (hσ : Cyclic σ)
    (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z)
    (hξ : ξ ∈ records P d v A Z) (hnq : n+q = d) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    Periods V.sites (core L d V).sites U J (reverseLayers σ L d V ξ.I) d n q
      (allowed P d v A Z ξ) (demand ξ.I.card (score P v ξ) A.card) := by
  dsimp only
  intro S hh h₀ hg
  obtain ⟨hj,hu,_⟩ := record_facts (by omega) (by omega) hv hξ
  obtain ⟨X,hX,hw⟩ := record_witnesses hd hℓ hK hσ hv hξ hh hg
  obtain ⟨loc,hl,huse⟩ := record_hits hd hℓ hK hv hA hX
  have hm := fun t ht => record_miss hd hℓ hK hN hσ hv hZ hξ hh h₀ (t := t) ht
  let R := core L d (region P v ξ.j)
  intro t ht hq
  apply demand_period (u := fun i => disagreements R.sites (S (n+i))) (t := t)
  · intro hB i hi
    exact record_cells hd hℓ hK hN hv hX (hw (n+(t+i)) (by omega))
      (hm (n+(t+i)) (by omega)) hB
  · apply hl.period (by omega) (core_width P hd hℓ hK hv ξ.j)
      (preceding_cyclic hσ d n) (cap_core P hd hℓ hK hN hv hj hu).1
      (cap_hits P hd hℓ hK hN hv hj hu hA) (slice := fun i => S (n+i))
    intro i hti hi
    exact ⟨hm (n+i) (by omega),record_aligned hd hℓ hK hσ hv hξ hh (by omega) (by omega),
      huse _ (hw (n+i) (by omega))⟩


end

end Paper.DepthGeometry
