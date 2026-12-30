import Paper.DepthGeometryPeriods
import Paper.DepthGeometryDimensions

/-!
# Exact shell and cell inequalities for the whole physical history
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

open Paper.ShellJoint Paper.ShellCut Paper.DepthProof

variable {L N K ℓ d : ℕ} {v : Point} {A : Finset ℕ}
  {Z : Labels} {ξ : Record} {σ : ℕ → Fin 4}

/-- The shell bound keeps the factor 384/101 and ranges over *all*
fully aligned periods. The cell bound also holds at the initial slice. -/
theorem all_slice_bounds (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N) (hσ : Cyclic σ)
    (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z)
    (hξ : ξ ∈ records P d v A Z) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    ∀ S, History V.sites (reverseLayers σ L d V ξ.I) d S →
      S 0 ⊆ U \ J → Good d J (allowed P d v A Z ξ) (S d) →
      let u := fun i => disagreements (core L d V).sites (S i)
      (ξ.I.Nonempty → ∀ i ≤ d, 996/1000 * score P v ξ ≤ (u i:ℝ)) ∧
      ∀ t, 1 ≤ t → t+3 ≤ d → 1536 * A.card ≤ 101 * ∑ i ∈ range 4, u (t+i) := by
  dsimp only
  intro S hh h₀ hg
  obtain ⟨hj,hu,_⟩ := record_facts (by omega) (by omega) hv hξ
  obtain ⟨X,hX,hw⟩ := record_witnesses hd hℓ hK hσ hv hξ hh hg
  have hm := fun t ht => record_miss hd hℓ hK hN hσ hv hZ hξ hh h₀ (t := t) ht
  constructor
  · intro hB i hi
    apply record_cells hd hℓ hK hN hv hX (hw i hi) (hm i hi)
    exact_mod_cast (card_pos.mpr hB).ne'
  intro t ht hq
  obtain ⟨loc,hl,huse⟩ := record_hits hd hℓ hK hv hA hX
  let R := core L d (region P v ξ.j)
  apply shell_period_exact (W := fun i => wallOf P R K (d+2) v (loc i)) (slice := S)
    (preceding_cyclic hσ d 0) (cap_core P hd hℓ hK hN hv hj hu).1
    (cap_hits P hd hℓ hK hN hv hj hu hA)
  intro i hti hi
  have hal : Aligned R.sites (S i) (preceding σ d 0 i) := by
    simpa only [Nat.zero_add] using record_aligned hd hℓ hK hσ hv hξ hh
      (n := 0) (t := i) (by omega) (by omega)
  exact ⟨hm i (by omega),hl.squares (by omega) (core_width P hd hℓ hK hv ξ.j)
    hal (huse _ (hw i (by omega)))⟩

end

end Paper.DepthGeometry
