import Paper.DepthProofPhysical
import Paper.DepthGeometryReady
import Paper.ContourPressure
import Paper.ShellJointRecordCut

/-!
# One stopped record of the joint shell estimate

This instantiates the forward and reverse mass inequalities using the real
partition widths, physical alignment, and record incidence set. The only
history information used in the estimate is its four-layer disagreement
bound at each eligible time.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real Paper.DepthGeometry Paper.ShellJoint Paper.ShellCut
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {σ : ℕ → Fin 4} {v : Point}
  {P : Partition L (N*K) ℓ} {A : Finset ℕ} {Z : Labels} {ξ : Record}

theorem price_of_periods (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hfinal : Paper.ShellTransfer.NoSplit P (σ (d-1)))
    (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000)
    (hξ : ξ ∈ records P d v A Z)
    (hper : ∀ n q, n+q=d →
      let V := region P v ξ.j
      let Astar := eligible P v Z ξ
      let J := idle σ L d V ξ.I Astar
      Periods V.sites (core L d V).sites Astar J (reverseLayers σ L d V ξ.I) d n q
        (allowed P d v A Z ξ) (demand ξ.I.card (score P v ξ) A.card)) :
    let V := region P v ξ.j
    let Astar := eligible P v Z ξ
    let J := idle σ L d V ξ.I Astar
    (2:ℝ)^J.card * mass d V.sites Astar J (backward σ L d V ξ.I) (allowed P d v A Z ξ) ≤
      exp (scale d * (2100 - 15*(A.card:ℝ)) - 5/100 * (ξ.I.card:ℝ) * ℓ) := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨τ,p,hR,hJ⟩ := ready_record P hd hℓ hK hσ hfinal hv hξ
  obtain ⟨_,hu,hI⟩ := record_facts hl hk hv hξ
  have hh : A.card ≤ 6000 := by
    have hc := card_le_card hA
    rw [Nat.card_Icc] at hc
    omega
  have ht := (split_valid hd p.admissible).1
  refine price_physical hσ hd (region_sub_grid P hl hk hv ξ.j) (eligible_sub P v Z ξ)
    (scale_widths hd hℓ).2.1 (Nat.cast_nonneg A.card) (by exact_mod_cast hh)
    (fun _ hi => (incidence_width hl hk hv (hI hi)).2)
    (region_upper P hd hℓ hK hv hu) p hJ hR ?_ (hper _ _ ((Nat.add_comm _ _).trans ht))
  intro t a
  exact ContourPressure.record_pressure hσ hd hℓ hK hv hξ (t+1) (σ t)

end
end Paper.DepthProof
