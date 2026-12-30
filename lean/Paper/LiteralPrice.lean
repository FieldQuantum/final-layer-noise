import Paper.LiteralHolder
import Paper.LiteralPeriods
import Paper.RouteContourPhysical
import Paper.ShellJointOne

/-!
# S11. One-copy estimate through the paired-contour pressure

The split is chosen from the record alone. At that split the forward
iteration uses the prescribed short-contour erasures and finite Hölder,
and the reverse iteration uses the missed-wall estimate for the same
physical histories. A common cut then gives the one-copy shell bound.
-/

set_option autoImplicit false

namespace Paper.LiteralPrice

open FinalLayer Finset Real
open DepthGeometry ShellJoint ShellCut DepthProof
open ShellTransfer (NoSplit OneCopyEstimate Tiling blocks)

noncomputable section

variable {L N K ℓ d : ℕ} {σ : ℕ → Fin 4} {v : Point}
  {P : Partition L (N*K) ℓ} {A : Finset ℕ} {Z : Labels} {ξ : Record}

/-- For a specified record, only the splits passing its numerical test
need a reverse history bound. The forward bound uses the matching and
active slice of that same record at every clock time. -/
theorem price_of_periods (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hfinal : NoSplit P (σ (d-1)))
    (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000) (hξ : ξ ∈ records P d v A Z)
    (hper : ∀ τ, Passes (scale d) ℓ ξ.I.card (score P v ξ) τ →
      let V := region P v ξ.j
      let U := eligible P v Z ξ
      let J := idle σ L d V ξ.I U
      Periods V.sites (core L d V).sites U J (reverseLayers σ L d V ξ.I) d
        (outputLayers d τ) (inputLayers d τ) (allowed P d v A Z ξ)
        (demand ξ.I.card (score P v ξ) A.card)) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    (2:ℝ)^J.card * mass d V.sites U J (backward σ L d V ξ.I) (allowed P d v A Z ξ) ≤
      exp (scale d * (2100 - 15*(A.card:ℝ)) - 5/100 * (ξ.I.card:ℝ) * ℓ) := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨τ,hpass,hcore,hidle⟩ := ready_record P hd hℓ hK hσ hfinal hv hξ
  obtain ⟨_,hu,hI⟩ := record_facts hl hk hv hξ
  have hh : A.card ≤ 6000 := by
    simpa only [Nat.card_Icc] using card_le_card hA
  exact price_physical_holder hσ hd (region_sub_grid P hl hk hv ξ.j) (eligible_sub P v Z ξ)
    (scale_widths hd hℓ).2.1 (Nat.cast_nonneg A.card) (by exact_mod_cast hh)
    (fun _ hi => (incidence_width hl hk hv (hI hi)).2)
    (region_upper P hd hℓ hK hv hu) hpass hidle hcore
    (RouteContour.record_pressure hσ hd hℓ hK hv hξ) (hper τ hpass)

theorem record_price (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hσ : Cyclic σ) (hfinal : NoSplit P (σ (d-1))) :
    RecordPrice σ P d := by
  intro v hv A hA _ Z hZ ξ hξ
  apply price_of_periods hσ hd hℓ hK hfinal hv hA hξ
  intro τ hp
  exact LiteralPeriods.record_periods P hd hℓ hK hN hσ hv hA hZ hξ
    ((Nat.add_comm _ _).trans (split_valid hd hp.admissible).1)

theorem one_copy (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (P : Tiling L d) (hfinal : NoSplit P (σ (d-1))) : OneCopyEstimate σ P :=
  oneCopy_of_price hσ hd hN (record_price P hd rfl rfl hN hσ hfinal)

end
end Paper.LiteralPrice
