import Paper.LiteralScaleGrid

/-!
# Uniform scales from arbitrary sharp pair estimates

The side D enters the contraction and the corner exponent. A separate
threshold M for constructing the partitions only changes the prefactor.
-/
set_option autoImplicit false
namespace Paper.LiteralScale
open Real
open Paper.BandClosure Paper.RoutePrior Paper.GroupOrder Paper.GroupCost
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewMaskavg (kappa kappa_positive)
noncomputable section

variable {D : ℕ} {β : ℝ}

/-- An explicit common rate for the distance, contraction and loss
terms. The pair estimate may use a different physical partition at each
lattice size and for each cyclic order. -/
theorem of_pairs (hD : 1 ≤ D) (hb : 1 ≤ β) (M : ℕ) (hM : 12*D ≤ M) :
    ∃ (P : Parameters) (C c : ℝ), Rates P D β ∧ P.ξ = exp (-min (P.lam/2) (β/3)) ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧ 1 ≤ C ∧ 0 < c ∧
      c = min (P.lam/2) (min (-log (alpha P)) (kappa P)) ∧
      ∀ {σ : ℕ → Fin 4} {d : ℕ}, Cyclic σ → 4 ≤ d →
      (∀ L ≥ M, ∃ N, ∃ G : Partition L N D, SharpPairEstimate σ G d β) →
      GroupAssembly.Scale σ d C c := by
  obtain ⟨P,hc,hξ,_,_,ha,ha'⟩ := rates hD hb
  let c := min (P.lam/2) (min (-log (alpha P)) (kappa P))
  have hpos : 0 < c := lt_min (half_pos P.decay)
    (lt_min (neg_pos.mpr (log_neg (alpha_bounds P).1 ha')) (kappa_positive P))
  let K := (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2
  let X := max P.A (max P.B (P.B*K))
  have hx : 0 ≤ X := P.row_nn.trans (le_max_left _ _)
  let C := max 1 (max (3*X) (exp (c*((M/4:ℕ):ℝ))))
  refine ⟨P,C,c,hc,hξ,ha,ha',le_max_left _ _,hpos,rfl,?_⟩
  intro σ d hσ hd hpair
  refine scale_from_three P σ d M hx hpos (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) ?_
  intro L w γ hw hbig hwin h₀ h₁
  obtain ⟨N,G,hp⟩ := hpair L hbig
  exact three_terms (both hσ hd hp hb hc hw (hM.trans hbig) hwin h₀ h₁)

end
end Paper.LiteralScale
