import Paper.LiteralScalePairs
import Paper.LiteralSigned
import Paper.LiteralPrice

/-!
# S11 to S4 by the physical shell and ordered-loss route

Use the one-copy price, the signed two-copy estimate and the physical
two-point transfer on the same non-splitting tiling. The resulting
partition governs both reveal orders. The final comparison uses the
original physical sampler for every cyclic schedule.
-/
set_option autoImplicit false
namespace Paper.LiteralScale
open Real
open Paper.BandClosure Paper.GroupCost
open Paper.DepthGeometry (Cyclic)
open Paper.GroupAssembly (Scale)
open Paper.ShellTransfer (Tiling NoSplit asPartition beta beta_eq beta_ge weight_eq
  cells cells_lower blocks enough_blocks partition_exists groups ell groupSide)
open Paper.ReviewMaskavg (kappa)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}

/-- The one-copy estimate and its signed transfer use identical shells
for all conditioned sets and both coordinates of the unread witnesses. -/
theorem sharp_pair (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (T : Tiling L d) (hT : NoSplit T (σ (d-1))) :
    SharpPairEstimate σ (asPartition hd T) d (beta (DepthProof.scale d)) :=
  LiteralSigned.sharpPairEstimate_of_oneCopy σ hd T (LiteralPrice.one_copy hσ hd hN T hT)

/-- Choosing the partition depends on the final matching. The side
bound and pair exponent depend only on the depth. -/
theorem partitions (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L) :
    ∃ G : GroupOrder.Partition L (groups L d) (groupSide d),
      SharpPairEstimate σ G d (beta (DepthProof.scale d)) := by
  have hN := enough_blocks hd hL
  obtain ⟨T,hT⟩ := partition_exists hd hN (σ (d-1))
  exact ⟨asPartition hd T,sharp_pair hσ hd (by omega) T hT⟩

/-- Full rate accounting at sufficient depth. The exponent on an
unread group is β/3, with β defined by the logarithmic shell weight.
Small lattices are covered by increasing the common prefactor. -/
theorem constants (hd : 550 ≤ d) :
    ∃ (P : Parameters) (C c : ℝ), Rates P (groupSide d) (beta (DepthProof.scale d)) ∧
      P.D = groupSide d ∧
      P.v = exp (-|log (√(2*exp (-50*DepthProof.scale d)))|/36) ∧
      P.ξ = exp (-min (P.lam/2) (beta (DepthProof.scale d)/3)) ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧ 1 ≤ C ∧ 0 < c ∧
      c = min (P.lam/2) (min (-log (alpha P)) (kappa P)) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c := by
  have hD : 1 ≤ groupSide d := by
    have := cells_lower hd
    unfold groupSide
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb : 1 ≤ beta (DepthProof.scale d) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  let M := max (12*groupSide d) (3*cells d*(ell d+1)*(ell d+1))
  obtain ⟨P,C,c,hc,hξ,ha,ha',hC,hpos,he,h⟩ := of_pairs hD hb M (le_max_left _ _)
  refine ⟨P,C,c,hc,hc.side_eq,?_,hξ,ha,ha',hC,hpos,he,?_⟩
  · rw [hc.discount_eq,sharpDiscount,beta_eq (DepthProof.scale_ge hd),weight_eq]
    congr 1
    ring
  intro σ hσ
  refine h hσ (by omega) ?_
  intro L hL
  exact ⟨groups L d,partitions hσ hd ((le_max_right _ _).trans hL)⟩

/-- The same pair of constants works for all cyclic permutations
and phases, every positive side, and every admissible loss rate. -/
theorem uniform_scale (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c := by
  obtain ⟨_,C,c,_,_,_,_,_,_,hC,hc,_,h⟩ := constants hd
  exact ⟨C,c,hC,hc,h⟩

end
end Paper.LiteralScale
