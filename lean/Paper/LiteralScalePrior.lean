import Paper.RoutePriorGroups
import Paper.RouteRevealSliding

/-!
# The ordered prior with the finite physical reveal bound

The comparison constants come from one partition width and unread exponent.
During induction the whole-block bound is obtained by summing distance
shells and exposing the reserved blocks in a single physical order.
-/
set_option autoImplicit false
namespace Paper.LiteralScale
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.GroupCost Paper.BlockIteration Paper.RoutePrior
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d w N D j : ℕ} {P : Parameters} {β : ℝ} {σ : ℕ → Fin 4}
variable {G : Partition L N D}

/-- The comparison constants obtained at the rate of the pair estimate. -/
structure Rates (P : Parameters) (D : ℕ) (β : ℝ) : Prop where
  side_eq : P.D = D
  row_eq : P.A = RouteReveal.distanceCoefficient D + 144*exp 1
  block_eq : P.B = RouteReveal.distanceCoefficient D + RouteReveal.reserveCoefficient D β
  rate_eq : P.lam = rate D
  discount_eq : P.v = sharpDiscount β
  uniform : CompactRate (D^2) P.r P.η

/-- Choose all constants before fixing the schedule, lattice or shape
of any particular group. The selected comparison parameter r exceeds
exp(−β) as well as the slower of the two discounts. -/
theorem rates (hD : 1 ≤ D) (hb : 1 ≤ β) :
    ∃ P : Parameters, Rates P D β ∧ P.ξ = exp (-min (P.lam/2) (β/3)) ∧
      exp (-β) < P.r ∧ P.η < 1 ∧ P.ξ < alpha P ∧ alpha P < 1 := by
  have hβ := zero_lt_one.trans_le hb
  obtain ⟨h₁,h₂⟩ := RouteReveal.coefficients_nonneg D hβ
  obtain ⟨P,hD',hA,hB,hl,hv,hξ,hr,hη,ha,ha',hu⟩ := compact_parameters hD
    (add_nonneg h₁ (by positivity : 0 ≤ 144*exp 1)) (add_nonneg h₁ h₂) (rate_pos hD) hβ
  exact ⟨P,⟨hD',hA,hB,hl,hv,hu⟩,hξ,hr,hη,ha,ha'⟩

/-- Full prior-loss inequality in one group partition, using the
physical pair bound for the same schedule and grid at every leaf. -/
theorem ordered (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (W : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L)
    (R Q : Labels) (a : Fin j → Point) :
    let B := blockWindow T G w i
    let Y := oldRegion G w (blockOf G i).1
    Available G B Y i w E R Q a →
    average (F σ d W B Y i) E (blocks G a) ≤ 2*P.B * alpha P^j * P.ξ^(R.card+Q.card) ∧
      2*P.B * alpha P^j * P.ξ^(R.card+Q.card) ≤ 2*P.B * alpha P^(j+(R.card+Q.card)) := by
  intro B Y h
  have hL : 2 ≤ L := by have := G.positive; omega
  refine ⟨induction_on_first hσ hL hd W (blockWindow_disjoint_old G T w i)
    (not_mem_oldRegion G w i) hc.uniform hwin ?_ h,relax P _ _⟩
  intro A S _ hr hq
  rw [hc.block_eq,hc.rate_eq,hc.discount_eq]
  exact RouteReveal.whole hp hb hw hbig T sdiff_subset hr hq

/-- At the priority cap this is precisely the average over representatives
of the selected past rows, with no earlier losses. -/
theorem capped (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (W : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L)
    (z : ℕ) (a : Fin j → Point)
    (ha : ∀ k, a k ∈ grid N)
    (hpast : ∀ k, (a k).1 ∈ pastRows G w (blockOf G i).1)
    (hdiff : ∀ k l, k ≠ l → (a k).1 ≠ (a l).1) :
    let B := blockWindow T G w i
    let Y := oldRegion G w (blockOf G i).1
    let V := blocks G a
    let f := N-((blockOf G i).1+1)
    let t := N-((blockOf G i).2+1)
    j = min z (spare w f t) →
    (∑ J : Picks V, F σ d W B Y i (selected J)) / Fintype.card (Picks V) ≤
      2*P.B * alpha P^min w (f+t+z) := by
  intro B Y V f t hj
  obtain ⟨R,Q,_,_,he,h⟩ := group_available G T i z a ha hpast hdiff hj
  obtain ⟨h₀,h₁⟩ := ordered hσ hd hp hb hc hw hbig hwin W T ∅ i R Q a h
  simpa only [average,empty_union,he] using h₀.trans h₁

end
end Paper.LiteralScale
