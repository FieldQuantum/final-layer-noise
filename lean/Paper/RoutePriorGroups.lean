import Paper.RoutePriorFlags
import Paper.GroupCostSharpBound
import Paper.GroupAssemblyMask

/-!
# S4 and S11. Ordered losses on arbitrary physical groups

The rectangle and shell arguments have a common input, a pair estimate
with exponent β. Keep its full value through the conditional induction.
The groups may have unequal sizes and the schedule need only be cyclic.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.GroupCost Paper.BlockIteration
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d w N D j : ℕ} {P : Parameters} {β : ℝ} {σ : ℕ → Fin 4}
variable {G : Partition L N D}

/-- The comparison constants obtained at the rate of the pair estimate. -/
structure GroupParameters (P : Parameters) (D : ℕ) (β : ℝ) : Prop where
  side_eq : P.D = D
  row_eq : P.A = 144*exp 1*(exp 1+1)
  block_eq : P.B = bound D
  rate_eq : P.lam = rate D
  discount_eq : P.v = sharpDiscount β
  uniform : CompactRate (D^2) P.r P.η

/-- Choose all constants before fixing the schedule, lattice or shape
of any particular group. The selected comparison parameter r exceeds
exp(−β) as well as the slower of the two discounts. -/
theorem group_parameters (hD : 1 ≤ D) (hb : 1 ≤ β) :
    ∃ P : Parameters, GroupParameters P D β ∧ P.ξ = exp (-min (P.lam/2) (β/3)) ∧
      exp (-β) < P.r ∧ P.η < 1 ∧ P.ξ < alpha P ∧ alpha P < 1 := by
  obtain ⟨P,hD',hA,hB,hl,hv,hξ,hr,hη,ha,ha',hu⟩ := compact_parameters hD
    (by positivity : 0 ≤ 144*exp 1*(exp 1+1)) (bound_nonneg D)
    (rate_pos hD) (zero_lt_one.trans_le hb)
  exact ⟨P,⟨hD',hA,hB,hl,hv,hu⟩,hξ,hr,hη,ha,ha'⟩

/-- Full prior-loss inequality in one group partition, using the
physical pair bound for the same schedule and grid at every leaf. -/
theorem group_iteration (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : GroupParameters P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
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
  exact hp.whole_at hb hw hbig (not_mem_blockWindow G T w i) (blockWindow_strip G T w i)
    sdiff_subset hr hq

/-- The priority rule yields actual permanent witnesses and an
available family of additional losses at the physical group sites. -/
theorem group_available (G : Partition L N D) (T : Finset (Site L)) (i : Site L)
    (z : ℕ) (a : Fin j → Point)
    (ha : ∀ k, a k ∈ grid N)
    (hpast : ∀ k, (a k).1 ∈ pastRows G w (blockOf G i).1)
    (hdiff : ∀ k l, k ≠ l → (a k).1 ≠ (a l).1) :
    let B := blockWindow T G w i
    let Y := oldRegion G w (blockOf G i).1
    let f := N-((blockOf G i).1+1)
    let t := N-((blockOf G i).2+1)
    j = min z (spare w f t) →
    ∃ R Q : Labels, R.card = min f w ∧ Q.card = min t (w-min f w) ∧
      j+(R.card+Q.card) = min w (f+t+z) ∧ Available G B Y i w ∅ R Q a := by
  intro B Y f t hj
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  obtain ⟨R,hRc,hR,hr,hdist⟩ := future_prefix (show 1 ≤ N by omega)
    (show min f w ≤ N-((blockOf G i).1+1) from min_le_left _ _)
  obtain ⟨Q,hQc,hQ,hq⟩ := right_prefix hk
    (show min t (w-min f w) ≤ N-((blockOf G i).2+1) from min_le_left _ _)
  have he : j+(R.card+Q.card) = min w (f+t+z) := by
    rw [hRc,hQc,hj,Nat.add_comm]
    exact Methods.cap_order w f t z
  refine ⟨R,Q,hRc,hQc,he,empty_subset _,?_,?_,ha,?_,hdiff,?_,he.le.trans (min_le_left _ _)⟩
  · rw [sdiff_empty]
    refine ⟨hR,?_,hdist⟩
    intro x hx hp
    exact disjoint_left.mp (future_disjoint G T w i (hr _ hp) (blockOf G x).2)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩) hx
  · rw [sdiff_empty]
    refine ⟨hQ,?_,?_⟩
    · intro x hx hp
      obtain ⟨hr',hc⟩ := hq _ hp
      exact disjoint_left.mp (right_disjoint G T w i hc)
        (mem_filter.mpr ⟨mem_univ _,Prod.ext hr' rfl⟩) hx
    · exact fun x hx y hy hxy he' => hxy (Prod.ext ((hq x hx).1.trans (hq y hy).1.symm) he')
  · rw [sdiff_empty]
    exact fun k => past_block_subset G (hpast k) (a k).2
  · exact fun k p h => ((mem_range.mp (mem_filter.mp (hpast k)).1).trans (hr p h)).ne

theorem group_capped (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : GroupParameters P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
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
  obtain ⟨h₀,h₁⟩ := group_iteration hσ hd hp hb hc hw hbig hwin W T ∅ i R Q a h
  simpa only [average,empty_union,he] using h₀.trans h₁

end
end Paper.RoutePrior
