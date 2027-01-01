import Paper.LiteralScalePrior
import Paper.RouteRevealSelection
import Paper.RouteRevealRows

/-!
# Average the selected past groups and the exterior mask

The intermediate expectation retains the identities of the successful
rows. Its product law lets us pass to the binomial count after the cap
has been applied to the ordered rows of the given partition.
-/
set_option autoImplicit false
namespace Paper.LiteralScale
open Finset Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.GroupCost
open Paper.BandClosure Paper.RoutePrior Paper.BlockIteration
open Paper.DepthGeometry (Cyclic)
open Paper.GroupAssembly (pastLabel pastLabel_grid pastLabel_row pastLabel_injective
  blocks_disjoint grid_block_pos target_exterior)
open Paper.SingleSiteConcrete (chosenBlocks succRows maskWeightOn patternWeight)
open Paper.MainTheorems (maskWeightOn_nonneg maskWeightOn_sum_one maskWeight_split)
noncomputable section

variable {L d w b N D : ℕ} {P : Parameters} {β γ : ℝ} {σ : ℕ → Fin 4}
variable {G : Partition L N D}

/-- Apply the exact product law of the set of successful rows to any
test on this set, including tests which depend on the row indices. -/
theorem row_law (γ : ℝ) (N : ℕ) (g : Finset (Fin b) → ℝ) :
    (∑ pat : Fin b × Fin N → Bool, patternWeight γ pat * g (succRows pat)) =
      ∑ A : Finset (Fin b), maskWeight (1-(1-γ)^N) A * g A := by
  simp_rw [← RouteReveal.success_pattern γ N,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset (Finset (Fin b))))]
  simp [ite_mul]

/-- A test depending only on the cardinality has binomial mean. -/
theorem row_count (p : ℝ) (b : ℕ) (g : ℕ → ℝ) :
    (∑ A : Finset (Fin b), maskWeight p A * g A.card) = trials p b g := by
  let rep := fun z : Fin b × Fin 1 => z.1
  have hi : Function.Injective rep := fun _ _ h => Prod.ext h (Subsingleton.elim _ _)
  have he (A : Finset (Fin b)) : succRows (BandFlags.flags rep A) = A := by
    ext r
    simp [succRows,BandFlags.flags,rep]
  simpa only [he,pow_one,sub_sub_cancel] using BandFlags.maskWeight_succRows_eq_trials p rep hi g

/-- The cost being compared may depend on the whole mask. Its
majorant uses an exterior-dependent antitone function of the omitted
old sites. The row test is uniform over all exterior choices. -/
theorem mask_bound (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (Y : Finset (Site L))
    (V : Fin b × Fin N → Finset (Site L))
    (hs : ∀ q, V q ⊆ Y) (hd : ∀ q q', q ≠ q' → Disjoint (V q) (V q'))
    (hn : ∀ q, (V q).Nonempty) (cap : ℕ)
    (err : Finset (Site L) → ℝ) (f : Finset (Site L) → Finset (Site L) → ℝ)
    (g : Finset (Fin b) → ℝ)
    (he : ∀ R ⊆ univ \ Y, ∀ S ⊆ Y, err (R ∪ S) ≤ f R S)
    (hm : ∀ R, Antitone (f R))
    (hav : ∀ R ⊆ univ \ Y, ∀ pat : Fin b × Fin N → Bool,
      let U := fun k => V (chosenBlocks cap pat k)
      (∑ J : Picks U, f R (selected J)) / Fintype.card (Picks U) ≤ g (succRows pat)) :
    (∑ S : Finset (Site L), maskWeight γ S * err S) ≤
      ∑ A : Finset (Fin b), maskWeight (1-(1-γ)^N) A * g A := by
  let X := univ \ Y
  let c := ∑ pat : Fin b × Fin N → Bool, patternWeight γ pat * g (succRows pat)
  rw [maskWeight_split Y γ,← row_law]
  refine le_trans (b := ∑ R ∈ X.powerset, maskWeightOn X γ R * c) ?_
    (by rw [← sum_mul,maskWeightOn_sum_one,one_mul])
  refine sum_le_sum fun R hR => mul_le_mul_of_nonneg_left ?_ (maskWeightOn_nonneg h₀ h₁)
  have hr := mem_powerset.mp hR
  refine le_trans (b := ∑ S ∈ Y.powerset, maskWeightOn Y γ S * f R S)
    (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (he R hr S (mem_powerset.mp hS))
      (maskWeightOn_nonneg h₀ h₁)) ?_
  rw [← sum_contribution hn]
  refine sum_le_sum fun pat _ =>
    (contribution_le h₀ h₁ hs hd hn cap _ (hm R) pat).trans ?_
  exact mul_le_mul_of_nonneg_left (hav R hr pat)
    (show 0 ≤ patternWeight γ pat from prod_nonneg fun _ _ => ite_nonneg h₀ (sub_nonneg.mpr h₁))

/-- Complete rows beyond the target group. -/
def future (G : Partition L N D) (i : Site L) := N-((blockOf G i).1+1)

/-- Unread columns on the target group row. -/
def right (G : Partition L N D) (i : Site L) := N-((blockOf G i).2+1)

/-- S22a on the physical groups, including the empty and full masks.
The actual selection is in increasing order of physical row. -/
theorem target (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L) :
    let b := (pastRows G w (blockOf G i).1).card
    let p := 1-(1-γ)^N
    let f := future G i
    let t := right G i
    let a := alpha P
    GroupChain.blockCost σ G d w γ i ≤ 2*P.B * BandAudit.capMean a p b f t w ∧
      BandAudit.capMean a p b f t w ≤ a^w+a^(f+t)*(1-p+p*a)^b := by
  intro b p f t a
  constructor
  · let r := (blockOf G i).1
    let label := pastLabel G w r
    let V := fun q => blockSites G (label q)
    let cap := spare w f t
    let Y := oldRegion G w r
    let B := fun R => blockWindow (univ \ R) G w i
    let W := fun _ : Site L => (1 : Gate Qubit)
    let H := fun R => F σ d W (B R) Y i
    let g := fun A : Finset (Fin b) => 2*P.B * a^min w (f+t+A.card)
    have hr : r < N := (grid_mem.mp (blockOf_in_grid G i)).1
    have hg : ∀ q, label q ∈ grid N := pastLabel_grid hr
    have hs : ∀ q, V q ⊆ Y := fun q => past_block_subset G (pastLabel_row q) q.2.val
    have hdis : ∀ q q', q ≠ q' → Disjoint (V q) (V q') :=
      fun _ _ hne => blocks_disjoint ((pastLabel_injective G w r).ne hne)
    have hn : ∀ q, (V q).Nonempty := fun q => card_pos.mp (grid_block_pos G (hg q))
    have hL : 2 ≤ L := by have := G.positive; omega
    have he (R S) : H R S = meanResidual σ L d (B R) (Y \ S) i :=
      (integral_F hσ hL hd W (blockWindow_disjoint_old G (univ \ R) w i) i S).2
    rw [GroupChain.blockCost]
    refine (mask_bound h₀ h₁ Y V hs hdis hn cap _ H g ?_ ?_ ?_).trans_eq ?_
    · intro R hR S hS
      rw [he]
      exact target_exterior G i R S hR hS
    · intro R S S' h
      rw [he,he]
      exact meanResidual_mono_del (B R) Y i h
    · intro R _ pat
      exact capped hσ hd hp hb hc hw hbig hwin W (univ \ R) i (succRows pat).card
        (fun k => label (chosenBlocks cap pat k)) (fun _ => hg _) (fun _ => pastLabel_row _)
        (fun _ _ h => (RouteReveal.physical_order G w r cap pat).injective.ne h) rfl
    · unfold g BandAudit.capMean
      rw [← row_count,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · obtain ⟨hp₀,hp₁⟩ := success_bounds h₀ h₁ N
    rw [show 1-p+p*a = 1-(1-a)*p by ring]
    exact BandAudit.capped hp₀ hp₁ (alpha_bounds P).1.le b f t w

end
end Paper.LiteralScale
