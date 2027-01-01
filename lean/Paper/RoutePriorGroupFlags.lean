import Paper.RoutePriorGroups
import Paper.DepthProofCorner

/-!
# S11. First lost groups at the shell exponent

Use the ordered prior-loss inequality on the groups selected by the
flags. Keep the original group grid, mask, and conditioned prefix in the
comparison. The finite calculation does not divide by a flag probability.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.GroupCost Paper.BlockIteration
open Paper.DepthGeometry (Cyclic)
open Paper.DepthProof.Corner (future right)
open Paper.GroupAssembly (pastLabel pastLabel_grid pastLabel_row pastLabel_injective
  blocks_disjoint grid_block_pos target_exterior)
open Paper.SingleSiteConcrete (chosenBlocks chosenBlocks_distinct_rows succRows
  maskWeightOn patternWeight sum_patternWeight_eq_trials)
open Paper.MainTheorems (maskWeightOn_nonneg maskWeightOn_sum_one maskWeight_split)
noncomputable section

variable {L d w N D : ℕ} {P : Parameters} {β γ : ℝ} {σ : ℕ → Fin 4}
variable {G : Partition L N D}

/-- At each fixed exterior mask, integrate first over the mask inside
the old region and the uniform representatives of the successful rows. -/
theorem group_exterior (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : GroupParameters P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (W : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L) :
    let B := blockWindow T G w i
    let Y := oldRegion G w (blockOf G i).1
    let b := (pastRows G w (blockOf G i).1).card
    let p := 1-(1-γ)^N
    (∑ S ∈ Y.powerset, maskWeightOn Y γ S * F σ d W B Y i S) ≤
      2*P.B * BandAudit.capMean (alpha P) p b (future G i) (right G i) w := by
  intro B Y b p
  let r := (blockOf G i).1
  let label := pastLabel G w r
  let V := fun q => blockSites G (label q)
  let cap := spare w (future G i) (right G i)
  have hL : 2 ≤ L := by have := G.positive; omega
  have hr : r < N := (grid_mem.mp (blockOf_in_grid G i)).1
  have hg : ∀ q, label q ∈ grid N := pastLabel_grid hr
  have hs : ∀ q, V q ⊆ Y := fun q => past_block_subset G (pastLabel_row q) q.2.val
  have hdis : ∀ q q', q ≠ q' → Disjoint (V q) (V q') :=
    fun _ _ hne => blocks_disjoint ((pastLabel_injective G w r).ne hne)
  have hn : ∀ q, (V q).Nonempty := fun q => card_pos.mp (grid_block_pos G (hg q))
  have hm : Antitone (F σ d W B Y i) := by
    intro S S' h
    have he := fun A => (integral_F hσ hL hd W (blockWindow_disjoint_old G T w i) i A).2
    rw [he,he]
    exact meanResidual_mono_del B Y i h
  rw [← sum_contribution hn,BandAudit.capMean,← sum_patternWeight_eq_trials,mul_sum]
  refine sum_le_sum fun pat _ => ?_
  rw [mul_left_comm (2*P.B)]
  refine (contribution_le h₀ h₁ hs hdis hn cap _ hm pat).trans
    (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ patternWeight γ pat from
      prod_nonneg fun _ _ => ite_nonneg h₀ (sub_nonneg.mpr h₁)))
  let pick := chosenBlocks cap pat
  refine group_capped hσ hd hp hb hc hw hbig hwin W T i (succRows pat).card
    (fun k => label (pick k)) (fun k => hg _) (fun k => pastLabel_row _) ?_ rfl
  intro k l hkl
  exact (orderEmbOfFin (pastRows G w r) rfl).injective.ne
    (chosenBlocks_distinct_rows _ pat hkl)

/-- The grouped version of S22a, averaged over the full physical mask.
In particular it includes zero and unit loss probabilities. -/
theorem group_s22a (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : GroupParameters P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L) :
    let f := future G i
    let t := right G i
    let b := (pastRows G w (blockOf G i).1).card
    let p := 1-(1-γ)^N
    let a := alpha P
    GroupChain.blockCost σ G d w γ i ≤ 2*P.B*BandAudit.capMean a p b f t w ∧
      BandAudit.capMean a p b f t w ≤ a^w+a^(f+t)*(1-p+p*a)^b := by
  intro f t b p a
  let Y := oldRegion G w (blockOf G i).1
  let U := univ \ Y
  let c := 2*P.B*BandAudit.capMean a p b f t w
  have hL : 2 ≤ L := by have := G.positive; omega
  constructor
  · rw [GroupChain.blockCost,maskWeight_split Y γ]
    refine le_trans (b := ∑ R ∈ U.powerset, maskWeightOn U γ R * c) ?_
      (by rw [← sum_mul,maskWeightOn_sum_one,one_mul])
    refine sum_le_sum fun R hR => mul_le_mul_of_nonneg_left ?_ (maskWeightOn_nonneg h₀ h₁)
    let W := fun _ : Site L => (1 : Gate Qubit)
    refine le_trans ?_ (group_exterior hσ hd hp hb hc hw hbig hwin h₀ h₁ W (univ \ R) i)
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (maskWeightOn_nonneg h₀ h₁)
    rw [(integral_F hσ hL hd W (blockWindow_disjoint_old G (univ \ R) w i) i S).2]
    exact target_exterior G i R S (mem_powerset.mp hR) (mem_powerset.mp hS)
  · obtain ⟨hp₀,hp₁⟩ := success_bounds h₀ h₁ N
    rw [show 1-p+p*a = 1-(1-a)*p by ring]
    exact BandAudit.capped hp₀ hp₁ (alpha_bounds P).1.le b f t w

open Paper.ShellTransfer (groupSide groups Tiling NoSplit asPartition beta beta_ge
  beta_eq weight_eq cells_lower sharp_cyclic)

/-- At every depth at least 550, all admissible shell tilings and cyclic
orders have the same comparison constants. The grouped mask inequality
uses the exact physical group count and the original depth-dependent β. -/
theorem shell_targets (hd : 550 ≤ d) :
    ∃ P : Parameters, GroupParameters P (groupSide d) (beta (DepthProof.scale d)) ∧
      P.D = groupSide d ∧
      P.v = exp (-|log (√(2*exp (-50*DepthProof.scale d)))|/36) ∧
      P.ξ = exp (-min (P.lam/2) (beta (DepthProof.scale d)/3)) ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ {L w : ℕ} {γ : ℝ},
      3 ≤ ShellTransfer.blocks L d → 4*w ≤ L → 12*groupSide d ≤ L →
      sites L * exp (-P.lam/2*w) ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      ∀ (H : Tiling L d), NoSplit H (σ (d-1)) → ∀ i : Site L,
      let G := asPartition hd H
      let f := future G i
      let t := right G i
      let b := (pastRows G w (blockOf G i).1).card
      let p := 1-(1-γ)^(groups L d)
      let a := alpha P
      GroupChain.blockCost σ G d w γ i ≤ 2*P.B*BandAudit.capMean a p b f t w ∧
        BandAudit.capMean a p b f t w ≤ a^w+a^(f+t)*(1-p+p*a)^b := by
  have hb : 1 ≤ beta (DepthProof.scale d) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  have hD : 1 ≤ groupSide d := by
    have := cells_lower hd
    unfold groupSide
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨P,hc,hξ,_,_,ha,ha'⟩ := group_parameters hD hb
  refine ⟨P,hc,hc.side_eq,?_,hξ,ha,ha',?_⟩
  · rw [hc.discount_eq,sharpDiscount,beta_eq (DepthProof.scale_ge hd),weight_eq]
    congr 1
    ring
  intro σ hσ L w γ hN hw hbig hwin h₀ h₁ H hH i
  exact group_s22a hσ (by omega) (sharp_cyclic hσ hd hN H hH) hb hc hw hbig hwin h₀ h₁ i

end
end Paper.RoutePrior
