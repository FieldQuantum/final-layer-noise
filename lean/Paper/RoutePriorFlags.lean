import Paper.RoutePriorSelection

/-!
# S4. Condition on the flags after fixing the exterior mask

For any pattern, the weighted contribution of the true old losses is
bounded by its probability times the mean over one representative per
selected row. This formulation also handles patterns of zero probability.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.WholeCost Paper.CycleCircuit Paper.BlockIteration
open Paper.SingleSiteConcrete (maskWeightOn patternWeight chosenBlocks chosenBlocks_distinct_rows
  chosenBlocks_pat_true succRows sum_patternWeight_eq_trials)
open Paper.BandFlags (flags)
open Paper.MaskAverage (Representatives)
open Paper.MainTheorems (maskWeightOn_nonneg maskWeightOn_sum_one maskWeight_split)
noncomputable section

variable {L d w b N : ℕ} {P : Parameters} {γ : ℝ}
variable {Y : Finset (Site L)} {V : Fin b × Fin N → Finset (Site L)}

def contribution (Y : Finset (Site L)) (γ : ℝ) (V : Fin b × Fin N → Finset (Site L))
    (f : Finset (Site L) → ℝ) (pat : Fin b × Fin N → Bool) : ℝ :=
  (∑ J : Representatives V, ∑ S ∈ Y.powerset,
    if flags (fun p => (J p).val) S = pat then maskWeightOn Y γ S * f S else 0) /
      Fintype.card (Representatives V)

/-- The chosen sites belong to the erased set in this particular slice. -/
theorem slice_subset (J : Representatives V) (cap : ℕ) (S : Finset (Site L))
    {pat : Fin b × Fin N → Bool} (he : flags (fun p => (J p).val) S = pat) :
    selected (blk := fun k => V (chosenBlocks cap pat k))
      (fun k => J (chosenBlocks cap pat k)) ⊆ S := by
  intro x hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  have h := chosenBlocks_pat_true cap pat k
  exact of_decide_eq_true ((congrFun he _).trans h)

theorem contribution_le (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hV : ∀ p, V p ⊆ Y) (hd : ∀ p q, p ≠ q → Disjoint (V p) (V q))
    (hn : ∀ p, (V p).Nonempty) (cap : ℕ)
    (f : Finset (Site L) → ℝ) (hf : Antitone f) (pat : Fin b × Fin N → Bool) :
    let pick := chosenBlocks cap pat
    let U := fun k => V (pick k)
    contribution Y γ V f pat ≤ patternWeight γ pat *
      ((∑ J : Picks U, f (selected J)) / Fintype.card (Picks U)) := by
  intro pick U
  have hp : Function.Injective pick := by
    intro k l he
    by_contra hkl
    exact chosenBlocks_distinct_rows cap pat hkl (congrArg Prod.fst he)
  have h := MaskAverage.selected_joint_law γ Y V hV hd hn pat pick hp
    (fun J : Picks U => f (selected J))
  rw [card_picks,Nat.cast_prod]
  refine le_trans ?_ h.le
  refine div_le_div_of_nonneg_right (sum_le_sum fun J _ => sum_le_sum fun S _ => ?_)
    (Nat.cast_nonneg _)
  split
  · rename_i he
    exact mul_le_mul_of_nonneg_left (hf (slice_subset J cap S he)) (maskWeightOn_nonneg h₀ h₁)
  · exact le_rfl

/-- Forgetting the pattern recovers the original prior on the old mask. -/
theorem sum_contribution (hn : ∀ p, (V p).Nonempty) (γ : ℝ) (Y : Finset (Site L))
    (f : Finset (Site L) → ℝ) :
    (∑ pat, contribution Y γ V f pat) = ∑ S ∈ Y.powerset, maskWeightOn Y γ S * f S := by
  have h : Nonempty (Representatives V) := ⟨fun p => Classical.choice (hn p).to_subtype⟩
  have hc : (Fintype.card (Representatives V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    Fintype.card_pos.ne'
  unfold contribution
  rw [← sum_div,sum_comm]
  have hr (J : Representatives V) :
      (∑ pat, ∑ S ∈ Y.powerset,
        if flags (fun p => (J p).val) S = pat then maskWeightOn Y γ S * f S else 0) =
        ∑ S ∈ Y.powerset, maskWeightOn Y γ S * f S := by
    rw [sum_comm]
    simp
  rw [sum_congr rfl (fun J _ => hr J),sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hc]

theorem candidate_facts (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ) (i : Site L) :
    let U := candidates d w i
    let Y := oldRegion L d w (blockOf L d i).1
    (∀ p, U p ⊆ Y) ∧ (∀ p q, p ≠ q → Disjoint (U p) (U q)) ∧
      ∀ p, (U p).Nonempty := by
  intro U Y
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  exact ⟨fun p => past_block_subset hd hN (MaskAverage.pastLabel_row p) _,
    fun _ _ he => MaskAverage.blocks_disjoint (MaskAverage.pastLabel_injective _ _ _ _ |>.ne he),
    fun p => card_pos.mp (MaskAverage.grid_block_pos hd hN (MaskAverage.pastLabel_grid hk p))⟩

/-- For a fixed exterior retained set T, first discard all unselected
old losses, then apply the ordered induction with no initial deletions.
The left side still uses the true Bernoulli old mask. -/
theorem fixed_flags (hd : 4 ≤ d) (hp : UnreadPair d)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (W : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L)
    (pat : Past d w i → Bool) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    contribution Y γ (candidates d w i) (F standard d W B Y i) pat ≤
      patternWeight γ pat * (2*P.B * alpha P^min w
        (later d i + rightward d i + (succRows pat).card)) := by
  intro B Y
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hBY : Disjoint B Y := blockWindow_disjoint_old hd1 hN T w i
  have hmono : Antitone (F standard d W B Y i) := by
    intro A C hac
    exact integral_mono (integral_F standard_cyclic hL hd W hBY i C).1
      (integral_F standard_cyclic hL hd W hBY i A).1
      (fun _ => Sampler.residual_monotone hac _)
  obtain ⟨hs,hdis,hn⟩ := candidate_facts hd1 hN w i
  have hpat : 0 ≤ patternWeight γ pat :=
    prod_nonneg fun _ _ => ite_nonneg h₀ (sub_nonneg.mpr h₁)
  exact (contribution_le h₀ h₁ hs hdis hn (spare w (later d i) (rightward d i)) _ hmono pat).trans
    (mul_le_mul_of_nonneg_left
      (chosen_average hd hp hB hl hv hu hw hbig hwin W T i pat) hpat)

/-- The interior-mask comparison is uniform over the fixed exterior
retained set. The caps and the binomial expectation refer to the same
independently chosen flags as in the preceding theorem. -/
theorem given_exterior (hd : 4 ≤ d) (hp : UnreadPair d)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (W : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    let b := (pastRows L d w (blockOf L d i).1).card
    let p := 1-(1-γ)^(N_of_Ld L d)
    (∑ S ∈ Y.powerset, maskWeightOn Y γ S * F standard d W B Y i S) ≤
      2*P.B * BandAudit.capMean (alpha P) p b (later d i) (rightward d i) w := by
  intro B Y b p
  obtain ⟨_,_,hn⟩ := candidate_facts (d := d) (by omega) (grid_nonempty (by omega) hbig) w i
  rw [← sum_contribution hn]
  refine (sum_le_sum (s := univ) fun pat _ =>
    fixed_flags hd hp hB hl hv hu hw hbig hwin h₀ h₁ W T i pat).trans_eq ?_
  unfold BandAudit.capMean p
  rw [← sum_patternWeight_eq_trials,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- S22a obtained by the conditional route. The original block cost
includes the exterior-mask average and zero for erased targets. -/
theorem ordered_s22a (hd : 4 ≤ d) (hp : UnreadPair d)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L) :
    let b := (pastRows L d w (blockOf L d i).1).card
    let p := 1-(1-γ)^(N_of_Ld L d)
    let f := later d i
    let t := rightward d i
    let a := alpha P
    BandChain.blockCost L d w γ i ≤ 2*P.B * BandAudit.capMean a p b f t w ∧
      2*P.B * BandAudit.capMean a p b f t w ≤ 2*P.B * (a^w + a^(f+t)*(1-p+p*a)^b) := by
  intro b p f t a
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  let Y := oldRegion L d w (blockOf L d i).1
  let U := univ \ Y
  let c := 2*P.B * BandAudit.capMean a p b f t w
  constructor
  · rw [BandChain.blockCost,maskWeight_split Y γ]
    refine le_trans (b := ∑ R ∈ U.powerset, maskWeightOn U γ R * c) ?_
      (by rw [← sum_mul,maskWeightOn_sum_one,one_mul])
    refine sum_le_sum fun R hR => mul_le_mul_of_nonneg_left ?_ (maskWeightOn_nonneg h₀ h₁)
    let W := fun _ : Site L => (1 : Gate Qubit)
    refine le_trans ?_ (given_exterior hd hp hB hl hv hu hw hbig hwin h₀ h₁ W (univ \ R) i)
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (maskWeightOn_nonneg h₀ h₁)
    rw [(integral_F standard_cyclic hL hd W
      (blockWindow_disjoint_old hd1 hN (univ \ R) w i) i S).2,standard_meanResidual]
    exact MaskAverage.target_exterior hd1 hN i R S (mem_powerset.mp hR) (mem_powerset.mp hS)
  · obtain ⟨hp₀,hp₁⟩ := success_bounds h₀ h₁ (N_of_Ld L d)
    rw [show 1-p+p*a = 1-(1-a)*p by ring]
    exact mul_le_mul_of_nonneg_left
      (BandAudit.capped hp₀ hp₁ (alpha_bounds P).1.le b f t w)
      (mul_nonneg (by norm_num) P.leaf_nn)

end
end Paper.RoutePrior
