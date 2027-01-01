import Paper.RouteBudgetMean
import Paper.ReviewBlockorderService
import Paper.RouteBudgetHybrid
import Paper.RouteBudgetLabels

/-!
# Five implementation charges for a fixed circuit

The first comparison preserves all exact rates. The second intermediate
law still draws the labels exactly, but already runs the finite retained
sweep. Only the last TV comparison changes the local word sampler.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.Heterogeneous
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Raw)
open Paper.ReadoutSeeds (Table)
open Paper.OracleInput (bits gateBits)
open Paper.EffectPrecision (Code)
open Paper.EffectSampler
open Paper.ReviewBlockorder (fromWords)
open scoped Matrix.L2OpNorm

variable {L d m A w : ℕ} {σ : ℕ → Fin 4} {U : Gates σ L d}
  {H : Site L → Code} {M : Site L → QubitChannel} {ε ν : ℝ}
  {z : Raw σ L d} {a : Effects L} {ls : Table L}

def comparison (M : Site L → QubitChannel) (H : Site L → Code) (i : Site L) :=
  EffectHybrid.comparator (M i) (H i).basis

theorem comparison_common [Nonempty (Site L)] (M : Site L → QubitChannel)
    (H : Site L → Code) : common (comparison M H) = common M := by
  simp only [common,comparison,fun i => (EffectHybrid.comparator_rates (M i) (H i).basis).1]

theorem comparison_law (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (M : Site L → QubitChannel) (H : Site L → Code) (U : Gates σ L d) :
    hybridNoisyBorn (comparison M H) (state σ L d U) =
      push (born σ L d (shift hσ hL hd H * U))
        (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i))) := by
  unfold comparison
  rw [EffectHybrid.comparator_law M (fun i => (H i).basis),
    state_absorb_singles hσ hL hd]
  rfl

theorem comparison_tv {b : ℕ} (hH : ∀ i, (H i).Valid (M i) b)
    (U : Gates σ L d) :
    tv (hybridNoisyBorn M (state σ L d U))
      (hybridNoisyBorn (comparison M H) (state σ L d U)) ≤
      ↑(L*L) * (16/(2:ℝ)^b) := by
  have h : ∀ i ∈ (univ : Finset (Site L)),
      ‖effect0 (comparison M H i) - effect0 (M i)‖ ≤ 16/(2:ℝ)^b := by
    intro i _
    rw [comparison,EffectHybrid.effect0_comparator,norm_sub_rev]
    exact (hH i).basis.norm (effect0_isHermitian _) (EffectPrecision.spectral_hermitian _ _ _)
  simpa only [mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Site L) = L*L by simp [Site]] using
    basis_chain M (comparison M H) _ (state_normalized σ L d U) univ
      (δ := fun _ => 16/(2:ℝ)^b) h

def exactLabels [Nonempty (Site L)] (M : Site L → QubitChannel)
    (ls : Table L) (w b : ℕ) : Samples L :=
  maskedLaw (common M) (fun i => gammaEff (M i)) (fun i => fillBias (M i))
    (LabelWords.retainedLaw (LabelWords.runTable ls w b))

/-- The fixed-basis comparison still uses the original common rate, with
the same postprocessing for every possible retained outcome. -/
theorem exactLabels_tv [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (M : Site L → QubitChannel) (H : Site L → Code) (U : Gates σ L d)
    (ls : Table L) (w b : ℕ) :
    tv (hybridNoisyBorn (comparison M H) (state σ L d U)) (exactLabels M ls w b) ≤
      average (common M) (fun T =>
        tv (marginalDist (born σ L d (shift hσ hL hd H * U)) T)
          ((OracleInput.rule ls b).law T w)) := by
  rw [comparison_law hσ hL hd,exactLabels]
  refine (common_mask_tv (common_bounds M) (common_le M)
    (fun i => (channel_bounds (M i)).1.2) (fun i => (channel_bounds (M i)).2)
    _ _).trans_eq ?_
  simp only [LabelWords.runTable_law,average]

/-- The output with integer labels differs from the exact-label output
by at most a sixteenth of the requested tolerance, for every table. -/
theorem integer_labels [Nonempty (Site L)] (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hH : ∀ i, (H i).Valid (M i) (bits (L*L) (512*m)))
    {counts : Site L → LabelWords.Label → ℕ}
    (hc : counts = LabelCounts.counts (bits (L*L) (512*m))
      (fun i => (H i).high) (fun i => (H i).low)) (ls : Table L) (w : ℕ) :
    let b := bits (L*L) (512*m)
    tv (exactLabels M ls w b) (LabelWords.law counts (LabelWords.runTable ls w b)) ≤ ε/16 := by
  intro b
  subst counts
  have ht := LabelCounts.counts_sum b (fun i => (H i).high) (fun i => (H i).low)
    (fun i => (H i).low_le_high)
  obtain ⟨hl,hr⟩ := physical_label_coupling he hm hH
  rw [exactLabels,← LabelWords.exact_mask (common_le M)
    (fun i => (channel_bounds (M i)).1.2),LabelWords.law_eq _ ht]
  exact (tv_push _ _ (LabelWords.kernel_stochastic _)).trans (hl.trans hr)

def readoutTable (A m : ℕ) (a : Effects L) (z : Raw σ L d) : Table L :=
  (CycleEffectTable.machine (bits (L*L) (512*m)) (gateBits L d (512*m))
    (measurements A m a) (gateData A m z)).1.1

theorem readout_local [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (he : 0 < ε) (hm : 1 ≤ ε*m) (h : Supplied U M A m z a) (K : ℕ) (hw : w ≤ L) :
    tv (exactLabels M (readoutTable A m a z) w (bits (L*L) (512*m)))
      (fromWords A K m w z a) ≤ ε/16 := by
  obtain ⟨_,hc,_⟩ := CycleEffectTable.machine_complete hσ hL hd h.valid h.answers
  simp only [fromWords,if_neg (show L ≠ 1 by omega),
    EffectTableSampler.sample_eq hσ hL hd h.valid h.answers hw]
  exact integer_labels he hm h.valid hc _ _


/-- Every tolerance in the displayed dyadic interval dominates the
finer grid actually used for the numerical comparison basis. -/
theorem basis_scale {n : ℕ} (hn : 0 < n) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hν : ε/(32*n) < ν) (hν' : ν ≤ ε/(16*n)) :
    16/(2:ℝ)^bits n (512*m) ≤ ν ∧ (n:ℝ)*ν ≤ ε/16 := by
  have hb := OracleInput.coin_budget n (by positivity : 0 < ε/512) (enlarge hm)
  rw [le_div_iff₀ (by positivity)] at hν'
  constructor
  · refine le_trans ?_ hν.le
    rw [le_div_iff₀ (by positivity)]
    rw [div_eq_mul_inv (8:ℝ)] at hb
    rw [div_eq_mul_inv (16:ℝ)]
    linarith
  · linarith

/-- Five charges for one particular exact circuit and its actual
finite-word output. The two middle numerical charges use the same
true records and the same independently drawn common loss mask. -/
theorem readout_split [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hν : 16/(2:ℝ)^bits (L*L) (512*m) ≤ ν)
    (h : Supplied U M A m z a) (K : ℕ) (hw : w ≤ L) :
    let b := bits (L*L) (512*m)
    let r := gateBits L d (512*m)
    let H := measurements A m a
    let V := shift hσ hL hd H * U
    let p := born σ L d V
    let ls := readoutTable A m a z
    let P := hybridNoisyBorn M (state σ L d U)
    let Q := fromWords A K m w z a
    let B := tv P (hybridNoisyBorn (comparison M H) (state σ L d U))
    let W := retainedTV σ L d w (common M) V
    let C := average (common M) (contraction p ls r w)
    let D := average (common M) (truncation p ls r b w)
    let J := tv (exactLabels M ls w b) Q
    tv P Q ≤ B + W + C + D + J ∧
    B ∈ Set.Icc (0:ℝ) (↑(L*L)*ν) ∧ C ∈ Set.Icc (0:ℝ) (ε/4) ∧
    D ∈ Set.Icc (0:ℝ) (ε/8) ∧ J ∈ Set.Icc (0:ℝ) (ε/16) := by
  intro b r H V p ls P Q B W C D J
  have hm' : 1 ≤ ε*(↑(512*m:ℕ) : ℝ) := by push_cast; linarith
  have hL' : 0 < L := by omega
  have ha : CyclePrecision.Accurate V r ls :=
    (CycleEffectTable.machine_complete hσ hL hd h.valid h.answers).1
  obtain ⟨hs,hc,hd'⟩ := retained_average (common_bounds M) hL' he hm' ha w
  obtain ⟨hc0,hd0⟩ := charges_nonneg (common_bounds M) V ls r b w
  have hb := (comparison_tv h.valid U).trans
    (mul_le_mul_of_nonneg_left hν (by positivity))
  refine ⟨?_,⟨tv_nonnegative _ _,hb⟩,⟨hc0,hc⟩,⟨hd0,hd'⟩,
    ⟨tv_nonnegative _ _,readout_local hσ hL hd he hm h K hw⟩⟩
  have hi := (exactLabels_tv hσ hL hd M H U ls w b).trans hs
  have hi' : tv P (exactLabels M ls w b) ≤ B + (W + C + D) :=
    (tv_triangle _ _ _).trans (add_le_add le_rfl hi)
  rw [← add_assoc,← add_assoc] at hi'
  exact (tv_triangle _ _ _).trans (add_le_add hi' le_rfl)

end
end Paper.RouteBudget
