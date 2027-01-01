import Paper.RouteBudgetThresholds
import Paper.ReviewDeletionLabels

/-!
# Coupling the physical decoder using the four thresholds of SM S2

The common uniform at each site couples the true and dyadic probabilities.
On each dyadic cell the latter decoder is the actual word comparison.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset MeasureTheory FinalLayer Paper.ReviewTensor
open Paper.LabelWords (Label joint weight)
open Paper.Circuit Paper.ChannelsConcrete Paper.Heterogeneous
open Paper.EffectPrecision (Code)
open Paper.OracleInput (bits)

variable {I : Type} {p q : I → Label → ℝ}

def thresholds (p : I → Label → ℝ) (i : I) : Fin 4 → ℝ := cuts (p i ∘ labelOrder)

def drawLabels (p : I → Label → ℝ) (u : I → ℝ) (i : I) : Label :=
  labelOrder (pick (thresholds p i) (u i))

/-- All words from the same array of dyadic cells give the same decisions
as the uniform comparison, even at a threshold or a zero-width cell. -/
theorem drawLabels_cell {L b : ℕ} (c : Site L → Label → ℕ)
    {u : Site L → ℝ} {r : Site L → Fin (2^b)} (h : ∀ i, u i ∈ cell (r i)) :
    drawLabels (weight b c) u = LabelWords.decode c r :=
  funext fun i => choose_cell (c i) (h i)

theorem drawLabels_event (p : I → Label → ℝ) (x : I → Label) :
    {u | drawLabels p u = x} = {u | choices (thresholds p) u = labelOrder.symm ∘ x} := by
  ext u
  simp only [Set.mem_setOf_eq,funext_iff,drawLabels,choices,Function.comp_apply,
    labelOrder.eq_symm_apply]

theorem drawLabels_fibers [Fintype I] (hp : ∀ i t, 0 ≤ p i t) :
    Fibers (drawLabels p) := by
  intro x
  rw [drawLabels_event]
  exact choices_fibers (F := thresholds p) (fun i => cuts_mono fun t => hp i _) _

theorem drawLabels_law [Fintype I]
    (hp : ∀ i t, 0 ≤ p i t) (hs : ∀ i, ∑ t, p i t = 1) :
    law (independent I) (drawLabels p) = joint p := by
  funext x
  rw [law,drawLabels_event]
  change law _ _ _ = _
  rw [choices_law,joint]
  refine prod_congr rfl fun i _ => ?_
  have h : law unitDraw (pick (thresholds p i)) = p i ∘ labelOrder :=
    cuts_law (fun t => hp i _) ((labelOrder.sum_comp (p i)).trans (hs i))
  rw [h]
  simp

/-- The physical label laws, coupled before the retained sweep. -/
theorem drawLabels_disagree [Fintype I] [DecidableEq I] {δ : ℝ}
    (hp : ∀ i t, 0 ≤ p i t) (hs : ∀ i, ∑ t, p i t = 1)
    (hq : ∀ i t, 0 ≤ q i t) (ht : ∀ i, ∑ t, q i t = 1)
    (he : ∀ i j, |thresholds p i j - thresholds q i j| ≤ δ) :
    let mismatch := (independent I).real {u | drawLabels p u ≠ drawLabels q u}
    tv (joint p) (joint q) ≤ mismatch ∧ mismatch ≤ (Fintype.card I : ℝ) * (4*δ) := by
  intro mismatch
  constructor
  · rw [← drawLabels_law hp hs,← drawLabels_law hq ht]
    exact tv_coupled _ (drawLabels_fibers hp) (drawLabels_fibers hq)
  · refine (mismatch_union (fun i u => labelOrder (pick (thresholds p i) u))
      (fun i u => labelOrder (pick (thresholds q i) u))).trans ?_
    refine le_trans (b := ∑ _ : I, 4 * δ) (sum_le_sum fun i _ => ?_) (by simp)
    simp only [ne_eq,EmbeddingLike.apply_eq_iff_eq]
    have hm := cuts_range (p := p i ∘ labelOrder) (fun _ => hp i _)
      ((labelOrder.sum_comp (p i)).trans (hs i))
    have hn := cuts_range (p := q i ∘ labelOrder) (fun _ => hq i _)
      ((labelOrder.sum_comp (q i)).trans (ht i))
    refine (choices_disagree hm hn).trans ((sum_le_sum fun j _ => he i j).trans_eq ?_)
    simp


variable {L m : ℕ} [Nonempty (Site L)] {ε : ℝ} {M : Site L → QubitChannel}
  {H : Site L → Code}

/-- With five labels the printed threshold tolerance is ε/(64n).
The scheduled spectrum and integer counts already attain this. -/
theorem five_threshold_precision (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hH : ∀ i, (H i).Valid (M i) (bits (L*L) (512*m))) :
    let b := bits (L*L) (512*m)
    let p := fun i => labelWeight (EffectSampler.common M) (gammaEff (M i)) (fillBias (M i))
    let q := weight b (LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low))
    ∀ i j, |thresholds p i j - thresholds q i j| ≤ ε/(64*↑(L*L)) := by
  intro b p q i j
  have hs : ∑ t, p i t = 1 := (label_spec (EffectSampler.common_bounds M).1
    (EffectSampler.common_le M i) (channel_bounds (M i)).1.2 (channel_bounds (M i)).2).2.1
  have ht : ∑ t, q i t = 1 :=
    LabelWords.weight_sum _ (LabelCounts.counts_sum b _ _ (fun k => (H k).low_le_high)) i
  refine (cuts_error ((labelOrder.sum_comp (p i)).trans hs)
    ((labelOrder.sum_comp (q i)).trans ht) j).trans ?_
  have hv : tv (p i ∘ labelOrder) (q i ∘ labelOrder) = tv (p i) (q i) :=
    congrArg (fun x : ℝ => x / 2) (labelOrder.sum_comp fun t => |p i t - q i t|)
  rw [show (fun x => p i (labelOrder x)) = p i ∘ labelOrder from rfl,
    show (fun x => q i (labelOrder x)) = q i ∘ labelOrder from rfl,hv]
  refine (LabelCounts.counts_tv_strong M b _ _ (fun k => (H k).low_le_high)
    (fun k => (hH k).spectrum.1) (fun k => (hH k).spectrum.2) i).trans ?_
  have hn : 0 < L*L := by
    simpa only [show Fintype.card (Site L) = L*L by simp [Site]] using
      (Fintype.card_pos (α := Site L))
  have hu := OracleInput.coin_budget (L*L) (by positivity : 0 < ε/512)
    (EffectSampler.enlarge hm)
  rw [le_div_iff₀ (by positivity),div_eq_mul_inv]
  rw [div_eq_mul_inv (8:ℝ)] at hu
  unfold b
  linarith

theorem physical_label_coupling (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hH : ∀ i, (H i).Valid (M i) (bits (L*L) (512*m))) :
    let b := bits (L*L) (512*m)
    let p := fun i => labelWeight (EffectSampler.common M) (gammaEff (M i)) (fillBias (M i))
    let q := weight b (LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low))
    let mismatch := (independent (Site L)).real {u | drawLabels p u ≠ drawLabels q u}
    tv (joint p) (joint q) ≤ mismatch ∧ mismatch ≤ ε/16 := by
  intro b p q mismatch
  have hs (i) := label_spec (EffectSampler.common_bounds M).1 (EffectSampler.common_le M i)
    (channel_bounds (M i)).1.2 (channel_bounds (M i)).2
  have ht := LabelCounts.counts_sum b (fun i => (H i).high) (fun i => (H i).low)
    (fun i => (H i).low_le_high)
  obtain ⟨hl,hr⟩ := drawLabels_disagree (p := p) (q := q)
    (fun i => (hs i).1) (fun i => (hs i).2.1) (LabelWords.weight_nonneg b _)
    (LabelWords.weight_sum _ ht) (five_threshold_precision he hm hH)
  refine ⟨hl,hr.trans_eq ?_⟩
  rw [← show Fintype.card (Site L) = L*L by simp [Site]]
  have h (n : ℝ) (hn : n ≠ 0) : n * (4 * (ε / (64 * n))) = ε/16 := by
    field_simp
    ring
  exact h _ (by positivity)

end
end Paper.RouteBudget
