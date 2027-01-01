import Paper.RouteBudgetMean
import Paper.ReviewTensorMask
import Paper.ArticleWindow

/-!
# S2: direct allocation for the depolarizing sampler

Compare the counted output to the same rounded sweep with the exact
mask. The independent fair fill is exact. There is no basis error.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.OracleInput (bits gateBits rule Dyad)
open Paper.ArticleWindow (before after before_eq after_eq retainedErrorAt)
open Paper.ChannelsConcrete
open Paper.FinitePrecision (fill)

variable {σ : ℕ → Fin 4} {L d m A w : ℕ} {U : Gates σ L d} {γ ε : ℝ}
  {z : Raw σ L d} {a : Dyad}

def exactMask (γ : ℝ) (A m w : ℕ) (z : Raw σ L d) :=
  fill γ (1/2) (before A m w z)

theorem mask_kernel (A m w : ℕ) (z : Raw σ L d) :
    Stochastic (fun S : Finset (Site L) =>
      push (before A m w z (univ \ S)) (fillKernel (1/2) S)) := by
  have hs (S : Finset (Site L)) := fillKernel_stochastic
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) S
  constructor
  · intro S x
    exact sum_nonneg fun y _ =>
      mul_nonneg (LabelWords.empirical_nonneg _ _) ((hs S).1 _ x)
  · intro S
    unfold push
    rw [sum_comm]
    simp only [← mul_sum,(hs S).2,mul_one]
    exact LabelWords.empirical_sum _

theorem mask_local (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (h : Supplied U γ A m z a) (hw : w ≤ L) :
    tv (exactMask γ A m w z) (after A m w z a) ≤ ε/16 := by
  let b := bits (L*L) m
  let g := OracleInput.clip b (OracleInput.quantize b a)
  have hg : g ≤ 2^b := OracleInput.clip_le _ _
  have hn : 0 < Fintype.card (Site L) := by
    rw [show Fintype.card (Site L) = L*L by simp [Site]]
    exact Nat.mul_pos hL hL
  have hb : |γ - g/(2:ℝ)^b| ≤ ε/(16*Fintype.card (Site L)) := by
    rw [show Fintype.card (Site L) = L*L by simp [Site]]
    exact (OracleInput.clip_error h0 h1 h.noise.quantized).trans
      (ReviewTensor.grid_error (Nat.mul_pos hL hL) he hm)
  have hv : Available U A m z := ⟨h.entries,h.lengths⟩
  have hl : after A m w z a = fill (g/(2:ℝ)^b) (1/2) (before A m w z) := by
    rw [after_eq h hw,h.ticket_eq,OracleInput.simulate_law _ _ hg (Nat.div_le_self _ 2),
      OracleInput.fair_coin (OracleInput.bits_pos _ _)]
    simp only [funext (before_eq hv hw),stage_eq]
    rfl
  rw [hl]
  exact ReviewTensor.mask_budget ⟨h0,h1⟩ ⟨by positivity,OracleInput.fraction_le hg⟩
    hn hb (mask_kernel A m w z)

/-- With the true mask rate the finite sweep's three charges already
bound retained TV, hence also the TV of the completed strings. -/
theorem retained_before (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (h : Available U A m z) (hw : w ≤ L) :
    let p := born σ L d U
    let ls := build (wire A m z)
    let b := bits (L*L) m
    let r := gateBits L d m
    let C := average γ (contraction p ls r w)
    let D := average γ (truncation p ls r b w)
    tv (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d U)) (exactMask γ A m w z) ≤
      retainedErrorAt γ A m w U z ∧
    retainedErrorAt γ A m w U z ≤ retainedTV σ L d w γ U + C + D ∧
      C ≤ ε/4 ∧ D ≤ ε/8 := by
  intro p ls b r C D
  constructor
  · rw [SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture]
    exact tv_readout (w := fun S : Finset (Site L) => maskWeight γ S)
      (fun _ => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _))
      (fun S => marginalDist p (univ \ S)) (fun S => before A m w z (univ \ S))
      _ (fillKernel_stochastic (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  · simp only [retainedErrorAt,before_eq h hw,stage_eq]
    exact retained_average ⟨h0,h1⟩ hL he hm (build_accurate h.answers) w


variable {z' : Ensemble σ L d → Raw σ L d} {a' : Ensemble σ L d → Dyad}

/-- The pre-fill error still uses the exact mask. Its three nonzero
terms are evaluated independently of the local mask implementation. -/
theorem before_mean (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hW : retainedError σ L d w γ ≤ ε/2) (hw : w ≤ L)
    (hz : Measurable z') (hs : ∀ S, Available (embed S) A m (z' S)) :
    let μ := productHaar (Index σ L d)
    let F := fun S => retainedErrorAt γ A m w (embed S) (z' S)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε/2 + ε/4 + ε/8 := by
  intro μ F
  have hf : Measurable F := by
    refine Finset.measurable_sum _ fun R _ => measurable_const.mul (tv_measurable ?_ ?_)
    · intro x
      exact Finset.measurable_sum _ fun u _ =>
        (born_continuous σ L d u).measurable.comp measurable_embed
    · intro x
      exact (measurable_of_countable (fun u : Raw σ L d =>
        before A m w u (univ \ R) x)).comp hz
  have hpoint (S) : F S ≤ retainedTV σ L d w γ (embed S) + ε/4 + ε/8 := by
    obtain ⟨_,h,c,t⟩ := retained_before hL he hm h0 h1 (hs S) hw
    exact h.trans (add_le_add (add_le_add le_rfl c) t)
  obtain ⟨hi,ht⟩ := ideal_transfer σ L d w γ
  have hg := (hi.add (integrable_const (ε/4))).add (integrable_const (ε/8))
  have hi' : Integrable F μ := by
    refine hg.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun S => ?_)
    have hp : 0 ≤ F S := sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)) (tv_nonnegative _ _)
    rw [Real.norm_of_nonneg hp]
    exact hpoint S
  refine ⟨hi',(integral_mono hi' hg hpoint).trans ?_⟩
  rw [integral_add' (hi.add (integrable_const (ε/4))) (integrable_const (ε/8)),
    integral_add' hi (integrable_const (ε/4)),ht]
  simpa using add_le_add (add_le_add hW (le_refl (ε/4))) (le_refl (ε/8))


/-- Both actual finite-seed laws use the very same answers. The filled
law incurs the additional local-mask term and zero basis charge. -/
theorem depolarizing_mean (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hW : retainedError σ L d w γ ≤ ε/2) (hw : w ≤ L)
    (hz : Measurable z') (ha : Measurable a')
    (hs : ∀ S, Supplied (embed S) γ A m (z' S) (a' S)) :
    let μ := productHaar (Index σ L d)
    let p := fun S => born σ L d (embed S)
    let ls := fun S => build (wire A m (z' S))
    let r := gateBits L d m
    let b := bits (L*L) m
    let Q := fun S => after A m w (z' S) (a' S)
    let F := fun S => retainedErrorAt γ A m w (embed S) (z' S)
    let G := fun S => tv (noisyBorn (depolarizingChannel γ h0 h1)
      (state σ L d (embed S))) (Q S)
    let W := fun S => retainedTV σ L d w γ (embed S)
    let C := fun S => average γ (contraction (p S) (ls S) r w)
    let D := fun S => average γ (truncation (p S) (ls S) r b w)
    let J := fun S => tv (exactMask γ A m w (z' S)) (Q S)
    Allocation μ G (fun _ => 0) W C D J 0 ε ∧
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε/2 + ε/4 + ε/8 ∧
    Integrable G μ ∧ (∫ S, G S ∂μ) ≤ ε/2 + ε/4 + ε/8 + ε/16 + 0 ∧
      ε/2 + ε/4 + ε/8 + ε/16 + 0 ≤ ε := by
  intro μ p ls r b Q F G W C D J
  have hv (S) : Available (embed S) A m (z' S) := ⟨(hs S).entries,(hs S).lengths⟩
  have hq (x : Site L → Bool) : Measurable fun S => Q S x :=
    pair_measurable hz ha (fun u y => after A m w u y x)
  have hx (x : Site L → Bool) :
      Measurable fun S => exactMask γ A m w (z' S) x :=
    (measurable_of_countable (fun u : Raw σ L d => exactMask γ A m w u x)).comp hz
  obtain ⟨hi,hi'⟩ := ideal_transfer σ L d w γ
  obtain ⟨hc,ht⟩ := charges_measurable hz measurable_embed
    (fun z : Raw σ L d => build (wire A m z)) r b w γ
  have h : Allocation μ G (fun _ => 0) W C D J 0 ε := by
    refine allocate (tv_measurable (target_measurable h0 h1) hq)
      (fun _ => tv_nonnegative _ _) measurable_const hi hc ht (tv_measurable hx hq)
      (by positivity) (hi'.trans_le hW) (fun S => ?_)
    obtain ⟨hp,hr,hc',ht'⟩ := retained_before hL he hm h0 h1 (hv S) hw
    obtain ⟨hc0,ht0⟩ := charges_nonneg ⟨h0,h1⟩ (embed S) (ls S) r b w
    rw [zero_add]
    exact ⟨(tv_triangle _ _ _).trans (add_le_add (hp.trans hr) le_rfl),⟨le_rfl,le_rfl⟩,
      ⟨hc0,hc'⟩,⟨ht0,ht'⟩,⟨tv_nonnegative _ _,mask_local hL he hm h0 h1 (hs S) hw⟩⟩
  obtain ⟨hF,hF'⟩ := before_mean hL he hm h0 h1 hW hw hz hv
  exact ⟨h,hF,hF',h.total,by simpa only [zero_add,add_zero] using h.estimate⟩

end
end Paper.RouteBudget
