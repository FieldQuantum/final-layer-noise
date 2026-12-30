import Paper.RouteBudgetReadout

/-!
# S7: the displayed bound for the implemented distribution

The tolerance `ν` can be any value in the printed interval. The local code
chooses a finer grid. Both the printed cutoff and the computable integer
window are covered by the same proof.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Raw)
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.OracleInput (bits gateBits rows WidthConstant)
open Paper.EffectSampler
open Paper.ReviewBlockorder (fromWords output output_eq output_rows)
open Paper.ArticleWindow (cutoff)

variable {σ : ℕ → Fin 4} {L d K A m w T j : ℕ} {C c ε ν : ℝ}
  {M : Site L → QubitChannel} {a : Effects L}
  {z : Ensemble σ L d → Raw σ L d} {o : Ensemble σ L d → Service σ L d}

/-- The sum of the five actual mean charges dominates the mean TV.
Only the window calculation uses translation of the Haar gates. -/
theorem readout_mean [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hν : ε/(32*↑(L*L)) < ν) (hν' : ν ≤ ε/(16*↑(L*L)))
    (hW : retainedError σ L d w (common M) ≤ ε/2) (hw : w ≤ L)
    (hz : Measurable z) (hs : ∀ S, Supplied (embed S) M A m (z S) a) (K : ℕ) :
    let μ := productHaar (Index σ L d)
    let b := bits (L*L) (512*m)
    let r := gateBits L d (512*m)
    let H := measurements A m a
    let V := fun S => shift hσ hL hd H * embed S
    let p := fun S => born σ L d (V S)
    let ls := fun S => readoutTable A m a (z S)
    let Q := fun S => fromWords A K m w (z S) a
    let F := fun S => tv (target M S) (Q S)
    let B := fun S => tv (target M S) (target (comparison M H) S)
    let W := fun S => retainedTV σ L d w (common M) (V S)
    let R := fun S => average (common M) (contraction (p S) (ls S) r w)
    let D := fun S => average (common M) (truncation (p S) (ls S) r b w)
    let J := fun S => tv (exactLabels M (ls S) w b) (Q S)
    Allocation μ F B W R D J (↑(L*L)*ν) ε ∧
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ↑(L*L)*ν + ε/2 + ε/4 + ε/8 + ε/16 ∧
      ↑(L*L)*ν + ε/2 + ε/4 + ε/8 + ε/16 ≤ ε := by
  intro μ b r H V p ls Q F B W R D J
  have hq (x : Site L → Bool) : Measurable fun S => Q S x :=
    (measurable_of_countable (fun u : Raw σ L d => fromWords A K m w u a x)).comp hz
  have hlabels (x : Site L → Bool) : Measurable fun S => exactLabels M (ls S) w b x :=
    (measurable_of_countable (fun u : Raw σ L d =>
      exactLabels M (readoutTable A m a u) w b x)).comp hz
  have hv : Measurable V := measurable_const.mul measurable_embed
  obtain ⟨hc,ht⟩ := charges_measurable hz hv (readoutTable A m a) r b w (common M)
  obtain ⟨hi,hw'⟩ := shifted_transfer σ L d w (common M) (shift hσ hL hd H)
  have hn : 0 < L*L := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hsmall,hbig⟩ := basis_scale hn he hm hν hν'
  have h : Allocation μ F B W R D J (↑(L*L)*ν) ε := by
    refine allocate (tv_measurable (target_measurable M) hq)
      (fun _ => tv_nonnegative _ _) (tv_measurable (target_measurable M)
        (target_measurable (comparison M H))) hi hc ht (tv_measurable hlabels hq)
      hbig (hw'.trans_le hW) (fun S => ?_)
    exact readout_split hσ hL hd he hm hsmall (hs S) K hw
  exact ⟨h,h.total,h.estimate⟩


/-- No basis is required on the singleton branch. The program samples
one rounded binary probability, so only the local-choice allowance is used. -/
theorem singleton_mean {M : Site 1 → QubitChannel} {a : Effects 1}
    {o : Ensemble σ 1 d → Service σ 1 d} (he : 0 < ε) (hm : 1 ≤ ε*m)
    (ho : Service.Regular o) (ha : ∀ S, (o S).effects m = a)
    (hs : ∀ S, (o S).Model (embed S) M T j) (K w : ℕ) :
    let μ := productHaar (Index σ 1 d)
    let F := fun S => tv (target M S) (output (o S) K m w)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε/16 := by
  refine actual_mean (G := fun _ => ε/16) (integrable_const _) (by simp)
    (ReviewBlockorder.output_measurable ho ha hs K w) (fun S => ?_)
  have h := (hs S).supplied m
  have h' := EffectOne.machine_tv_sharp (embed S) h.sizes h.effects
  have hm' : 1 ≤ ε*(↑(512*m:ℕ) : ℝ) := by push_cast; linarith
  have hu := ReviewTensor.grid_error (show 0 < 1 by decide) he hm'
  rw [Nat.cast_one,mul_one] at hu
  rw [output_eq (hs S),fromWords,if_pos rfl]
  simp only [law,program,dif_pos rfl,EffectSampler.singleton]
  exact h'.trans hu

/-- Both arbitrary cyclic order and either admissible history width.
The fixed effect reply need not reveal the original spectrum or basis. -/
theorem readout_service [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d)
    (h : GroupAssembly.Scale σ d C c) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hν : ε/(32*↑(L*L)) < ν) (hν' : ν ≤ ε/(16*↑(L*L)))
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*common M)
    (hw : cutoff L C c ε ≤ w) (hu : w ≤ L/4 ∨ w = L)
    (ho : Service.Regular o) (ha : ∀ S, (o S).effects m = a)
    (hs : ∀ S, (o S).Model (embed S) M T j) (K : ℕ) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (target M S) (output (o S) K m w)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ↑(L*L)*ν + ε/2 + ε/4 + ε/8 + ε/16 ∧
      ↑(L*L)*ν + ε/2 + ε/4 + ε/8 + ε/16 ≤ ε := by
  by_cases hl : L = 1
  · subst L
    obtain ⟨hi,hf⟩ := singleton_mean he hm ho ha hs K w
    have hb := (basis_scale (show 0 < 1*1 by decide) he hm hν hν').2
    have hp : 0 < ν := lt_trans (by positivity) hν
    exact ⟨hi,hf.trans (le_add_of_nonneg_left (by positivity)),by linarith⟩
  have hg := common_bounds M
  have hW := ArticleWindow.interpolation h hL he hg.1 hg.2 (hr.resolve_left hl) hw hu
  let A := allowance d T j (L*L) m
  have hv (S) : Supplied (embed S) M A m ((o S).transcript m) a := by
    rw [← ha S]
    exact (hs S).supplied m
  simp only [fun S => output_eq (hs S) K m w,ha]
  exact (readout_mean hσ (by omega : 2 ≤ L) hd he hm hν hν' hW
    (by omega) (ho.transcript m) hv K).2

end
end Paper.RouteBudget
