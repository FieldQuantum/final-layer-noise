import Paper.EffectServiceResult

/-!
# Measurable witnesses for the service interface

These are noncomputable selections of admissible replies. Their charges
are allowances for writing the finite words. No claim is made that the
digits of an arbitrary real matrix can be computed in this time.
-/

set_option autoImplicit false
namespace Paper.EffectSampler.Service
open MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.CycleCircuit Paper.EffectPrecision Paper.Heterogeneous
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.CyclePrecision (Ensemble Reply Sufficient)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K m : ℕ} {Z ε : ℝ}

def rounded (p : ℕ) (u : ℝ) : Reply :=
  ⟨RawEffect.witness p u,p+2,8*(p+2)⟩

theorem rounded_certified (n p : ℕ) {u : ℝ} (hu : |u| ≤ 2) :
    (rounded p u).Certified p (16*(n+p+1)^1) u :=
  ⟨RawEffect.witness_valid p _,RawEffect.witness_encoded p hu,
    by simp only [rounded]; omega,by simp only [rounded,pow_one]; omega⟩

theorem rounded_measurable (p : ℕ) :
    Measurable fun u => (rounded p u).data :=
  ((measurable_id.mul measurable_const).floor).prodMk measurable_const

def entrySelection (U : Gates σ L d) (k : Index σ L d) (x y : EdgeSpace)
    (b : Bool) (p : ℕ) : Reply :=
  rounded p (if b then ((U k).val x y).im else ((U k).val x y).re)

theorem entry_re (U : Gates σ L d) (k : Index σ L d) (x y : EdgeSpace) (p : ℕ) :
    (entrySelection U k x y false p).Certified p (16*(L*L+p+1)^1) ((U k).val x y).re :=
  rounded_certified _ _ ((Complex.abs_re_le_norm _).trans
    ((HaarMeasure.unitary_entry_norm_le_one _ _ _).trans (by norm_num)))

theorem entry_im (U : Gates σ L d) (k : Index σ L d) (x y : EdgeSpace) (p : ℕ) :
    (entrySelection U k x y true p).Certified p (16*(L*L+p+1)^1) ((U k).val x y).im :=
  rounded_certified _ _ ((Complex.abs_im_le_norm _).trans
    ((HaarMeasure.unitary_entry_norm_le_one _ _ _).trans (by norm_num)))

def siteSelection (N : QubitChannel) (p : ℕ) : SiteReply :=
  ⟨rounded p (effect0 N 0 0).re,rounded p (effect0 N 1 1).re,
    rounded p (effect0 N 0 1).re,rounded p (effect0 N 0 1).im⟩

theorem site_certified (N : QubitChannel) (n p : ℕ) :
    (siteSelection N p).Certified p (16*(n+p+1)^1) N :=
  ⟨rounded_certified _ _ ((Complex.abs_re_le_norm _).trans (Code.entry_le N 0 0)),
    rounded_certified _ _ ((Complex.abs_re_le_norm _).trans (Code.entry_le N 1 1)),
    rounded_certified _ _ ((Complex.abs_re_le_norm _).trans (Code.entry_le N 0 1)),
    rounded_certified _ _ ((Complex.abs_im_le_norm _).trans (Code.entry_le N 0 1))⟩

def selection (U : Gates σ L d) (M : Site L → QubitChannel) : Service σ L d :=
  ⟨entrySelection U,fun i => siteSelection (M i)⟩

theorem selection_model (U : Gates σ L d) (M : Site L → QubitChannel) :
    (selection U M).Model U M 16 1 :=
  ⟨entry_re U,entry_im U,fun i p => site_certified (M i) _ p⟩

theorem selection_regular (M : Site L → QubitChannel) :
    Regular fun S : Ensemble σ L d => selection (embed S) M := by
  constructor
  intro k x y b p
  have hc : Continuous (fun U : Gates σ L d => (U k).val x y) :=
    (continuous_subtype_val.comp (continuous_apply k)).matrix_elem x y
  have hm := hc.measurable.comp measurable_embed
  cases b
  · exact (rounded_measurable p).comp (Complex.continuous_re.measurable.comp hm)
  · exact (rounded_measurable p).comp (Complex.continuous_im.measurable.comp hm)

def selectedEffects (M : Site L → QubitChannel) (m : ℕ) : Effects L :=
  fun i => (siteSelection (M i) (OracleInput.bits (L*L) (512*m)+1)).data

theorem exists_regular (σ : ℕ → Fin 4) (d : ℕ) (M : Site L → QubitChannel) :
    ∃ (o : Ensemble σ L d → Service σ L d) (a : ℕ → Effects L), Regular o ∧
      (∀ S m, (o S).effects m = a m) ∧ ∀ S, (o S).Model (embed S) M 16 1 :=
  ⟨fun S => selection (embed S) M,selectedEffects M,selection_regular M,
    fun _ _ => rfl,fun _ => selection_model _ _⟩

theorem selection_mean [Nonempty (Site L)] (M : Site L → QubitChannel)
    (h : Simulation σ d K Z) (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 1 ≤ ε*m) (hr : Sufficient Z (L*L) (common M) ε) :
    let μ := productHaar (Index σ L d)
    let F := fun S : Ensemble σ L d =>
      tv (target M S) ((selection (embed S) M).distribution K m)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε :=
  mean (h.accurate hL he he' hm hr (selectedEffects M m))
    (selection_regular M) (fun _ => rfl) (fun _ => selection_model _ _)

end
end Paper.EffectSampler.Service
