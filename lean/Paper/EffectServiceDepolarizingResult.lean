import Paper.EffectServiceDepolarizing
import Paper.EffectServiceWitness

/-!
# Product-basis service sampling and repeated draws

For fixed basis and noise replies, ordinary mean error of the executable
service sampler follows from the product-effect guarantee. Its distribution
is the exact counting law of the same draw used for repeated estimation.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing.Access
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.CycleCircuit
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (Dyad)
open Paper.EffectSampler (Tape Effects)
open Paper.EffectSampler.Service (entrySelection entry_re entry_im rounded rounded_certified)

variable {σ : ℕ → Fin 4} {L d T j K m : ℕ} {γ ε : ℝ} {V : Site L → Gate Qubit}
  {o : Ensemble σ L d → Access σ L d}

/-- The second projection is instrumentation. The sampler never tests it. -/
def run (o : Access σ L d) (K m : ℕ) (s : Tape L m) : (Site L → Bool) × ℕ :=
  (o.draw K m s,o.time K m s)

theorem distribution_run (o : Access σ L d) (K m : ℕ) :
    o.distribution K m = LabelWords.empirical (fun s => (o.run K m s).1) := rfl

theorem count_law (o : Access σ L d) (K m : ℕ) (x : Site L → Bool) :
    o.distribution K m x =
      ((univ.filter fun s : Tape L m => (o.run K m s).1 = x).card : ℝ) /
        (2:ℝ)^OracleInput.randomBits (L*L) (512*m) :=
  o.adapter.count_law K m x

/-- Numeric basis and noise answers are independent of the Haar circuit.
Lengths and time charges need not be measurable or constant. -/
structure Regular (o : Ensemble σ L d → Access σ L d) : Prop where
  gates : EffectSampler.Service.Regular (fun S => (o S).adapter)
  rate : ∀ p S X, ((o S).circuit.rate p).data = ((o X).circuit.rate p).data
  basis : ∀ i x b p S X, ((o S).basis i x b p).data = ((o X).basis i x b p).data

theorem Regular.transcript (ho : Regular o) (m : ℕ) :
    Measurable fun S => (o S).adapter.transcript m :=
  ho.gates.transcript m

theorem Regular.rate_eq (ho : Regular o) (m : ℕ) (S X : Ensemble σ L d) :
    (o S).rateData m = (o X).rateData m := ho.rate _ S X

theorem Regular.basis_eq (ho : Regular o) (m : ℕ) (S X : Ensemble σ L d) :
    (o S).basisData m = (o X).basisData m := by
  funext i x
  exact Prod.ext (ho.basis i x false _ S X) (ho.basis i x true _ S X)

theorem Regular.effects_eq (ho : Regular o) (m : ℕ) (S X : Ensemble σ L d) :
    (o S).effects m = (o X).effects m := by
  funext i
  unfold effects
  rw [ho.rate_eq m S X,ho.basis_eq m S X]

theorem Regular.fixed (ho : Regular o)
    (hs : ∀ S, (o S).Model (embed S) γ V T j) (m : ℕ) :
    ∃ a : Effects L, ∀ S, (o S).adapter.effects m = a :=
  ⟨(o 1).effects m,fun S => ((hs S).effects_eq m).trans (ho.effects_eq m S 1)⟩

theorem Regular.distribution_measurable (ho : Regular o)
    (hs : ∀ S, (o S).Model (embed S) γ V T j) (K m : ℕ) (x : Site L → Bool) :
    Measurable fun S => (o S).distribution K m x := by
  obtain ⟨B,q,hb⟩ := overhead_polynomial T j
  obtain ⟨a,hf⟩ := ho.fixed hs m
  simp only [distribution,fun S => ((hs S).for_service hb).distribution_eq K m,hf]
  exact EffectSampler.law_measurable (ho.transcript m) _ K m a x

theorem Regular.mean (ho : Regular o) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hs : ∀ S, (o S).Model (embed S) γ V T j)
    (ha : ∀ A a, EffectSampler.Meets σ L d K A m
      (rotated (fun _ => depolarizingChannel γ h0 h1) V) a ε) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (BasisTrace.law (fun _ => depolarizingChannel γ h0 h1) V
      (state σ L d (embed S))) ((o S).distribution K m)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε := by
  intro μ F
  obtain ⟨B,q,hb⟩ := overhead_polynomial T j
  obtain ⟨a,hf⟩ := ho.fixed hs m
  simp only [F,law_eq_hybrid]
  exact EffectSampler.Service.mean (ha _ a) ho.gates hf (fun S => (hs S).for_service hb)

/-- A mathematical selection of finite words for any exact input. This
does not provide a procedure for computing arbitrary real entries. -/
noncomputable def selection (U : Gates σ L d) (γ : ℝ) (V : Site L → Gate Qubit) :
    Access σ L d :=
  ⟨⟨entrySelection U,fun p => rounded p γ⟩,fun i x b p =>
    rounded p (if b then ((V i).val 0 x).im else ((V i).val 0 x).re)⟩

theorem selection_model (U : Gates σ L d) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : Site L → Gate Qubit) : (selection U γ V).Model U γ V 16 1 := by
  have hn (i : Site L) (x : Qubit) : ‖(V i).val 0 x‖ ≤ 2 :=
    (HaarMeasure.unitary_entry_norm_le_one (V i) 0 x).trans (by norm_num)
  exact ⟨h0,h1,⟨entry_re U,entry_im U,fun p => rounded_certified _ p
    (by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num))⟩,
    fun i x p => rounded_certified _ p ((Complex.abs_re_le_norm _).trans (hn i x)),
    fun i x p => rounded_certified _ p ((Complex.abs_im_le_norm _).trans (hn i x))⟩

theorem selection_regular (γ : ℝ) (V : Site L → Gate Qubit) :
    Regular fun S : Ensemble σ L d => selection (embed S) γ V := by
  refine ⟨⟨?_⟩,fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  intro k x y b p
  have hc : Continuous (fun U : Gates σ L d => (U k).val x y) :=
    (continuous_subtype_val.comp (continuous_apply k)).matrix_elem x y
  have hm := hc.measurable.comp SpecialUnitary.measurable_embed
  cases b
  · exact (EffectSampler.Service.rounded_measurable p).comp (Complex.continuous_re.measurable.comp hm)
  · exact (EffectSampler.Service.rounded_measurable p).comp (Complex.continuous_im.measurable.comp hm)

theorem exists_regular (σ : ℕ → Fin 4) (d : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (V : Site L → Gate Qubit) :
    ∃ o : Ensemble σ L d → Access σ L d, Regular o ∧
      ∀ S, (o S).Model (embed S) γ V 16 1 :=
  ⟨fun S => selection (embed S) γ V,selection_regular γ V,fun _ => selection_model _ h0 h1 V⟩

end Paper.EffectTableDepolarizing.Access
