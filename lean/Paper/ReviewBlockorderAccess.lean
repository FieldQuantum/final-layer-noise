import Paper.LiteralScale
import Paper.ReviewBlockorderReadout
import Paper.EffectServiceWitness

/-!
# S5 with arbitrary valid gate responses

The majorant can be chosen before seeing a gate transcript. This gives
a pointwise guarantee without imposing measurability on the response
rule. For measurable gate replies the ordinary mean is provided by
the channel theorem. Measurable dyadic selections below demonstrate
consistency of the input relation, without asserting a way of reading
arbitrary real numbers in finite time.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.EffectSampler (Service SiteReply Tape allowance budget measurements shift)
open Paper.OracleInput (bits rows rows_le)
open Paper.ArticleWindow (cutoff)

variable {σ : ℕ → Fin 4} {L d T j K m w : ℕ} {N : QubitChannel} {ε C c : ℝ}
noncomputable section

theorem exists_known (σ : ℕ → Fin 4) (L d : ℕ) {Φ : QMap} (h : CPTP Φ) :
    ∃ (z : Ensemble σ L d → Entries σ L d) (a : ℕ → SiteReply),
      (∀ k x y u p, Measurable (fun S => (z S k x y u p).data)) ∧
      ∀ S, Known Φ (embed S) 16 1 (z S) a := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff Φ).mp h
  refine ⟨fun S => Service.entrySelection (embed S),Service.siteSelection N,
    (Service.selection_regular (σ := σ) (d := d) (fun _ : Site L => N)).entries,?_⟩
  intro S
  refine ⟨Service.entry_re _,Service.entry_im _,?_,?_,?_,?_⟩
  all_goals intro p; rw [action_effect]
  · exact (Service.site_certified N (L*L) p).tl
  · exact (Service.site_certified N (L*L) p).br
  · exact (Service.site_certified N (L*L) p).re
  · exact (Service.site_certified N (L*L) p).im

theorem dominate (hσ : Cyclic σ) (hd : 4 ≤ d) (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hz : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*gammaEff N) (hw : cutoff L C c ε ≤ w)
    (hs : w ≤ L/4 ∨ w = L) (hu : w ≤ rows L K (512*m))
    (T j : ℕ) (a : ℕ → SiteReply) :
    ∃ G : Ensemble σ L d → ℝ, Integrable G (productHaar (Index σ L d)) ∧
      (∫ S, G S ∂productHaar (Index σ L d)) ≤ ε ∧
      ∀ S z, Known (action N) (embed S) T j z a →
        tv (measured (action N) (state σ L d (embed S))) (output (inputs z a) K m w) ≤ G S := by
  by_cases hl : L = 1
  · subst L
    refine ⟨fun _ => ε,integrable_const _,by simp,fun S z hv => ?_⟩
    rw [measured_eq,output_eq hv.model,fromWords,if_pos rfl]
    refine (EffectSampler.singleton_tv (hv.model.supplied m) K).trans ?_
    have hb := EffectSampler.finite_budget 1 he hm
    simp only [Nat.cast_one,one_mul] at hb
    linarith
  have hL' : 2 ≤ L := by omega
  letI : Nonempty (Site L) := ⟨⟨0,hL⟩,⟨0,hL⟩⟩
  let H := measurements (L := L) (allowance d T j (L*L) m) m (fun _ => (a (bits (L*L) (512*m)+1)).data)
  obtain ⟨hi,ht⟩ := bound_mean h hL he hm (hz.resolve_left hl) hw hs (shift hσ hL' hd H)
  refine ⟨_,hi,ht,fun S z hv => ?_⟩
  rw [measured_eq,output_eq hv.model]
  have hp := words_tv hσ hL' hd (hv.model.supplied m) K (hu.trans (rows_le _ _ _))
  rw [Article.homogeneous] at hp
  exact hp

/-- A single integrable envelope for every legal transcript, with all
work charged pointwise. The interval includes both specified widths. -/
theorem uniform_access (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
    ∀ T j, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ {L : ℕ}, 1 ≤ L → ∀ Φ : QMap, CPTP Φ →
    ∃ N : QubitChannel, action N = Φ ∧ effect0 N = outputEffect Φ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*gammaEff N) →
      let m := ⌈1/ε⌉₊
      cutoff L C c ε ≤ rows L K (512*m) ∧
      ∀ w, cutoff L C c ε ≤ w → w ≤ rows L K (512*m) → (w ≤ L/4 ∨ w = L) →
      ∀ a : ℕ → SiteReply,
      ∃ G : Ensemble σ L d → ℝ, Integrable G (productHaar (Index σ L d)) ∧
      (∫ S, G S ∂productHaar (Index σ L d)) ≤ ε ∧
      ∀ S z, Known Φ (embed S) T j z a →
        tv (measured Φ (state σ L d (embed S))) (output (inputs z a) K m w) ≤ G S ∧
        ∀ s, ((run (inputs z a) K m w s).2 : ℝ) ≤ (B:ℝ)*(↑(L*L)+2/ε+1)^q := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant hc C
  refine ⟨C,c,K,hC,hc,hk,fun T j => ?_⟩
  have hd' : 4 ≤ d := by omega
  obtain ⟨B,q,hb⟩ := run_polynomial d K T j hd'
  refine ⟨B,q,?_⟩
  intro σ hσ L hL Φ h
  obtain ⟨N,_,rfl⟩ := (cptp_iff Φ).mp h
  refine ⟨N,rfl,(action_effect N).symm,?_⟩
  intro ε he he' hz m
  obtain ⟨hm,hm'⟩ := CyclePrecision.inverse_parameter he he'
  have hs : 1 ≤ ε * (↑(512*m:ℕ) : ℝ) := by unfold m; push_cast; linarith
  refine ⟨ArticleWindow.cutoff_le (H hσ) hK hL he hs,?_⟩
  intro w hw hu hs' a
  obtain ⟨G,hi,ht,hg⟩ := dominate hσ hd' (H hσ) hL he hm hz hw hs' hu T j a
  refine ⟨G,hi,ht,fun S z hv => ⟨hg S z hv,fun s => ?_⟩⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr (hb σ hσ L m w hL hu _ _ _ hv.model s)
  refine hh.trans ?_
  push_cast
  change (m:ℝ) ≤ 2/ε at hm'
  gcongr

end
end Paper.ReviewBlockorder
