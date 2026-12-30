import Paper.ReviewBlockorderEndpoints
import Paper.ReviewBlockorderProbability

/-!
# S5 from linear channels and a single measurement-effect oracle

The algorithm receives a gate-entry service varying with the circuit
and one readout service fixed before the circuit draw.  Its readout
queries are measured against the effect of the original linear map.
No Kraus decomposition, diagonalizing basis or exact spectral gap is
passed to the algorithm.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble Reply)
open Paper.EffectSampler (Service SiteReply Tape allowance budget)
open Paper.OracleInput (bits rows)
open Paper.ArticleWindow (cutoff)

variable {σ : ℕ → Fin 4} {L d T j K m w B q : ℕ} {N : QubitChannel} {ε : ℝ}

abbrev Entries (σ : ℕ → Fin 4) (L d : ℕ) :=
  Index σ L d → EdgeSpace → EdgeSpace → Bool → ℕ → Reply

def inputs (z : Entries σ L d) (a : ℕ → SiteReply) : Service σ L d :=
  ⟨z,fun _ => a⟩

/-- The four real components of the fixed readout effect and the gate
entries are the only numerical accesses in this specialization. -/
structure Known (Φ : QMap) (U : Gates σ L d) (T j : ℕ)
    (z : Entries σ L d) (a : ℕ → SiteReply) : Prop where
  re : ∀ k u v p, (z k u v false p).Certified p (T*(L*L+p+1)^j) ((U k).val u v).re
  im : ∀ k u v p, (z k u v true p).Certified p (T*(L*L+p+1)^j) ((U k).val u v).im
  top : ∀ p, (a p).tl.Certified p (T*(L*L+p+1)^j) (outputEffect Φ 0 0).re
  bottom : ∀ p, (a p).br.Certified p (T*(L*L+p+1)^j) (outputEffect Φ 1 1).re
  offRe : ∀ p, (a p).re.Certified p (T*(L*L+p+1)^j) (outputEffect Φ 0 1).re
  offIm : ∀ p, (a p).im.Certified p (T*(L*L+p+1)^j) (outputEffect Φ 0 1).im

theorem Known.model {U : Gates σ L d} {z : Entries σ L d} {a : ℕ → SiteReply}
    (h : Known (action N) U T j z a) : (inputs z a).Model U (fun _ => N) T j := by
  refine ⟨h.re,h.im,fun _ p => ?_⟩
  constructor <;> rw [← action_effect N]
  · exact h.top p
  · exact h.bottom p
  · exact h.offRe p
  · exact h.offIm p

noncomputable section

def Accurate (Φ : QMap) (σ : ℕ → Fin 4) (L d K T j B q w : ℕ) (ε : ℝ) : Prop :=
  let m := ⌈1/ε⌉₊
  ∀ (z : Ensemble σ L d → Entries σ L d) (a : ℕ → SiteReply),
  (∀ k x y u p, Measurable (fun S => (z S k x y u p).data)) →
  (∀ S, Known Φ (embed S) T j (z S) a) →
  let μ := productHaar (Index σ L d)
  let F := fun S => tv (measured Φ (state σ L d (embed S))) (output (inputs (z S) a) K m w)
  Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧ ∀ S s,
    ((run (inputs (z S) a) K m w s).2 : ℝ) ≤ (B:ℝ)*(↑(L*L)+2/ε+1)^q

theorem accurate (g : Guarantee σ L d K ⌈1/ε⌉₊ w N ε) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : ∀ n m, budget d K (allowance d T j n m) n m ≤ B*(n+m+1)^q) :
    Accurate (action N) σ L d K T j B q w ε := by
  unfold Accurate
  intro m z a hz ha μ F
  have ho : Service.Regular (fun S => inputs (z S) a) := ⟨hz⟩
  obtain ⟨hi,ht,hc⟩ := g T j _ (fun _ => (a (bits (L*L) (512*m)+1)).data)
    ho (fun _ => rfl) (fun S => (ha S).model)
  simp only [F,measured_eq]
  refine ⟨hi,ht,fun S s => ?_⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((hc S s).trans (hb (L*L) m))
  refine hh.trans ?_
  push_cast
  have hm : (m:ℝ) ≤ 2/ε := (CyclePrecision.inverse_parameter he he').2
  gcongr

/-- The choice of constants precedes all channels, schedules and
problem sizes. The polynomial coefficients depend additionally on the
service cost bound. The first width is supplied as an integer. Setting
the second width gives exactly the computed sampler by run_rows. -/
theorem channel (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
    ∀ T j, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ {L : ℕ}, 1 ≤ L → ∀ Φ : QMap, CPTP Φ →
    ∃ N : QubitChannel, action N = Φ ∧ effect0 N = outputEffect Φ ∧
      (Φ 1 ≠ 1 → 0 < gammaEff N) ∧
      (∀ w : ℕ, 1 ≤ w → w ≤ L/4 →
        (∫ S, tv (measured Φ (state σ L d (embed S))) (ideal N w S)
          ∂productHaar (Index σ L d)) ≤
          C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*gammaEff N)))) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*gammaEff N) →
      Accurate Φ σ L d K T j B q (cutoff L C c ε) ε ∧
      Accurate Φ σ L d K T j B q (rows L K (512*⌈1/ε⌉₊)) ε := by
  obtain ⟨C,c,K,hC,hc,hK,hp,H⟩ := explicit hd
  refine ⟨C,c,K,hC,hc,hK,fun T j => ?_⟩
  obtain ⟨B,q,hb⟩ := hp T j
  refine ⟨B,q,?_⟩
  intro σ hσ L hL Φ h
  obtain ⟨N,_,rfl,he,hn,_⟩ := readout_of_cptp h
  obtain ⟨hi,hg⟩ := H hσ hL N
  refine ⟨N,rfl,he,hn,?_,?_⟩
  · simpa only [measured_eq] using hi
  intro ε he he' hz
  obtain ⟨_,h₁,h₂⟩ := hg he (CyclePrecision.inverse_parameter he he').1 hz
  exact ⟨accurate h₁ he he' hb,accurate h₂ he he' hb⟩

end
end Paper.ReviewBlockorder
