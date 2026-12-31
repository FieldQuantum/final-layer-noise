import Paper.RouteNonunital
import Paper.ReviewBlockorderAccess
import Paper.ReviewIterateRate

/-!
# arXiv S5. The two output bounds and a charged implementation

The channel is a complex-linear CPTP map. Its Kraus presentation is used
in the proof of the ideal estimate. The program only reads the entries of
gates and a single effect, shared by the sites and fixed before the Haar draw.
The same integer request governs the law, fair tape and time charge.
-/

set_option autoImplicit false

namespace Paper.NewChannel
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.RouteNonunital (effective effective_eq)
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.EffectSampler (SiteReply Tape allowance budget)
open Paper.OracleInput (bits rows randomBits WidthConstant)
open Paper.ArticleWindow (cutoff)
noncomputable section

variable {σ : ℕ → Fin 4} {L d T j K m B q : ℕ} {C c ε Z : ℝ}
  {Φ : QMap}

/-- Both S1 bounds for the physical noisy output. The full history is exact
even for one site, where there is no gate into which to absorb a rotation. -/
def Ideal (σ : ℕ → Fin 4) (L d : ℕ) (C c : ℝ) (Φ : QMap) (h : CPTP Φ) : Prop :=
  ∃ N : QubitChannel, action N = Φ ∧ effect0 N = outputEffect Φ ∧
    effective h = gammaEff N ∧
    (∀ w ≥ L, ∀ S : Ensemble σ L d,
      ideal N w S = measured Φ (state σ L d (embed S))) ∧
    ∀ w : ℕ, 1 ≤ w → w ≤ L/4 →
      let n : ℝ := ↑(L*L)
      let μ := productHaar (Index σ L d)
      let F := fun S => tv (measured Φ (state σ L d (embed S))) (ideal N w S)
      Integrable F μ ∧
      (∫ S, F S ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*effective h))) ∧
      (∫ S, F S ∂μ) ≤ C * n^3 * (exp (-c*w) + exp (-c*(n*effective h)))

theorem ideal_of_scale (hd : 4 ≤ d) (hC : 1 ≤ C) (hσ : Cyclic σ)
    (p : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L) (h : CPTP Φ) :
    Ideal σ L d C c Φ h := by
  obtain ⟨N,_,ha,he,_,hm⟩ := readout_of_cptp h
  have hg := effective_eq h ha
  refine ⟨N,ha,he,hg,fun _ hw S => (ideal_full N S hw).trans (hm _).symm,?_⟩
  intro w hw hw' n μ F
  have hn : 1 ≤ n := Nat.one_le_cast.mpr (Nat.mul_pos hL hL)
  have hγ := (Heterogeneous.channel_bounds N).1
  have hx := ideal_mean hσ (by omega : 2 ≤ L) hd N w
  have hi : Integrable F μ ∧ (∫ S, F S ∂μ) ≤ retainedError σ L d w (gammaEff N) := by
    simp only [F, hm]
    exact hx
  have hu : (∫ S, F S ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*effective h))) := by
    rw [hg]
    exact hi.2.trans (p.short L w _ hL hw' hγ.1 hγ.2)
  exact ⟨hi.1,hu,hu.trans (ReviewIterate.Rate.cubic (zero_le_one.trans hC) hn)⟩

/-- The output probability is a count over the same tapes on which time is
charged. Gate data are measurable functions of the circuit. The effect
service is fixed. No spectral data are inputs to the sampler. -/
def AtRequest (Φ : QMap) (σ : ℕ → Fin 4) (L d K T j B q m : ℕ) (ε : ℝ) : Prop :=
  let n := L*L
  let w := rows L K (512*m)
  Fintype.card (Tape L m) = 2 ^ randomBits n (512*m) ∧
  ∀ (z : Ensemble σ L d → Entries σ L d) (a : ℕ → SiteReply),
    (∀ k x y u p, Measurable (fun S => (z S k x y u p).data)) →
    (∀ S, Known Φ (embed S) T j (z S) a) →
    let μ := productHaar (Index σ L d)
    let Q := fun S => output (inputs (z S) a) K m w
    let F := fun S => tv (measured Φ (state σ L d (embed S))) (Q S)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
    ∀ S, (∀ x, Q S x =
      ((univ.filter fun s : Tape L m => (run (inputs (z S) a) K m w s).1 = x).card : ℝ) /
      (2:ℝ)^randomBits n (512*m)) ∧
      ∀ s, ((run (inputs (z S) a) K m w s).2 : ℝ) ≤ (B:ℝ)*((n:ℝ)+2/ε+1)^q

theorem request_of_scale (hd : 4 ≤ d) (hW : WidthConstant C c K)
    (hσ : Cyclic σ) (p : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L)
    (h : CPTP Φ) (he : 0 < ε) (hm : 1 ≤ ε*m) (hm' : (m:ℝ) ≤ 2/ε)
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*effective h)
    (hb : ∀ n m, budget d K (allowance d T j n m) n m ≤ B*(n+m+1)^q) :
    AtRequest Φ σ L d K T j B q m ε := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff _).mp h
  rw [effective_eq h (N := N) rfl] at hr
  have hm₁ : 1 ≤ ε * (↑(512*m:ℕ) : ℝ) := by push_cast; linarith
  have hw := ArticleWindow.cutoff_le p hW hL he hm₁
  have hs : rows L K (512*m) ≤ L/4 ∨ rows L K (512*m) = L := by
    unfold rows
    dsimp only
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  have g := ReviewBlockorder.admissible hσ hd p hL he hm hr hw hs le_rfl
  unfold AtRequest
  intro n w
  refine ⟨OracleInput.seed_size _ _,?_⟩
  intro z a hz ha μ Q F
  have ho : EffectSampler.Service.Regular (fun S => inputs (z S) a) := ⟨hz⟩
  obtain ⟨hi,ht,hc⟩ := g T j _ (fun _ => (a (bits (L*L) (512*m)+1)).data)
    ho (fun _ => rfl) (fun S => (ha S).model)
  simp only [F, measured_eq]
  refine ⟨hi,ht,fun S => ⟨output_count _ _ _ _,?_⟩⟩
  intro s
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((hc S s).trans (hb n m))
  refine hh.trans ?_
  push_cast
  gcongr

end
end Paper.NewChannel
