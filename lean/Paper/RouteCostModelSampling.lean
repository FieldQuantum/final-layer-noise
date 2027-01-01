import Paper.RouteCostModel
import Paper.ArticleWindowIntegrals

/-!
# Mean error and bit costs for the same service and tapes

For a fixed schedule the input service selects measurable dyadic answers
from the exact circuit. Both the supplied width and the computed width
are covered by a single choice of constants. The time guarantee is
pointwise in the circuit and tape. Only the TV error is averaged.
-/

set_option autoImplicit false
namespace Paper.RouteCostModel
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.ChannelsConcrete Paper.Sampler
open Paper.OracleInput (allowance request digitFactor rows rows_le)
open Paper.SpecialUnitary (embed productHaar)

variable {σ : ℕ → Fin 4} {L d T j : ℕ} {γ : ℝ}

noncomputable def suppliedLaw (o : Service σ L d) (w M : ℕ) :=
  LabelWords.empirical (fun s : Tape L M => (Methods.invokeWidth o w M s).1)

theorem supplied_law {o : Service σ L d} {U : Gates σ L d}
    (ho : o.Model U γ T j) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w M : ℕ) :
    suppliedLaw o w M = ArticleWindow.after (allowance d T j (L*L) M) M w
      (o.transcript M) (o.scalar M) := by
  simp only [suppliedLaw,ArticleWindow.after,Methods.invokeWidth_eq ho h₀ h₁]

/-- S1, S2 and Methods Eq. (12) at the printed loss threshold. The
first law takes the TV of the retained output before averaging masks.
The two full output laws include the finite mask and independent fill.
Their widths are respectively computed by the program and supplied as
the integer ceiling with the full-history switch. -/
theorem physical (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      ∀ T j : ℕ, ∃ B q : ℕ,
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ X, (o X).Model (embed X) γ T j) →
      let M := ⌈1/ε⌉₊
      let n := L*L
      let w := rows L K M
      let u := ArticleWindow.cutoff L C c ε
      let μ := productHaar (Index σ L d)
      let P := fun X : Ensemble σ L d =>
        noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X))
      let F := fun X => ∑ S, maskWeight γ S * (o X).loss K M S X
      let G := fun X => tv (P X) ((o X).distribution K M)
      let H := fun X => tv (P X) (suppliedLaw (o X) u M)
      u ≤ w ∧ Fintype.card (Call σ L d) ≤ 16*d*n+1 ∧
      request d n M ≤ digitFactor d (1/c) * n ∧
      (Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε) ∧
      (Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε) ∧
      (Integrable H μ ∧ (∫ X, H X ∂μ) ≤ ε) ∧
      ∀ X, (∀ i, ReadBound (o X) (embed X) γ M (digitFactor d (1/c)) T j i) ∧
        (∀ (S : Finset (Site L)) (s : KeptTape S M),
          (o X).timeRetained K M S s ≤ B*(n+1)^q*2^(24*d*(w+d))) ∧
        ∀ s : Tape L M, (o X).time K M s ≤ B*(n+1)^q*2^(24*d*(w+d)) ∧
          Methods.timeWidth (o X) u M s ≤ B*(n+1)^q*2^(24*d*(u+d)) := by
  obtain ⟨C,c,K,hC,hc,hK,_,hmean⟩ := ReviewOracle.sampling hd
  refine ⟨C,c,K,hC,hc,hK,?_⟩
  intro T j
  obtain ⟨B,q,htime⟩ := service_budget hC hc (show 1 ≤ d by omega) K T j
  obtain ⟨_,_,hm⟩ := hmean T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' h₀ h₁ hr o ho hs M n w u μ P F G H
  obtain ⟨hw,hu,_,_,hf,hg⟩ := hm hσ hL he he' h₀ h₁ hr
  obtain ⟨hcount,hprec,_,_,_,hkept,hfull⟩ := htime σ L γ ε hL he he' h₀ h₁ hr
  refine ⟨hw,hcount,hprec,hf (fun _ => o) (fun _ => ho.entries)
    (fun _ X => (hs X).entries),hg o ho hs,?_,?_⟩
  · simp only [H,P,fun X => supplied_law (hs X) h₀ h₁ u M]
    exact (hu.service_mean ho hs).2.2
  · intro X
    obtain ⟨ha,_,hb⟩ := hfull _ _ (hs X)
    exact ⟨ha,(hkept _ _ (hs X).entries).2.2,fun s =>
      ⟨(hb s).1,(hb s).2 u (hw.trans (rows_le L K M))⟩⟩

end Paper.RouteCostModel
