import Paper.EffectServiceWorst

/-!
# Expected error of heterogeneous service sampling

The common upper envelope is independent of the gate service and its
time bound. The ordinary mean for a specific service needs measurable
gate data. Padding lengths and charges can be arbitrary. Effect data
are fixed before drawing the Haar circuit.
-/

set_option autoImplicit false
namespace Paper.EffectSampler
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.CycleCircuit Paper.EffectPrecision Paper.Heterogeneous
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble Raw Sufficient inverse_parameter)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K m A T j : ℕ} {M : Site L → QubitChannel}
  {a : Effects L} {Z ε : ℝ}

namespace Service

theorem worstAt_mean (hε : 0 ≤ ε) (h : ∀ B, Meets σ L d K B m M a ε) (A : ℕ) :
    (∫ S, worstAt M a K m A S ∂productHaar (Index σ L d)) ≤ ε := by
  by_cases hs : ∃ (X : Ensemble σ L d) (z : Raw σ L d), Supplied (embed X) M A m z a
  · obtain ⟨X,z,hz⟩ := hs
    let B := A + (request d (L*L) m + 2)
    have hab : A ≤ B := Nat.le_add_right _ _
    obtain ⟨G,hi,he,hg⟩ := h B
    refine (integral_mono (worstAt_integrable M a K m A) hi ?_).trans he
    intro S
    obtain ⟨v,hv⟩ := hz.other_gates (embed S) hab (Nat.le_add_left _ _)
    have hG : 0 ≤ G S :=
      le_trans (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) (hg S v hv)
    apply (worstAt_mono M a K m S hab).trans
    refine Real.iSup_le (fun t => ?_) hG
    unfold contribution
    split
    · exact hg S t ‹_›
    · exact hG
  · have he : worstAt (σ := σ) (d := d) M a K m A = fun _ => 0 := by
      funext S
      apply le_antisymm _ (worstAt_bounds M a K m A S).1
      refine Real.iSup_le (fun z => ?_) le_rfl
      exact le_of_eq (if_neg (fun hz => hs ⟨S,z,hz⟩))
    rw [he,integral_zero]
    exact hε

theorem worst_mean (hε : 0 ≤ ε) (h : ∀ A, Meets σ L d K A m M a ε) :
    let μ := productHaar (Index σ L d)
    let W : Ensemble σ L d → ℝ := worst M a K m
    Integrable W μ ∧ (∫ S, W S ∂μ) ≤ ε := by
  intro μ W
  have hi : Integrable W μ := worst_integrable M a K m
  have ht := integral_tendsto_of_tendsto_of_monotone
    (fun A => worstAt_integrable M a K m A) hi
    (Filter.Eventually.of_forall (worstAt_mono M a K m))
    (Filter.Eventually.of_forall fun S => tendsto_atTop_ciSup (worstAt_mono M a K m S)
      ⟨1,by rintro _ ⟨A,rfl⟩; exact (worstAt_bounds M a K m A S).2⟩)
  exact ⟨hi,le_of_tendsto ht (Filter.Eventually.of_forall (worstAt_mean hε h))⟩

theorem Model.error_le {S : Ensemble σ L d} {o : Service σ L d}
    (h : o.Model (embed S) M T j) (K m : ℕ) :
    tv (target M S) (o.distribution K m) ≤ worst M (o.effects m) K m S := by
  let A := allowance d T j (L*L) m
  apply le_trans _ (worstAt_le M (o.effects m) K m A S)
  apply le_trans _ (contribution_le M (o.effects m) K m A (o.transcript m) S)
  simp only [contribution,A,if_pos (h.supplied m),h.distribution_eq,le_refl]

structure Regular (o : Ensemble σ L d → Service σ L d) : Prop where
  entries : ∀ k x y q p, Measurable fun S => ((o S).entry k x y q p).data

theorem Regular.transcript {o : Ensemble σ L d → Service σ L d} (h : Regular o) (m : ℕ) :
    Measurable fun S => (o S).transcript m := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun x =>
    measurable_pi_lambda _ fun y => ?_
  exact (h.entries k x y false _).prodMk (h.entries k x y true _)

theorem mean {o : Ensemble σ L d → Service σ L d}
    (h : Meets σ L d K (allowance d T j (L*L) m) m M a ε)
    (ho : Regular o) (ha : ∀ S, (o S).effects m = a)
    (hs : ∀ S, (o S).Model (embed S) M T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (target M S) ((o S).distribution K m)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε := by
  intro μ F
  have he : F = fun S => tv (target M S)
      (law (allowance d T j (L*L) m) K m ((o S).transcript m) a) := by
    funext S
    simp only [F,(hs S).distribution_eq,ha S]
  rw [he]
  exact h.mean (ho.transcript m) (fun S => ha S ▸ (hs S).supplied m)

theorem count_law (o : Service σ L d) (K m : ℕ) (x : Site L → Bool) :
    o.distribution K m x =
      ((univ.filter fun s : Tape L m => o.draw K m s = x).card : ℝ) /
        (2:ℝ)^OracleInput.randomBits (L*L) (512*m) := by
  unfold distribution LabelWords.empirical Tape
  rw [OracleInput.seed_size]
  norm_cast

end Service

theorem Simulation.service_expected [Nonempty (Site L)] (h : Simulation σ d K Z)
    (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hm : 1 ≤ ε*m)
    (hr : Sufficient Z (L*L) (common M) ε) {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (ha : ∀ S, (o S).effects m = a)
    (hs : ∀ S, (o S).Model (embed S) M T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (target M S) ((o S).distribution K m)
    (∀ S s, (o S).time K m s ≤ budget d K (allowance d T j (L*L) m) (L*L) m) ∧
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε :=
  ⟨fun S s => (hs S).time_le h.cyclic hL h.depth K m s,
    Service.mean (h.accurate hL he he' hm hr a) ho ha hs⟩

/-- Worst-case and ordinary expectation guarantees for the same
service program. The width and degree of the time polynomial can be
chosen before the grid size and the channel family. -/
def OracleGuarantee (σ : ℕ → Fin 4) (d K : ℕ) (Z : ℝ) : Prop :=
  ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L : ℕ) [Nonempty (Site L)]
    (M : Site L → QubitChannel) (ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    Sufficient Z (L*L) (common M) ε → ∀ a : Effects L,
    let m := ⌈1/ε⌉₊
    let μ := productHaar (Index σ L d)
    let W : Ensemble σ L d → ℝ := Service.worst M a K m
    let F := fun S (o : Service σ L d) => tv (target M S) (o.distribution K m)
    Fintype.card (Tape L m) = 2 ^ OracleInput.randomBits (L*L) (512*m) ∧
    Integrable W μ ∧ (∫ S, W S ∂μ) ≤ ε ∧
    (∀ (S : Ensemble σ L d) (o : Service σ L d),
      o.Model (embed S) M T j → o.effects m = a → F S o ≤ W S ∧
      ∀ s : Tape L m, (o.time K m s : ℝ) ≤ B*(↑(L*L)+2/ε+1)^q) ∧
    ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ S, (o S).effects m = a) → (∀ S, (o S).Model (embed S) M T j) →
      Integrable (fun S => F S (o S)) μ ∧ (∫ S, F S (o S) ∂μ) ≤ ε

theorem Simulation.service (h : Simulation σ d K Z) : OracleGuarantee σ d K Z := by
  intro T j
  obtain ⟨B,q,hc⟩ := Service.polynomial d K T j h.depth
  refine ⟨B,q,?_⟩
  intro L _ M ε hL he he' hr a m μ W F
  obtain ⟨hm,hm'⟩ := inverse_parameter he he'
  have ha (A : ℕ) : Meets σ L d K A m M a ε := h.accurate hL he he' hm hr a
  obtain ⟨hi,hw⟩ := Service.worst_mean he.le ha
  refine ⟨OracleInput.seed_size _ _,hi,hw,?_,fun _ ho hf hs => Service.mean (ha _) ho hf hs⟩
  intro S o hs hf
  refine ⟨by simpa only [F,W,hf] using hs.error_le K m,?_⟩
  intro s
  have hb := (Nat.cast_le (α := ℝ)).mpr (hc σ h.cyclic L m hL (embed S) M o hs s)
  push_cast at hb
  apply hb.trans
  rw [Nat.cast_mul]
  gcongr

theorem service_article :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ (K : ℕ) (Z : ℝ),
      0 < K ∧ 0 < Z ∧ OracleGuarantee standard d K Z := by
  obtain ⟨d₀,h₀,H⟩ := standard_simulation
  refine ⟨d₀,h₀,fun d hd => ?_⟩
  obtain ⟨K,Z,h⟩ := H d hd
  exact ⟨K,Z,h.width,h.rate,h.service⟩

end
end Paper.EffectSampler
