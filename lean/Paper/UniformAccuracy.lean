import Paper.UniformProgram

/-! # Theorem 2 with one coefficient on the full accuracy interval -/
set_option autoImplicit false
namespace Paper.UniformAccuracy
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (WidthConstant randomBits)
open Paper.AccuracyInput (Represents read first_exists)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (empirical empirical_fst empirical_equiv)
variable {σ : ℕ → Fin 4} {L d K A k T j : ℕ} {C c γ ε Z : ℝ}


/-- The target is the physical output law, including replacement noise.
The service is regular in the gates. Every binary expansion is allowed. -/
def Guarantee (d K A k T j : ℕ) (R : ℝ) : Prop :=
  ∀ {σ : ℕ → Fin 4}, Cyclic σ →
  ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → ∀ (he : 0 < ε), ε ≤ 1 →
    R * log (1/ε) / ↑(L*L) ≤ γ →
  ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
  let h := first_exists hb he
  let M := (read b h).1
  let μ := productHaar (Index σ L d)
  Fintype.card (FullTape L M) =
      2 ^ (randomBits (L*L) M + (1+randomBits (L*L) 4+randomBits (L*L) 4)) ∧
  ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
    (∀ X, (o X).Model (embed X) γ T j) →
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
      (state σ L d (embed X))) (empirical (fun s => (run (o X) K A k b h s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε

/-- Both binary encodings at the cutoff are sound. The split at nγ = A
is only used in the proof of the overlap estimate. -/
theorem of_scale (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → GroupAssembly.Scale σ d C c)
    (hw : WidthConstant C c K) (hK : 0 < K) (hZ : 0 < Z)
    (dep : ∀ {σ : ℕ → Fin 4}, Cyclic σ → Simulation σ d K Z) :
    ∃ (A k : ℕ) (R : ℝ), 0 < k ∧ 0 < R ∧ ∀ T j : ℕ, Guarantee d K A k T j R := by
  let A := ⌈max (log (8*C)/c) (Z*log 8)⌉₊
  have hA : log (8*C)/c ≤ (A:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hZ8 : Z*log 8 ≤ (A:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  obtain ⟨k,hk,_,hl⟩ := NewMain.choose_cutoff (NewLogScale.delta_pos A)
  obtain ⟨ha,ha'⟩ := NewMain.cap_range hk
  refine ⟨A,k,_,hk,(NewLogScale.capped hZ ha ha').1,?_⟩
  intro T j σ hσ L γ ε hL he he' hr h₀ h₁ b hb h M μ
  refine ⟨run_card (dep hσ) L M,?_⟩
  intro o ho hs F
  unfold F
  cases hp : (NewMain.prefix b k).1 with
  | false =>
    have suff := NewLogScale.sufficient_capped hZ ha ha' he
      (NewMain.prefix_low hb hp) (Nat.mul_pos hL hL) hr
    obtain ⟨B,q,hact⟩ := NewBasic.actual_of_binary (Article.binary_of_simulation dep) T j
    obtain ⟨hi,hm,_⟩ := (hact hσ L γ ε hL he he' suff he h₀ h₁ b hb).2 o ho hs
    simp only [direct_law _ K A b h hp]
    exact ⟨hi,hm⟩
  | true =>
    obtain ⟨hi,hm⟩ := blend_mean (H hσ) hw hK (dep hσ) hL hA hZ8 h₀ h₁ ho hs
    simp only [blend_law _ K A b h hp]
    exact ⟨hi,hm.trans (hl.trans (NewMain.prefix_high hb hp))⟩

/-- For every fixed depth, choose the width, artificial ticket parameter,
prefix length, and noise coefficient before the accuracy or problem size.
The polynomial on every tape applies without any lower bound on γ. -/
theorem theorem_two (hd : 550 ≤ d) :
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧
    ∀ T j : ℕ, Guarantee d K A k T j R ∧ ∃ B q D r : ℕ, Time d K A k T j B q D r := by
  obtain ⟨C,c,hC,hc,H⟩ := NewDepth.uniform_scale hd
  obtain ⟨K,hK,hw⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  have dep : ∀ {σ : ℕ → Fin 4}, Cyclic σ → Simulation σ d K Z :=
    fun {_} hσ => CyclePrecision.simulation_with_constants (H hσ) hw hK hZ hz
  obtain ⟨A,k,R,hk,hR,h⟩ := of_scale H hw hK hZ dep
  exact ⟨K,A,k,R,hK,hk,hR,fun T j => ⟨h T j, run_time d K A k T j⟩⟩

end Paper.UniformAccuracy
