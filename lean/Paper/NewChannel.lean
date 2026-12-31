import Paper.NewChannelCore
import Paper.AccuracyScan

/-!
# arXiv Corollary 2 and the S5 channel theorem

One depth-dependent constant Z suffices in both logarithmic rate conditions.
K is the integer width multiplier. The channel and size may vary after the
time polynomial has been fixed. For one site there is no rate condition.
-/

set_option autoImplicit false
namespace Paper.NewChannel
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.RouteNonunital (effective)
open Paper.OracleInput (WidthConstant)
open Paper.AccuracyInput (Represents read first_exists)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K m : ℕ} {C c ε Z : ℝ} {Φ : QMap}

/-- The sharp rate and the basic one are each sufficient. -/
def Rate (L : ℕ) (Z γ ε : ℝ) : Prop :=
  let n : ℝ := ↑(L*L)
  L = 1 ∨ Z * log (2/ε) / n ≤ γ ∨ Z * log (n/ε) / n ≤ γ

/-- For a fixed depth, the same schedules work for the linear CPTP channel
and every reciprocal accuracy request in the indicated factor-two range. -/
structure Guarantees (d : ℕ) (C c : ℝ) (K : ℕ) (Z : ℝ) : Prop where
  spectral : ∀ (Φ : QMap) (h : CPTP Φ),
    (0 ≤ effective h ∧ effective h ≤ 1) ∧ (Φ 1 ≠ 1 → 0 < effective h)
  exact_output : ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ), 1 ≤ L → ∀ (Φ : QMap) (h : CPTP Φ), Ideal σ L d C c Φ h
  finite : ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L : ℕ), 1 ≤ L →
    ∀ (Φ : QMap) (h : CPTP Φ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    Rate L Z (effective h) ε →
    ∀ m : ℕ, 1 ≤ ε*m → (m:ℝ) ≤ 2/ε → AtRequest Φ σ L d K T j B q m ε

theorem of_scale (hd : 4 ≤ d) (hC : 1 ≤ C) (hW : WidthConstant C c K) (hZ : 0 < Z)
    (hz : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z*log (2/ε))
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → GroupAssembly.Scale σ d C c) :
    Guarantees d C c K Z := by
  constructor
  · intro Φ h
    obtain ⟨N,_,ha,_,hn,_⟩ := readout_of_cptp h
    rw [RouteNonunital.effective_eq h ha]
    exact ⟨(Heterogeneous.channel_bounds N).1,hn⟩
  · exact fun {_} hσ _ hL _ h => ideal_of_scale hd hC hσ (H hσ) hL h
  · intro T j
    obtain ⟨B,q,hb⟩ := EffectSampler.budget_polynomial d K
      (EffectSampler.allowance_polynomial d T j)
    refine ⟨B,q,?_⟩
    intro σ hσ L hL Φ h ε he hu hr m hm hm'
    refine request_of_scale hd hW hσ (H hσ) hL h he hm hm' ?_ hb
    have hn : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
    rcases hr with hl | hs | hb'
    · exact Or.inl hl
    · right
      rw [mul_comm _ (effective h)]
      exact (hz ε he hu).trans ((div_le_iff₀ hn).mp hs)
    exact (CyclePrecision.rate_of_sufficient hZ hL he (Or.inr hb')).imp_right
      ((hz ε he hu).trans ·)

/-- General noise, strong and basic output bounds, and charged simulation.
The effect service is static and the gate service is measurable in the
Haar input, as specified in AtRequest. -/
theorem readout (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ),
      1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧ Guarantees d C c K Z := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hK,hW⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  exact ⟨C,c,K,Z,hC,hc,hK,hZ,of_scale (by omega) hC hW hZ hz H⟩

/-- The particular request selected by scanning the binary tolerance.
The first cost term pays for the scan. AtRequest pays the second term
for the very same m and every random tape. -/
theorem binary (g : Guarantees d C c K Z) (T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L : ℕ), 1 ≤ L →
    ∀ (Φ : QMap) (h : CPTP Φ) (ε : ℝ) (he : 0 < ε), ε ≤ 1 →
      Rate L Z (effective h) ε →
      ∀ (b : ℕ → Bool) (hb : Represents b ε),
      let hx := first_exists hb he
      let r := read b hx
      (Nat.find hx : ℝ) + 1 ≤ log (2/ε) / log 2 ∧
      (r.2:ℝ) ≤ 40*(2/ε+1)^2 ∧
      AtRequest Φ σ L d K T j B q r.1 ε := by
  obtain ⟨B,q,hg⟩ := g.finite T j
  refine ⟨B,q,?_⟩
  intro σ hσ L hL Φ h ε he hu hr b hb hx r
  obtain ⟨hl,hi,hn,hw⟩ := AccuracyInput.budget hb he hx
  refine ⟨hn,?_,hg hσ L hL Φ h ε he hu hr r.1 hl hi⟩
  have hs := (Nat.cast_le (α := ℝ)).mpr hw
  push_cast at hs
  exact hs.trans (by gcongr)

end
end Paper.NewChannel
