import Paper.AccuracyScan
import Paper.ArticleSampling

/-!
# End-to-end sampling with a binary fractional accuracy input

The program reads the tolerance before requesting gate entries. The time
bound includes scanning the digits through the first one. Either expansion
works at a dyadic boundary. No exact comparison of a real number is used.
-/
set_option autoImplicit false
namespace Paper.Article
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents read first_exists)

def BinaryGuarantee (d K : ℕ) (Z : ℝ) : Prop :=
    ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → ∀ (he : 0 < ε), ε ≤ 1 → Sufficient Z (L*L) γ ε →
    ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
    let hx := first_exists hb he
    let R := read b hx
    let M := R.1
    let μ := productHaar (Index σ L d)
    let W : Ensemble σ L d → ℝ := worst hγ hγ' K M
    let F := fun S (o : Service σ L d) =>
      tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
        (o.distribution K M)
    (Nat.find hx : ℝ) + 1 ≤ log (2/ε) / log 2 ∧
    1 ≤ ε * M ∧ (M:ℝ) ≤ 2/ε ∧
    Fintype.card (Tape L M) = 2 ^ randomBits (L*L) M ∧
    Integrable W μ ∧ (∫ S, W S ∂μ) ≤ ε ∧
    (∀ (S : Ensemble σ L d) (o : Service σ L d),
      o.Model (embed S) γ T j → F S o ≤ W S ∧
      ∀ seed : Tape L M, (R.2:ℝ) + (o.time K M seed : ℝ) ≤
        40*(2/ε+1)^2 + B*(↑(L*L)+2/ε+1)^q) ∧
    ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ S, (o S).Model (embed S) γ T j) →
      Integrable (fun S => F S (o S)) μ ∧ (∫ S, F S (o S) ∂μ) ≤ ε

theorem binary_of_simulation {d K : ℕ} {Z : ℝ}
    (H : ∀ {σ : ℕ → Fin 4}, Cyclic σ → Simulation σ d K Z) :
    BinaryGuarantee d K Z := by
  intro T j
  obtain ⟨B,q,hcost⟩ := Service.polynomial d K T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' hr hγ hγ' b hb hx R M μ W F
  obtain ⟨hl,hu,hlog,hwork⟩ := AccuracyInput.budget hb he hx
  change (M:ℝ) ≤ 2 / ε at hu
  have s := H hσ
  have ha := s.accurate L M γ ε hL he he' hl hr hγ hγ'
  obtain ⟨hi,hmean⟩ := ha.worst_mean
  refine ⟨hlog, hl, hu, s.seed _ _, hi, hmean, ?_, fun _ ho hs => ha.service_mean ho hs⟩
  intro S o hs
  refine ⟨hs.error_le hγ hγ' K M,?_⟩
  intro seed
  apply add_le_add
  · have ht : R.2 ≤ 40*(M+1)^2 := hwork
    have hw := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast at hw
    exact hw.trans (by gcongr)
  · have ht := hcost σ L M (embed S) γ o hγ hγ' hs seed
    have hw := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast at hw
    apply hw.trans
    rw [Nat.cast_mul]
    gcongr

theorem binary_accuracy {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → ∀ (he : 0 < ε), ε ≤ 1 → Sufficient Z (L*L) γ ε →
    ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
    let hx := first_exists hb he
    let R := read b hx
    let M := R.1
    let μ := productHaar (Index σ L d)
    let W : Ensemble σ L d → ℝ := worst hγ hγ' K M
    let F := fun S (o : Service σ L d) =>
      tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
        (o.distribution K M)
    (Nat.find hx : ℝ) + 1 ≤ log (2/ε) / log 2 ∧
    1 ≤ ε * M ∧ (M:ℝ) ≤ 2/ε ∧
    Fintype.card (Tape L M) = 2 ^ randomBits (L*L) M ∧
    Integrable W μ ∧ (∫ S, W S ∂μ) ≤ ε ∧
    (∀ (S : Ensemble σ L d) (o : Service σ L d),
      o.Model (embed S) γ T j → F S o ≤ W S ∧
      ∀ seed : Tape L M, (R.2:ℝ) + (o.time K M seed : ℝ) ≤
        40*(2/ε+1)^2 + B*(↑(L*L)+2/ε+1)^q) ∧
    ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ S, (o S).Model (embed S) γ T j) →
      Integrable (fun S => F S (o S)) μ ∧ (∫ S, F S (o S) ∂μ) ≤ ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := sampling hd
  exact ⟨K,Z,hK,hZ,binary_of_simulation (fun {_} hσ => (H hσ).1)⟩

end Paper.Article
