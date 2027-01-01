import Paper.ReleaseLayout
import Paper.ReleaseAbstract

/-!
# Simultaneous finite-bit sampling theorem

The circuit size and public layout determine the cells. The caller
provides a binary accuracy prefix and two arrays of signed numerators.
The code receives no real tolerance, gates, channel or probability law.
The outer quantification over binary expansions permits either expansion
of a dyadic accuracy. Prices are for the paper's binary access model.
-/
set_option autoImplicit false
namespace Paper.ReleaseEncoding
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.ReleaseUniform
open Paper.UniformAccuracy (FullTape)
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (digitFactor)
open Paper.AccuracyInput (Represents first_exists)
open Paper.DepthGeometry (Cyclic)
variable {σ : ℕ → Fin 4} {L d K A k T j q : ℕ} {γ ε R B : ℝ}

/-- The return value is a bit string together with the charged work.
The sign and magnitude of every requested component are finite fields. -/
def sample (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    (Site L → Bool) × ℕ :=
  run K A p (load T j y) s

/-- The run-time bound is unconditional in the physical noise level.
For the accuracy part, compute the empirical law over the full tape before
taking TV and then integrate over the independent SU(4) gates. -/
def Sampling (d K A k : ℕ) (R : ℝ) (T j : ℕ) (B : ℝ) (q : ℕ) : Prop :=
  ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
    (∃ b : ℕ → Bool, Represents b ε) ∧
    ∀ (b : ℕ → Bool) (hb : Represents b ε),
    let m := cells k (first_exists hb he)
    let w := fun i : Fin m => b i.val
    ∃ hw : ∃ i, pad w i = true,
    let p := prepare k w hw
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
    ∀ γ : ℝ, ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
    let n := L*L
    let μ := productHaar (Index σ L d)
    Fintype.card ((Fin m → Bool) × Tables σ L d p.M × FullTape L p.M) =
      2 ^ count σ L d m p.M ∧
    (∃ y : Ensemble σ L d → Tables σ L d p.M, RegularTables y ∧ ∀ X, Sound X γ (y X)) ∧
    (∀ (X : Ensemble σ L d) (y : Tables σ L d p.M), Sound X γ y →
      ∀ s : FullTape L p.M, ((sample T j K A p y s).2:ℝ) ≤ B*(↑n/ε)^q) ∧
    (R*log (1/ε) ≤ n*γ →
      count σ L d m p.M ≤ budget d k (digitFactor d (factor R))*n^2 ∧
      ∀ y : Ensemble σ L d → Tables σ L d p.M, RegularTables y →
        (∀ X, Sound X γ (y X)) →
        let f := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
          (LabelWords.empirical (fun s => (sample T j K A p (y X) s).1))
        Measurable f ∧ Integrable f μ ∧ (∫ X, f X ∂μ) ≤ ε ∧
        ∀ t : ℝ, 0 < t → μ.real {X | t < f X} ≤ ε/t ∧ 1-ε/t ≤ μ.real {X | f X ≤ t})

theorem of_program (H : Guarantee d K A k R) :
    ∀ T j : ℕ, ∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Sampling d K A k R T j B q := by
  intro T j
  obtain ⟨ha,B,hB,q,ht⟩ := H (T+16) (j+1)
  refine ⟨B,hB,q,?_⟩
  intro ε he hu
  obtain ⟨hrep,h⟩ := ha ε he hu
  refine ⟨hrep,?_⟩
  intro b hb m w
  obtain ⟨_,⟨hw,hp⟩,hprogram⟩ := h b hb
  refine ⟨hw,?_⟩
  rw [hp]
  intro p σ hσ L hL γ h₀ h₁ n μ
  refine ⟨count_card _ _ _ _ _,exists_tables σ L d p.M h₀ h₁,?_,?_⟩
  · intro X y hy s
    exact ht hL h₀ h₁ he hu b hb X _ (load_valid T j h₀ h₁ hy) s
  · intro hr
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
    have hr' : R * log (1/ε) / n ≤ γ := (div_le_iff₀ hn).mpr (hr.trans_eq (mul_comm _ _))
    obtain ⟨hbits,hm⟩ := (hprogram hσ L γ hL h₀ h₁).2.2.2 hr'
    refine ⟨total σ k (first_exists hb he) hL hbits,?_⟩
    intro y hy hs
    exact hm _ (load_data T j hy) (fun X => load_valid T j h₀ h₁ (hs X))

/-- Theorem 1’s rate implies the Theorem 2 test on every positive size.
The same uniform program can thus serve either printed theorem. -/
theorem basic_rate (hR : 0 < R) (hL : 1 ≤ L) (he : 0 < ε)
    (hr : R*log (↑(L*L)/ε) ≤ ↑(L*L)*γ) :
    R*log (1/ε) ≤ ↑(L*L)*γ := by
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (div_le_div_of_nonneg_right hn he.le)) hR.le).trans hr

/-- All response tariffs, including prepaid words at T=0, are allowed
after selecting K, A, k and R as functions only of the fixed depth. -/
theorem finite_bit (hd : 550 ≤ d) :
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧
      ∀ T j : ℕ, ∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Sampling d K A k R T j B q := by
  obtain ⟨K,A,k,R,hK,hk,hR,H⟩ := theorem_two hd
  exact ⟨K,A,k,R,hK,hk,hR,of_program H⟩

/-- A joint entry point for the exact window bounds, all three
corollaries, the two direct rates, and the additional uniform program. -/
theorem complete (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧
      ArxivResults.Results d C c K Z ∧
      ∃ (A k : ℕ) (R : ℝ), 0 < k ∧ 0 < R ∧
      ∀ T j : ℕ,
        (∃ P : ℝ, 0 < P ∧ ∃ p : ℕ,
          ReleaseRates.InversePowers d K T j Z P p ∧ ReleaseRates.FixedErrors d K T j Z P p) ∧
        (∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Sampling d K A k R T j B q) := by
  obtain ⟨C,c,K,Z,hC,hc,hK,hZ,H⟩ := ArxivResults.complete hd
  obtain ⟨A,k,R,hk,hR,h⟩ := of_results H
  exact ⟨C,c,K,Z,hC,hc,hK,hZ,H,A,k,R,hk,hR,
    fun T j => ⟨ReleaseRates.both hZ H T j,of_program h T j⟩⟩

end Paper.ReleaseEncoding
