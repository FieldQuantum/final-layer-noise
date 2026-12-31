import Paper.NewBranchBatch
import Paper.NewBasicBudget

/-!
# Finite requests and a single polynomial for both sampling theorems

The time bound applies before the loss condition is imposed. It covers
the binary input scan and every tape, with no measurability requirement
on timing or padding. Average TV uses the law of precisely this loop,
given measurable numerical answers at the finite set of requests.
-/
set_option autoImplicit false
namespace Paper.NewBranch
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents first_exists)
open Paper.RouteCostModel (Call call_count)

variable {σ : ℕ → Fin 4} {d K T j L M : ℕ} {ε γ Z : ℝ}

/-- Turn the binary-input estimate into a polynomial in one variable.
The multiplier and exponent do not use the tolerance or lattice size. -/
theorem monomial (B q : ℕ) {n ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (hu : ε ≤ 1) :
    40 * (2/ε + 1)^2 + 3 * B * (n + 2/ε + 1)^q ≤
      (360 + 3 * (B:ℝ) * 4^q) * (n/ε)^(q+2) := by
  have h₁ : n ≤ n/ε := (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by linarith) hu)
  have h₂ : 1/ε ≤ n/ε := div_le_div_of_nonneg_right hn he.le
  have h₃ := hn.trans h₁
  have h₂' : 2 / ε = 2 * (1 / ε) := by ring
  have h₄ : 2/ε + 1 ≤ 3 * (n/ε) := by linarith
  have h₅ : n + 2/ε + 1 ≤ 4 * (n/ε) := by linarith
  calc
    _ ≤ 40 * (3 * (n/ε))^2 + 3 * B * (4 * (n/ε))^q := by gcongr
    _ = 360 * (n/ε)^2 + (3 * B * 4^q) * (n/ε)^q := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₃ (by omega)) (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₃ (by omega)) (by positivity))

/-- A single bound works for every reply tariff bounded by A and r.
Padding the tariffs allows the witness at (16,1). -/
theorem finite_time (d K A r : ℕ) (hA : 16 ≤ A) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {T j : ℕ}, T ≤ A → j ≤ r →
    ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 ≤ γ → γ ≤ 1 →
    ∀ (he : 0 < ε), ε ≤ 1 → ∀ (b : ℕ → Bool) (hb : Represents b ε),
    let R := AccuracyInput.read b (first_exists hb he)
    ∀ (X : Ensemble σ L d) (z : Batch σ L d), Accept (embed X) γ R.1 T j z →
    ∀ s : Tape L R.1,
      (R.2 : ℝ) + ((sample K R.1 z s).2 : ℝ) ≤ C * (↑(L*L)/ε)^p := by
  obtain ⟨B,q,h⟩ := NewBasic.every_tape d K A r
  refine ⟨360 + 3 * (B:ℝ) * 4^q,by positivity,q+2,?_⟩
  intro T j hT hj σ L γ ε hL h0 h1 he hu b hb R X z hz s
  have ho := extend_model (hz.widen hT hj) h0 h1 hA hr
  have ht := h (embed X) _ h0 h1 ho he b hb s
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  rw [sample_extend K R.1 γ X z s]
  exact ht.trans (monomial B q hn he hu)

/-- The concrete law of the direct loop with a finite batch. -/
noncomputable def discrepancy (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (K M : ℕ)
    (X : Ensemble σ L d) (z : Batch σ L d) : ℝ :=
  tv (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed X)))
    (LabelWords.empirical (fun s : Tape L M => (sample K M z s).1))

theorem mean (H : Article.BinaryGuarantee d K Z) (hσ : Cyclic σ)
    (hL : 1 ≤ L) (he : 0 < ε) (hu : ε ≤ 1) (hr : Sufficient Z (L*L) γ ε)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε)
    (z : Ensemble σ L d → Batch σ L d) (hreg : Regular z)
    (hz : ∀ X, Accept (embed X) γ (AccuracyInput.read b (first_exists hb he)).1 T j (z X)) :
    let M := (AccuracyInput.read b (first_exists hb he)).1
    let μ := productHaar (Index σ L d)
    let f := fun X => discrepancy h0 h1 K M X (z X)
    Integrable f μ ∧ (∫ X, f X ∂μ) ≤ ε := by
  intro M μ f
  let o (X : Ensemble σ L d) := extend M γ X (z X)
  have ho (X) : (o X).Model (embed X) γ (max T 16) (max j 1) :=
    extend_model ((hz X).widen (le_max_left _ _) (le_max_left _ _))
      h0 h1 (le_max_right _ _) (le_max_right _ _)
  obtain ⟨_,_,ha⟩ := NewBasic.actual_of_binary H (max T 16) (max j 1)
  have hg := (ha hσ L γ ε hL he hu hr he h0 h1 b hb).2 o (extend_regular hreg M γ) ho
  have hf : f = fun X => tv (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed X)))
      (LabelWords.empirical (fun s : Tape L M =>
        (OperationalCost.run (o X) K M none s).1)) := by
    funext X
    simp only [f, discrepancy, sample_extend K M γ X (z X), o]
  rw [hf]
  exact ⟨hg.1,hg.2.1⟩

/-- Rows and gate occurrences are public. All answers can be selected
after the accuracy scan. Their number and requested precisions are made
explicit. Neither the tariff parameters nor the loss constant are inputs
to the integer sampling routine. -/
def FiniteRun (d K : ℕ) (Z : ℝ) (T j : ℕ) (C : ℝ) (p : ℕ) : Prop :=
  ∀ (ε : ℝ) (he : 0 < ε), ε ≤ 1 →
    (∃ b : ℕ → Bool, Represents b ε) ∧
    ∀ (b : ℕ → Bool) (hb : Represents b ε),
    let R := AccuracyInput.read b (first_exists hb he)
    let M := R.1
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ : ℝ), 1 ≤ L → ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1),
    let n := L*L
    let μ := productHaar (Index σ L d)
    Fintype.card (Call σ L d) ≤ 16 * d * n + 1 ∧
    Fintype.card (Tape L M) = 2 ^ randomBits n M ∧
    (∃ z : Ensemble σ L d → Batch σ L d, Regular z ∧
      ∀ X, Accept (embed X) γ M 16 1 (z X)) ∧
    (∀ (X : Ensemble σ L d) (y : Batch σ L d), Accept (embed X) γ M T j y →
      ∀ s : Tape L M, (R.2 : ℝ) + ((sample K M y s).2 : ℝ) ≤ C * (↑n/ε)^p) ∧
    (Sufficient Z n γ ε →
      request d n M ≤ digitFactor d Z * n ∧
      randomBits n M ≤ 2 * digitFactor 0 Z * n^2 ∧
      ∀ z : Ensemble σ L d → Batch σ L d, Regular z →
      (∀ X, Accept (embed X) γ M T j (z X)) →
      let f := fun X => discrepancy h0 h1 K M X (z X)
      Integrable f μ ∧ (∫ X, f X ∂μ) ≤ ε)

/-- The witness tariff is always covered by the very same polynomial.
The supplied binary accuracy can use either expansion at a boundary. -/
theorem monomial_of_binary (hZ : 0 < Z) (H : Article.BinaryGuarantee d K Z) :
    ∀ T j : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
      FiniteRun d K Z T j C p ∧ FiniteRun d K Z 16 1 C p := by
  intro T j
  obtain ⟨C,hC,p,ht⟩ := finite_time d K (max T 16) (max j 1)
    (le_max_right _ _) (le_max_right _ _)
  have allBudgets {A r : ℕ} (hA : A ≤ max T 16) (hj : r ≤ max j 1) :
      FiniteRun d K Z A r C p := by
    intro ε he hu
    refine ⟨AccuracyInput.representable he.le hu, ?_⟩
    intro b hb R M σ hσ L γ hL h0 h1 n μ
    refine ⟨(call_count σ L d).2.2, seed_size L M, inhabited_inputs σ L d M h0 h1,
      ht hA hj hL h0 h1 he hu b hb, ?_⟩
    intro hr
    have hres := NewBasic.resources d hZ (Nat.mul_pos hL hL) he h1 hr hb
    exact ⟨hres.1, hres.2.1, fun z hz hmodel => mean H hσ hL he hu hr h0 h1 b hb z hz hmodel⟩
  exact ⟨C,hC,p,allBudgets (le_max_left _ _) (le_max_left _ _),
    allBudgets (le_max_right _ _) (le_max_right _ _)⟩

/-- Single polynomial C(n/ε)^p for the actual sampled law of either
theorem, all cyclic gate orders and fixed depths d ≥ 550. -/
theorem polynomial_time {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
      FiniteRun d K Z T j C p ∧ FiniteRun d K Z 16 1 C p := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.binary_accuracy hd
  exact ⟨K,Z,hK,hZ,monomial_of_binary hZ H⟩

end Paper.NewBranch
