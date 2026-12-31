import Paper.ReleaseUniformBits
import Paper.ReleaseUniformTime

/-!
# Theorem 2 with finite inputs throughout the accuracy interval

The same depth-only coefficient R works even for tolerances arbitrarily
close to one. The program takes a finite control word and two tables,
with no need for the true noise, a real-valued tolerance or unrequested
digits. The time assertion is deliberately independent of the rate test.
-/
set_option autoImplicit false
namespace Paper.ReleaseUniform
open Real MeasureTheory
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents first_exists read)
open Paper.SpecialUnitary (productHaar)
open Paper.RouteCostModel (Call call_count)
open Paper.UniformAccuracy (FullTape)
variable {d K A k T j : ℕ} {R Z C c : ℝ}

/-- Each finite table has one cell per scalar and one noise cell. The
auxiliary table can be reused by both auxiliary sweeps. The time
bound counts both sweeps even when their outputs are discarded. -/
def Accuracy (d K A k T j : ℕ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
    (∃ b : ℕ → Bool, Represents b ε) ∧
    ∀ (b : ℕ → Bool) (hb : Represents b ε),
      let h := first_exists hb he
      let p := plan k b h
      let m := cells k h
      let w := fun i : Fin m => b i.val
      (m:ℝ) ≤ k + 2/ε ∧ (∃ hw : ∃ j, pad w j = true, prepare k w hw = p) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
        ∀ (L : ℕ) (γ : ℝ), 1 ≤ L → ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
        let n := L*L
        2 * Fintype.card (Call σ L d) ≤ 2*(16*d*n+1) ∧
        Fintype.card (FullTape L p.M) = 2 ^ tapeBits n p.M ∧
        (∃ z : Ensemble σ L d → Inputs σ L d, Data z ∧ ∀ X, Valid X γ p.M T j (z X)) ∧
        (R * log (1/ε) / n ≤ γ →
         Resources d n p.M R ∧
         ∀ z : Ensemble σ L d → Inputs σ L d, Data z →
          (∀ X, Valid X γ p.M T j (z X)) →
          ReleaseRates.Risk (productHaar (Index σ L d)) (fun X => error h₀ h₁ K A p X (z X)) ε)

theorem tape_size (L M : ℕ) :
    Fintype.card (FullTape L M) = 2 ^ tapeBits (L*L) M := by
  unfold FullTape UniformAccuracy.PairTape tapeBits
  rw [Fintype.card_prod,OracleInput.seed_size,
    NewBlend.tape_card (OracleInput.seed_size L 4) (OracleInput.seed_size L 4),← pow_add]

theorem accuracy (hR : 0 < R)
    (H : UniformAccuracy.Guarantee d K A k (max T 16) (max j 1) R) :
    Accuracy d K A k T j R := by
  intro ε he hu
  refine ⟨AccuracyInput.representable he.le hu,?_⟩
  intro b hb h p m w
  obtain ⟨hlen,hc⟩ := finite_control k he hb
  refine ⟨hlen,hc,?_⟩
  intro σ hσ L γ hL h₀ h₁ n
  refine ⟨Nat.mul_le_mul_left _ (call_count σ L d).2.2,tape_size _ _,
    inputs_exist σ L d p.M T j h₀ h₁,?_⟩
  intro hr
  exact ⟨two_tables d hR (Nat.mul_pos hL hL) he h₁ hr hb,
    fun _ hz hv => risk H hσ hL he hu hr h₀ h₁ hb hz hv⟩

def Guarantee (d K A k : ℕ) (R : ℝ) : Prop :=
  ∀ T j : ℕ, Accuracy d K A k T j R ∧
    ∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Time d K A k T j B q

theorem of_results (H : ArxivResults.Results d C c K Z) :
    ∃ (A k : ℕ) (R : ℝ), 0 < k ∧ 0 < R ∧ Guarantee d K A k R := by
  obtain ⟨A,k,R,hk,hR,h⟩ := H.uniform_log
  exact ⟨A,k,R,hk,hR,fun T j =>
    ⟨accuracy hR (h (max T 16) (max j 1)).1,polynomial d K A k T j⟩⟩

/-- Uniform log(1/ε) for the actual charged program. This extends the
direct log(2/ε) theorem by using the auxiliary branch near one. -/
theorem theorem_two (hd : 550 ≤ d) :
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧ Guarantee d K A k R := by
  obtain ⟨_,_,K,_,_,_,hK,_,H⟩ := ArxivResults.complete hd
  obtain ⟨A,k,R,hk,hR,h⟩ := of_results H
  exact ⟨K,A,k,R,hK,hk,hR,h⟩

end Paper.ReleaseUniform
