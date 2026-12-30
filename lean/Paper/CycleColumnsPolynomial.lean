import Paper.CycleColumnsBits
import Paper.OracleInputParameters

/-!
# A uniform polynomial for arbitrary matching schedules

The variables are n = L² and a requested inverse accuracy M. Both the
integer precision and full-history switch come from OracleInputParameters.
The degree and coefficient are fixed before the schedule, the grid, the
oracle answers and all random words.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.ReadoutSeeds Paper.CycleCircuit
open Paper.CyclePrecision Paper.TensorCost
open Paper.OracleInput (bits scale scale_le gateBits rows rows_le dimensionBound dimension_le
  machine retain)

/-- Joint polynomial bound by a single monomial in n+M+1. -/
def PolynomialIn (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n M, f n M ≤ C*(n+M+1)^k

namespace PolynomialIn
variable {f g : ℕ → ℕ → ℕ}

theorem const (a : ℕ) : PolynomialIn (fun _ _ => a) :=
  ⟨a, 0, by simp⟩

theorem sites : PolynomialIn (fun n _ => n) :=
  ⟨1, 1, by intro n M; simp; omega⟩

theorem accuracy : PolynomialIn (fun _ M => M) :=
  ⟨1, 1, by intro n M; simp; omega⟩

theorem mono (hg : PolynomialIn g) (h : ∀ n M, f n M ≤ g n M) : PolynomialIn f := by
  obtain ⟨a, b, hg⟩ := hg
  exact ⟨a, b, fun n M => (h n M).trans (hg n M)⟩

theorem add (hf : PolynomialIn f) (hg : PolynomialIn g) :
    PolynomialIn (fun n M => f n M + g n M) := by
  obtain ⟨a, k, hf⟩ := hf
  obtain ⟨b, j, hg⟩ := hg
  refine ⟨a+b, max k j, fun n M => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((hf n M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left k j))))
    ((hg n M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k j))))

theorem mul (hf : PolynomialIn f) (hg : PolynomialIn g) :
    PolynomialIn (fun n M => f n M * g n M) := by
  obtain ⟨a, k, hf⟩ := hf
  obtain ⟨b, j, hg⟩ := hg
  refine ⟨a*b, k+j, fun n M => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf n M) (hg n M)

theorem pow (hf : PolynomialIn f) (p : ℕ) :
    PolynomialIn (fun n M => f n M ^ p) := by
  obtain ⟨a, k, hf⟩ := hf
  exact ⟨a^p, k*p, fun n M => by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (hf n M) _⟩

theorem bitLength : PolynomialIn bits :=
  (((sites.mul accuracy).add (const 1)).add (const 4)).mono
    fun n M => Nat.add_le_add_right (scale_le n M) _

theorem dimension (d K : ℕ) : PolynomialIn (dimensionBound d K) :=
  (const (4^((d+1)*(2*d+1)))).mul
    (((const 2).mul ((sites.mul accuracy).add (const 1))).pow (2*(d+1)*(4*K)))

theorem wordWidth (d : ℕ) (hf : PolynomialIn f) (hg : PolynomialIn g) :
    PolynomialIn (fun n M => width n d (f n M) (g n M)) :=
  ((const (128*(d+1))).mul ((sites.add (const 1)).pow 2)).mul
    ((hf.add hg).add (const 1))

theorem sample (d : ℕ) {D : ℕ → ℕ → ℕ} (hD : PolynomialIn D)
    (hf : PolynomialIn f) (hg : PolynomialIn g) :
    PolynomialIn (fun n M => sampleBudget (D n M) n d (f n M) (g n M)) :=
  (((const (2^40)).mul (((sites.add (const d)).add (const 1)).pow 16)).mul
    ((hD.add (const 1)).pow 2)).mul (((wordWidth d hf hg).add (const 1)).pow 2)

end PolynomialIn

/-- Gate precision as a function of the number of qubits. -/
def precisionAt (d n M : ℕ) := n + 1 + 6*(d*n) + (n + bits n M)

theorem precision_polynomial (d : ℕ) : PolynomialIn (precisionAt d) := by
  open PolynomialIn in
  exact ((sites.add (const 1)).add ((const 6).mul ((const d).mul sites))).add
    (sites.add bitLength)

/-- Bit charge, with a coefficient and degree depending only on d and K. -/
def costAt (d K n M : ℕ) :=
  sampleBudget (dimensionBound d K n M) n d (precisionAt d n M) (bits n M)

theorem cost_polynomial (d K : ℕ) : PolynomialIn (costAt d K) :=
  PolynomialIn.sample d (PolynomialIn.dimension d K) (precision_polynomial d)
    PolynomialIn.bitLength

theorem costAt_bound (L d K M : ℕ) :
    sampleBudget (stripDim L d (rows L K M)) L d (gateBits L d M) (bits (L*L) M) ≤
      costAt d K (L*L) M := by
  have hn : L ≤ L*L := by nlinarith
  have hd := dimension_le L d K M
  have hr : gateBits L d M = precisionAt d (L*L) M := rfl
  rw [hr]
  unfold costAt sampleBudget width
  gcongr

variable {σ : ℕ → Fin 4} {L d M : ℕ} {U : Gates σ L d}
  {z : Input σ L d} {ls : Table L}

theorem retain_costAt (h : Accurate U (gateBits L d M) ls)
    (K : ℕ) (T : Finset (Site L)) (seed : ↥T → Fin (2^bits (L*L) M)) :
    (retain ls T (rows L K M) (bits (L*L) M) seed).2 *
      opCost (width L d (gateBits L d M) (bits (L*L) M)) ≤ costAt d K (L*L) M :=
  (retain_bit_cost h T _ _ seed).trans (costAt_bound L d K M)

theorem machine_costAt (h : Accurate U (gateBits L d M) ls)
    (K g u : ℕ) (seed : Seed L (bits (L*L) M)) :
    (machine ls (rows L K M) g u seed).2 *
      opCost (width L d (gateBits L d M) (bits (L*L) M)) ≤ costAt d K (L*L) M :=
  (machine_bit_cost h _ g u seed).trans (costAt_bound L d K M)

theorem fromInput_costAt (h : Answers U (gateBits L d M) z)
    (K g u : ℕ) (seed : Seed L (bits (L*L) M)) :
    (fromInput z (rows L K M) g u seed).2 *
      opCost (width L d (gateBits L d M) (bits (L*L) M)) ≤ costAt d K (L*L) M :=
  (fromInput_bit_cost h _ g u seed).trans (costAt_bound L d K M)

/-- Every mask, prefix and seed is covered by the same polynomial.
The gate-answer stream and the two local thresholds are supplied as input. -/
theorem uniform_polynomial (d K : ℕ) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (z : Input σ L d), Answers U (gateBits L d M) z →
      ∀ g u : ℕ, g ≤ 2^bits (L*L) M → u ≤ 2^bits (L*L) M →
      ∀ seed : Seed L (bits (L*L) M),
        SamplerFits (stage z).1 d (gateBits L d M) (rows L K M) (bits (L*L) M) g u ∧
        (fromInput z (rows L K M) g u seed).1 = simulate (build z) (rows L K M) g u seed ∧
        (fromInput z (rows L K M) g u seed).2 *
          opCost (width L d (gateBits L d M) (bits (L*L) M)) ≤ C*(L*L+M+1)^k := by
  obtain ⟨C, k, h⟩ := cost_polynomial d K
  exact ⟨C, k, fun _ _ _ _ _ hz g u hg hu seed =>
    ⟨sampler_fits (stage_accurate hz) (rows_le _ _ _) hg hu, fromInput_eq hz _ g u seed,
      (fromInput_costAt hz K g u seed).trans (h _ _)⟩⟩

end Paper.CycleColumns
