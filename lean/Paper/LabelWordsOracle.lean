import Paper.LabelWords
import Paper.OracleInputLaw
import Paper.RoundingBridge

/-!
# Five labels with integer retained-window queries

The table may consist of any answers satisfying the componentwise gate
accuracy contract. For fixed circuit and answers, the oracle and word
penalties add to the exact retained TV, before taking an ensemble average.
-/

set_option autoImplicit false

namespace Paper.LabelWords
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Heterogeneous
open Paper.FinitePrecision Paper.GatePrecision Paper.SpecialUnitary
open Paper.ReadoutSeeds (Table Seed)

variable {L d b : ℕ}

/-- The retained sweep uses exactly the table produced from the input answers. -/
def runTable (ls : Table L) (w b : ℕ) : Run L b :=
  fun T => OracleInput.output ls T w b

/-- Full executable map from a table, five counts per site, and two word arrays. -/
def simulate (ls : Table L) (w : ℕ) (counts : Site L → Label → ℕ)
    (r : Seed L b) : Site L → Bool :=
  sample counts (runTable ls w b) r

noncomputable section

theorem runTable_law (ls : Table L) (w b : ℕ) (T : Finset (Site L)) :
    retainedLaw (runTable ls w b) T = (OracleInput.rule ls b).law T w :=
  funext (OracleInput.output_law ls T w b)

/-- Direct count identity over the entire fixed-length random input, expressed
in terms of the integer transition kernel on each retained set. -/
theorem simulate_law (ls : Table L) (w : ℕ) (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (y : Site L → Bool) :
    ((univ.filter fun r : Seed L b => simulate ls w counts r = y).card : ℝ) /
        Fintype.card (Seed L b) =
      push (joint (weight b counts)) (kernel (fun T => (OracleInput.rule ls b).law T w)) y := by
  change law counts (runTable ls w b) y = _
  rw [law_eq counts htot, funext (runTable_law ls w b)]

/-- An arbitrary accurate table gives a retained TV at most ε/2 above the
exact-window value, uniformly over every common-mask complement. -/
theorem retained_table_tv (hn : 0 < L*L) (w : ℕ) {ε : ℝ} (hε : 0 < ε)
    {U : Gates L d} {ls : Table L}
    (ha : OracleInput.Accurate U (precision L d (L*L + coinBits (L*L) ε)) ls)
    (T : Finset (Site L)) :
    tv (marginalDist (circuitBorn L d U) T)
        (retainedLaw (runTable ls w (coinBits (L*L) ε)) T) ≤
      tv (marginalDist (circuitBorn L d U) T) (rowSampler (circuitBorn L d U) T w) +
        ε/2 := by
  rw [runTable_law]
  exact (RoundingBridge.tv_of_accuracy (circuitBorn_nonneg L d U)
    (circuitBorn_sum L d U) (OracleInput.rule_accuracy ha _) T w).trans
      (add_le_add le_rfl (dyadic_budget hn hε))

theorem weighted_table_tv (hn : 0 < L*L) (w : ℕ) {ε : ℝ} (hε : 0 < ε)
    {U : Gates L d} {ls : Table L}
    (ha : OracleInput.Accurate U (precision L d (L*L + coinBits (L*L) ε)) ls)
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    (∑ S : Finset (Site L), maskWeight g S *
      tv (marginalDist (circuitBorn L d U) (univ \ S))
        (retainedLaw (runTable ls w (coinBits (L*L) ε)) (univ \ S))) ≤
      retainedTV L d w g U + ε/2 := by
  have hm : ∑ S : Finset (Site L), maskWeight g S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized g
  have hx := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (retained_table_tv hn w hε ha (univ \ S))
      (show 0 ≤ maskWeight g S from mul_nonneg (pow_nonneg hg.1 _)
        (pow_nonneg (sub_nonneg.mpr hg.2) _))
  simp_rw [mul_add] at hx
  rw [sum_add_distrib, ← sum_mul, hm, one_mul] at hx
  exact hx

/-- Pointwise in the input gates. The first term is the ideal sweep error.
The rest accounts for finite gate answers, finite retained draws and the
sitewise TV errors of the five-label draws. -/
theorem table_tv (hn : 0 < L*L) (w : ℕ) {ε : ℝ} (hε : 0 < ε)
    {U : Gates L d} {ls : Table L}
    (ha : OracleInput.Accurate U (precision L d (L*L + coinBits (L*L) ε)) ls)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^(coinBits (L*L) ε))
    {g : ℝ} {γ q : Site L → ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ i, g ≤ γ i) (hγ : ∀ i, γ i ≤ 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    tv (push (circuitBorn L d U) (productKernel γ q))
      (law counts (runTable ls w (coinBits (L*L) ε))) ≤
      retainedTV L d w g U + ε/2 +
        ∑ i, tv (Heterogeneous.labelWeight g (γ i) (q i)) (weight (coinBits (L*L) ε) counts i) :=
  (product_tv_le counts htot _ hg hle hγ hq _).trans
    (add_le_add (weighted_table_tv hn w hε ha hg) le_rfl)

end
end Paper.LabelWords
