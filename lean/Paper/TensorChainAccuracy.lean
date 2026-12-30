import Paper.TensorChainRefine
import Paper.OracleInputBuild
import Paper.OracleInputError

/-!
# Physical meaning of the computed event

Divide one integer output by the common squared denominator to estimate a
joint probability. This division is only for the specification. The ticket
rule uses the two integer outputs directly. Uniform bounds hold for every
allowed oracle answer, without a promise on the size of the conditioning mass.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Filter Paper.Circuit Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.FinitePrecision Paper.OracleInput Paper.Sampler
open scoped Topology
noncomputable section

variable {L d r m b : ℕ} {U : Gates L d} {ls : Table L}

/-- Exponent of the dyadic scale shared by both events. -/
def eventExponent (ls : Table L) (r : ℕ) (T : Finset (Site L)) (w : ℕ) (i : Site L) : ℕ :=
  2 * exponent r (queries ls (context T w i) i).length

theorem eventExponent_le (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    eventExponent ls r T w i ≤ 2*((r+1)*(d*(L*L))) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cone_count h _ _))

/-- The exact rational represented by one output of the integer contraction. -/
def scaledEvent (ls : Table L) (r : ℕ) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) : ℝ :=
  (event ls T w i x s).1 / (2 : ℝ) ^ eventExponent ls r T w i

theorem scaledEvent_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    scaledEvent ls r T w i x s = OracleInput.estimate ls r (context T w i) i x s := by
  rw [scaledEvent, event_context_eq h, eventExponent, Nat.mul_comm 2, pow_mul]
  exact (div_eq_iff (by positivity)).mpr (OracleInput.numerator_eq _ _ _ _ _ _)

/-- Uniform additive error for the computed integer divided by its scale. -/
theorem scaledEvent_error (h : Accurate U (GatePrecision.precision L d m) ls)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool) :
    |joint (circuitBorn L d U) (retainedWindow T w i) i x s -
      scaledEvent ls (GatePrecision.precision L d m) T w i x s| ≤ 1 / 2 ^ m := by
  rw [scaledEvent_eq h, context_eq]
  exact OracleInput.estimate_error h _ i x s

/-- Precision threshold for one query, using the actual input assembly
function rather than postulating a pre-existing layered table. -/
theorem built_event {z : Input L d} (hz : Answers U (GatePrecision.precision L d m) z)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let tab := build z
    |joint (circuitBorn L d U) (retainedWindow T w i) i x s -
      scaledEvent tab (GatePrecision.precision L d m) T w i x s| ≤ 1 / 2 ^ m ∧
    (event tab T w i x s).2 ≤ queryBudget (dim w d i) L d :=
  ⟨scaledEvent_error (build_accurate hz) T w i x s, event_cost (build_accurate hz) T w i x s⟩

/-- The weighted conditional estimate uses the very same pair of transfer
outputs. It remains valid when the denominator is zero. -/
theorem ticket_accuracy (h : Accurate U (GatePrecision.precision L d m) ls)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (b : ℕ) :
    let A := retainedWindow T w i
    let p := circuitBorn L d U
    let z := event ls T w i x
    marginalOn p A x *
      |condFalseOn p A i x - (tickets b (z false).1 (z true).1 : ℝ) / 2^b| ≤
      1/2^m + marginalOn p A x * (1/2^b) := by
  intro A p z
  unfold z
  rw [event_eq h, event_eq h]
  exact OracleInput.rule_accuracy h b A i x

/-- In particular the earlier canonical floor table is in the domain. -/
theorem table_accurate (U : Gates L d) (m : ℕ) :
    Accurate U (GatePrecision.precision L d m) (table U m) := by
  unfold Accurate table
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  intro l _
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  exact fun g _ => ⟨rfl, rfl, GatePrecision.coeff_error _ g.2.2⟩

theorem canonical_event (U : Gates L d) (m : ℕ) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    (event (table U m) T w i x s).1 =
      numerator (query U m (retainedWindow T w i) i) (retainedWindow T w i) i x s := by
  rw [event_eq (table_accurate U m), queries_eq]

/-- Any sequence of qualifying answers converges to the exact physical
projector expectation. Neither the allowed answers nor the record need
to be canonical. -/
theorem tendsto_projector (z : ℕ → Input L d)
    (hz : ∀ m, Answers U (GatePrecision.precision L d m) (z m))
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let A := retainedWindow T w i
    let ψ := circuitState L d U
    Tendsto (fun m => scaledEvent (build (z m)) (GatePrecision.precision L d m) T w i x s)
      atTop (𝓝 (innerState ψ (Strip.event A i x s ψ)).re) := by
  intro A ψ
  rw [← Strip.joint_eq_inner, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  intro m
  rw [Real.norm_eq_abs, abs_sub_comm, div_pow, one_pow]
  exact (built_event (hz m) T w i x s).1

end
end Paper.TensorChain
