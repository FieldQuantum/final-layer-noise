import Paper.CycleColumnsExactCost
import Paper.CycleColumnsBinary
import Paper.TensorChainNetworkPrecision

/-!
# Rounding the very same complex transfer

The canonical entry conversion has a second, direct error proof by the
telescoping network estimate. For noncanonical dyadic replies the general
oracle estimate identifies the binary output with the same target. Both
results apply to all masks, records and outcomes.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.CyclePrecision Paper.TensorChain Paper.TensorCost
open Paper.ReadoutSeeds (Table queries context context_eq)
open Paper.GatePrecision (encode precision approxRun)
open Paper.FinitePrecision (joint)
open Paper.IntegerQuery (exponent)
noncomputable section

variable {σ : ℕ → Fin 4} {L d r m w : ℕ}
  {U : Gates σ L d} {ls : Table L}

theorem event_estimate (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    scaledEvent ls r T w i x s = OracleInput.estimate ls r (retainedWindow T w i) i x s := by
  rw [scaledEvent, event_eq h, eventExponent, context_eq, Nat.mul_comm 2, pow_mul]
  exact (div_eq_iff (by positivity)).mpr (OracleInput.numerator_eq _ _ _ _ _ _)

theorem scaled_error (h : Accurate U (precision L d m) ls) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    ‖(exactEvent U T w i x s).1 - (scaledEvent ls (precision L d m) T w i x s : ℂ)‖ ≤
      1 / 2^m := by
  rw [event_estimate h, (exactEvent_spec U T w i x s).1, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact estimate_error h _ i x s

/-- The actual binary event counter, after the cone is selected. -/
theorem binary_event_error (h : Accurate U (precision L d m) ls)
    (T : Finset (Site L)) (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let p := precision L d m
    let y := bitEvent (digitsIn L d p b) ls T w i x s
    ‖(exactEvent U T w i x s).1 - (y.1:ℂ) / 2^eventExponent ls p T w i‖ ≤ 1 / 2^m ∧
    y.2 ≤ queryBudgetBits (stripDim L d w) L d p b := by
  obtain ⟨hy,hc⟩ := binary_query h T hw i x s b
  refine ⟨?_,hc⟩
  have he := scaled_error h T w i x s
  rw [scaledEvent, event_eq h, ← hy] at he
  push_cast at he
  exact he

variable (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ)
  (i : Site L) (x : Site L → Bool) (s : Bool)

theorem exactEvent_paths :
    (exactEvent U T w i x s).1 =
      ∑ h, Exact.pathValue (physical U T w i) Exact.actual (retainedWindow T w i) i x s h := by
  rw [exactEvent, Exact.sweep, chargedTransfer_value,
    Exact.entry_plain _ _ _ _ _ _ (observed_inside T w d i)]
  exact Exact.matrix_sum _ _ _ _ _ _ _ (physical_matching U T w i)
    (fun t g hg => (physical_support U T w i t g hg).1)
    (fun t g hg => (physical_support U T w i t g hg).2)

theorem physical_count :
    (List.ofFn (physical U T w i)).flatten.length ≤ d*(L*L) := by
  have h := cone_count (build_accurate (canonical_answers U 0)) (retainedWindow T w i) i
  rw [← physical_encoded, Exact.encoded_flatten, List.length_map] at h
  exact h

theorem canonical_paths (r : ℕ) :
    (scaledEvent (build (fun k => encode r (U k))) r T w i x s : ℂ) =
      ∑ h, Exact.pathValue (physical U T w i) (Exact.rounded r) (retainedWindow T w i)
        i x s h := by
  rw [event_estimate (build_accurate (canonical_answers U r)), OracleInput.estimate,
    ← OracleInput.cone_flatten, ← physical_encoded, Exact.encoded_flatten]
  exact (Exact.rounded_sum _ _ _ _ _ r (physical_matching U T w i)).symm

/-- A direct proof of the dyadic event error by replacing the 2g scalar
entries in every history and summing over the entire doubled network. -/
theorem canonical_network_error (m : ℕ) :
    let p := precision L d m
    let ls := build (fun k => encode p (U k))
    ‖(exactEvent U T w i x s).1 - (scaledEvent ls p T w i x s : ℂ)‖ ≤ 1 / 2^m := by
  dsimp only
  rw [exactEvent_paths, canonical_paths]
  exact Exact.network_precision _ _ _ _ _ (physical_count U T w i) m

end
end Paper.CycleColumns
