import Paper.TensorChainNetwork

/-!
# The manuscript precision from the entry replacement bound

Count all histories, even when the boundary indicator removes most of
them. At positive depth the resulting extra factor is absorbed by the
existing precision. A depth-zero circuit has no perturbable entries.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Exact
open Finset FinalLayer Paper.Circuit Paper.Strip Paper.TensorCost
open Paper.GatePrecision (precision coeff_error encode)
noncomputable section

private theorem weight_le (k : ℕ) :
    ((2*k : ℕ) : ℝ) * 2^(2*k-1) ≤ (2:ℝ)^(3*k) := by
  by_cases hk : k = 0
  · simp [hk]
  have h : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  push_cast
  calc
    _ = (k:ℝ) * (2 * 2^(2*k-1)) := by ring
    _ = (k:ℝ) * 2^(2*k) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ (2:ℝ)^k * 2^(2*k) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← pow_add, show k + 2*k = 3*k by omega]

theorem precision_bound {k L d : ℕ} (hk : k ≤ d*(L*L)) (m : ℕ) :
    (2:ℝ)^(2*(d+1)*(L*L)) *
      (((2*k : ℕ) : ℝ) * 2^(2*k-1) * (1 / (2:ℝ)^precision L d m)) ≤
      1 / 2^m := by
  by_cases hd : d = 0
  · simp only [hd, Nat.zero_mul, nonpos_iff_eq_zero] at hk
    simp [hk]
  have he : 2*(d+1)*(L*L) + 3*k ≤ L*L + 1 + 6*(d*(L*L)) := by
    have hn : L*L ≤ d*(L*L) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le k)
    (by positivity : 0 ≤ (2:ℝ)^(2*(d+1)*(L*L)))) (by positivity)).trans
  rw [← pow_add]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) he) (by positivity)).trans
  rw [precision, pow_add (2:ℝ) _ m]
  exact le_of_eq (by field_simp)

variable {L d : ℕ} (ls : Physical L d) (A : Finset (Site L)) (i : Site L)
  (x : Site L → Bool) (s : Bool)

/-- Replacing the entries before the contraction preserves each event up
to the requested absolute accuracy. The bound is joint, before normalization. -/
theorem network_precision (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) (m : ℕ) :
    ‖(∑ h, pathValue ls actual A i x s h) -
        ∑ h, pathValue ls (rounded (precision L d m)) A i x s h‖ ≤ 1 / 2^m := by
  let r := precision L d m
  have hf : ∀ U a b, ‖actual U a b‖ ≤ 2 :=
    fun U a b => (HaarMeasure.unitary_entry_norm_le_one U a b).trans (by norm_num)
  have hg : ∀ U a b, ‖rounded r U a b‖ ≤ 2 :=
    fun U a b => (show OracleInput.Close r U (encode r U) from coeff_error r U).norm a b
  apply (network_perturbation ls actual (rounded r) A i x s
    (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 1 / (2:ℝ)^r)
    hf hg (coeff_error r)).trans
  exact precision_bound hc m

end
end Paper.TensorChain.Exact
