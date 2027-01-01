import Paper.CyclePrecision
import Paper.OracleInputTV
import Paper.GroupAssemblyDefs
import Paper.OracleInputParameters

/-!
The finite-precision comparison only needs the geometry of one matching
per layer. It applies to every schedule, independently of the transfer
hypotheses used to establish the ideal retained error.
-/
set_option autoImplicit false

namespace Paper.CyclePrecision
open Finset Real FinalLayer Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.IntegerQuery Paper.ReadoutSeeds Paper.CycleCircuit
open Paper.OracleInput Paper.HaarMeasure Paper.FinitePrecision
open Paper.ChannelsConcrete Paper.RoundingBridge

variable {σ : ℕ → Fin 4} {L d : ℕ}

theorem joint_on_backwardCone (U : Gates σ L d)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    joint (born σ L d U) A i x s =
      joint (bornProb (applyLayers (backwardCone (insert i A) (layers σ L d U))
        (ketZero (Site L)))) A i x s := by
  rw [born, ← apply_layers, joint_eq_inner, joint_eq_inner,
      innerState_backwardCone_eq _ (layers_valid σ L d U) _ _ (event_supported _ _ _ _)]

theorem estimate_error {U : Gates σ L d} {m : ℕ} {ls : Table L}
    (h : Accurate U (precision L d m) ls)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    |joint (born σ L d U) A i x s - estimate ls (precision L d m) A i x s| ≤ 1 / 2 ^ m := by
  have hlen : (queries ls A i).length ≤ d * (L * L) := cone_count h A i
  let S := univ.filter (fun y => agreeOn A x y ∧ y i = s)
  have hc : (S.card : ℝ) ≤ 2 ^ (L * L) := by
    have h := card_le_univ S
    rw [Fintype.card_fun, Fintype.card_bool, show Fintype.card (Site L) = L*L by simp [Site]] at h
    exact_mod_cast h
  rw [joint_on_backwardCone, applyLayers_flatten, OracleInput.estimate, joint, joint, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S) fun y _ => born_error (query_related h A i) y).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hlen) (by positivity))
    (by positivity) (by positivity)).trans
  exact (error_budget _ _ _).le


theorem rule_accuracy {U : Gates σ L d} {m : ℕ} {ls : Table L}
    (h : Accurate U (precision L d m) ls) (b : ℕ) :
    LocalAccuracy (born σ L d U) (rule ls b) m b := by
  intro A i x
  rw [rule_prob ls b (precision L d m)]
  exact local_of_joint (born_nonneg σ L d U) A i x m b
    (estimate ls (precision L d m) A i x) (estimate_error h A i x)

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma mask_sum (γ : ℝ) : ∑ S : Finset V, maskWeight γ S = 1 := by
  rw [← powerset_univ]
  exact mask_normalized γ

variable {b g u : ℕ} {U : Gates σ L d} {ls : Table L}

/-- Fixed mask, arbitrary valid oracle, counted law of the actual retained
seed. The right side is independent of the approximation choices. -/
theorem retained_tv (h : Accurate U (precision L d (L*L+b)) ls)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist (born σ L d U) T) ((rule ls b).law T w) ≤
      tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w)
        + ↑(L*L) * (2 / (2 : ℝ)^b) := by
  apply (tv_of_accuracy (born_nonneg σ L d U) (born_sum σ L d U)
    (rule_accuracy h b) T w).trans
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^(L*L) ≠ 0),
    ← add_div, one_add_one_eq_two]

theorem retained_tv_average (h : Accurate U (precision L d (L*L+b)) ls)
    (w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    (∑ S : Finset (Site L), maskWeight γ S *
      tv (marginalDist (born σ L d U) (univ \ S)) ((rule ls b).law (univ \ S) w)) ≤
      retainedTV σ L d w γ U + ↑(L*L) * (2 / (2 : ℝ)^b) := by
  apply (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (retained_tv h (univ \ S) w)
    (show 0 ≤ maskWeight γ S from
      mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))).trans
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul, mask_sum, one_mul]
  exact le_rfl

/-- Pointwise bound for the full string. The exact law uses the exact mask
rate and the unchanged retained circuit. This comparison therefore commutes
with a Haar transfer of the ideal retained error. -/
theorem pointwise (h : Accurate U (precision L d (L*L+b)) ls)
    (w : ℕ) {γ q : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    tv (fill γ q (marginalDist (born σ L d U))) (law ls w b g u) ≤
      retainedTV σ L d w γ U +
        ↑(L*L) * (2 / (2 : ℝ)^b + (|γ - g / (2 : ℝ)^b| + γ * |q - u / (2 : ℝ)^b|)) := by
  let P := fun T => (rule ls b).law T w
  have hQ : tv (fill γ q (marginalDist (born σ L d U))) (fill γ q P) ≤
      retainedTV σ L d w γ U + ↑(L*L) * (2 / (2 : ℝ)^b) := by
    apply (tv_readout (w := fun S : Finset (Site L) => maskWeight γ S)
      (fun _ => mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      (fun S => marginalDist (born σ L d U) (univ \ S))
      (fun S => P (univ \ S)) _ (fillKernel_stochastic hq hq')).trans
    exact retained_tv_average h w hγ hγ'
  rw [simulate_law ls w hg hu, mul_add, ← add_assoc]
  apply (tv_triangle _ (fill γ q P) _).trans
  exact add_le_add hQ (readout_tv P (fun T => WindowRule.law_nonneg _ T w)
    (fun T => WindowRule.law_sum_one _ T w) hγ hγ' hq hq'
    (by positivity) (fraction_le hg) (by positivity) (fraction_le hu))

theorem pointwise_fair {L d b : ℕ} {U : Gates σ L d} {ls : Table L}
    (h : Accurate U (precision L d (L*L+b)) ls) (w : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hb : 0 < b)
    {a : ℤ} (ha : |γ - (a : ℝ) / 2^b| ≤ 1 / 2^b) :
    tv (fill γ (1/2) (marginalDist (born σ L d U))) (law ls w b (clip b a) (2^b / 2)) ≤
      retainedTV σ L d w γ U + ↑(L*L) * (3 / (2 : ℝ)^b) := by
  apply (pointwise h w hγ hγ' (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (clip_le b a) (Nat.div_le_self _ 2)).trans
  rw [fair_coin hb, sub_self, abs_zero, mul_zero, add_zero]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity))
  apply (add_le_add le_rfl (clip_error hγ hγ' ha)).trans
  rw [← add_div, show (2 : ℝ) + 1 = 3 by norm_num]

variable {C c ε γ : ℝ} {K M : ℕ}

theorem ideal_budget (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hz : log (4*C/ε)/c ≤ ↑(L*L) * γ) :
    retainedError σ L d (rows L K M) γ ≤ ε/2 := by
  have hn := Nat.mul_pos hL hL
  rw [rows_eq]
  apply (h.adaptive hL hγ hγ' _).trans
  rw [Nat.ceil_natCast]
  exact BandAudit.precision (Nat.cast_pos.mpr hn) h.pos (zero_lt_one.trans_le h.large) hε
    (log_width h.large h.pos hK hn hε hM) hz

end Paper.CyclePrecision
