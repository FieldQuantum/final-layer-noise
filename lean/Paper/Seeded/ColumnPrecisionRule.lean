import Paper.Seeded.ColumnPrecisionBase

/-!
# Accuracy for general integer gate arrays

This argument uses unitarity only for the original gates (before deleting
the exterior of each cone). The coded run uses signed, possibly nonunitary
matrices. The coefficients need only satisfy the additive bound Close.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnPrecision

open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.LightCone
open Paper.Seeded.GatePrecision Paper.Seeded.IntegerQuery Paper.Seeded.FinitePrecision
open Paper.Seeded.Strip Paper.HaarMeasure Paper.Seeded.ColumnInput

noncomputable section
variable {L d p : ℕ} {E : Encoder}

def decoded (E : Encoder) (p : ℕ) (gs : Layer L) : State (Site L) :=
  (gs.map (word E)).foldl (step p) (ketZero (Site L))

private lemma one_entry (hc : Close p E) (G : Gate EdgeSpace) (a b : EdgeSpace)
    {x y : ℂ} {B : ℝ} (hy : ‖y‖ ≤ B) (hxy : ‖x-y‖ ≤ 1 / (2 : ℝ)^p * B) :
    ‖G.val a b * x - coeff p (E G) a b * y‖ ≤ 2 * (1 / (2:ℝ)^p * B) := by
  rw [show G.val a b * x - coeff p (E G) a b * y =
      G.val a b * (x-y) + (G.val a b - coeff p (E G) a b) * y by ring, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (unitary_entry_norm_le_one _ _ _)).trans hxy)
    (mul_le_mul (hc _ _ _) hy (norm_nonneg _) (by positivity))

/-- Bound every decoded amplitude and its additive error after t gates
by 8^t and 2^(-p) 8^t. -/
theorem stable (hc : Close p E) (gs : Layer L) (x : Config (Site L)) :
    let ψ := applyGateList gs (ketZero (Site L))
    let φ := decoded E p gs
    ‖φ x‖ ≤ 8 ^ gs.length ∧ ‖ψ x - φ x‖ ≤ 1 / (2 : ℝ)^p * 8^gs.length := by
  induction gs using List.reverseRecOn generalizing x with
  | nil =>
    simp only [applyGateList, decoded, List.map_nil, List.foldl_nil, List.length_nil,
      pow_zero, sub_self, norm_zero, ketZero]
    split <;> simp
  | append_singleton gs g ih =>
    let ψ := applyGateList gs (ketZero (Site L))
    let φ := decoded E p gs
    let B := (8:ℝ)^gs.length
    have hb : 0 ≤ B := by unfold B; positivity
    simp only [applyGateList, decoded, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, pow_succ]
    change ‖step p φ (word E g) x‖ ≤ B*8 ∧
      ‖applyGate (g.1,g.2.1) g.2.2 ψ x - step p φ (word E g) x‖ ≤ 1 / (2:ℝ)^p * (B*8)
    unfold applyGate step word
    constructor
    · apply le_trans (b := 4 * (2*B)) _ (by linarith)
      apply sum_four
      intro a
      rw [norm_mul]
      exact mul_le_mul (coeff_le hc _ _ _) (ih _).1 (norm_nonneg _) (by norm_num)
    · rw [← sum_sub_distrib]
      apply le_trans (b := 4 * (2 * (1 / (2:ℝ)^p * B))) _ (le_of_eq (by ring))
      apply sum_four
      exact fun _ => one_entry hc _ _ _ (ih _).1 (ih _).2

private lemma law_error (hc : Close p E) (gs : Layer L) (x : Site L → Bool) :
    |bornProb (applyGateList gs (ketZero (Site L))) x - bornProb (decoded E p gs) x| ≤
      2 * (1 / (2:ℝ)^p) * 64^gs.length := by
  have hx := (amplitude_bounds p gs (configBoolEquiv _ x)).1
  obtain ⟨hy,hxy⟩ := stable hc gs (configBoolEquiv _ x)
  unfold bornProb
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  apply (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hxy) (add_le_add hx hy)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans
  rw [show (64:ℝ) = 8 * 8 by norm_num, mul_pow]
  exact le_of_eq (by ring)

def mass (E : Encoder) (U : Gates L d) (m : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) : Bool → ℝ :=
  joint (bornProb (decoded E (precision L d m) (gatesOn U A i))) A i x

theorem mass_error (U : Gates L d) (m : ℕ) (hc : Close (precision L d m) E)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    |joint (circuitBorn L d U) A i x s - mass E U m A i x s| ≤ 1 / 2 ^ m := by
  have hlen : (gatesOn U A i).length ≤ d * (L * L) := by
    have h := (cone_sublist (circuitLayers L d U) (insert i A)).length_le
    rw [circuitLayers_flatten, zipGates, List.length_map, List.length_finRange] at h
    exact h.trans (gate_count L d)
  let S := univ.filter (fun y => agreeOn A x y ∧ y i = s)
  have hc' : (S.card : ℝ) ≤ 2 ^ (L * L) := by
    have h := card_le_univ S
    rw [Fintype.card_fun, Fintype.card_bool, show Fintype.card (Site L) = L*L by simp [Site]] at h
    exact_mod_cast h
  rw [joint_on_backwardCone, applyLayers_flatten, mass, joint, joint, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S) fun y _ => law_error hc (gatesOn U A i) y).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul hc' (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hlen) (by positivity))
    (by positivity) (by positivity)).trans
  exact (GatePrecision.budget _ _ _).le

def rule (E : Encoder) (U : Gates L d) (m b : ℕ) : WindowRule L where
  prob A i x := down b (normalize (mass E U m A i x false) (mass E U m A i x true))
  bounds A i x := by
    have hs := normalize_spec (mass E U m A i x false) (mass E U m A i x true)
    have h := down_bounds b hs.1
    exact ⟨h.1, h.2.1.trans hs.2.1⟩
  congr := by
    intro A i x y h
    unfold mass
    rw [joint_congr h _ i false, joint_congr h _ i true]

theorem rule_accuracy (U : Gates L d) (m b : ℕ) (hc : Close (precision L d m) E) :
    LocalAccuracy (circuitBorn L d U) (rule E U m b) m b :=
  fun A i x => local_of_joint (circuitBorn_nonneg L d U) A i x m b
    (mass E U m A i x) (mass_error U m hc A i x)

theorem rule_congr (E : Encoder) (m b : ℕ) {U V : Gates L d}
    (h : ∀ k, E (U k) = E (V k)) : rule E U m b = rule E V m b := by
  have hls : coded E U = coded E V := circuitLayers_map_congr E h
  have he (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :
      mass E U m A i x = mass E V m A i x := by
    unfold mass decoded
    rw [← cone_map, ← cone_map, hls]
  unfold rule
  simp_rw [he]

theorem measurable_rule (hE : Measurable E) (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    Measurable (fun U : Gates L d => (rule E U m b).law T w z) := by
  let f := fun U : Gates L d => (rule E U m b).law T w z
  let g := fun U : Gates L d => fun k => E (U k)
  have he : f = (f ∘ Function.invFun g) ∘ g := by
    funext U
    have hi : g (Function.invFun g (g U)) = g U := Function.invFun_eq ⟨U, rfl⟩
    have hr : rule E (Function.invFun g (g U)) m b = rule E U m b :=
      rule_congr E m b (congrFun hi)
    simp only [Function.comp_apply, f, hr]
  change Measurable f
  rw [he]
  exact (measurable_of_countable _).comp
    (measurable_pi_lambda _ fun k => hE.comp (measurable_pi_apply k))

end
end Paper.Seeded.ColumnPrecision
