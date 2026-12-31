import Paper.Seeded.Strip

/-! A numerical specification for a query. Cancel gates using exact unitarity first,
then use signed dyadic coefficients on the surviving list. Products and sums here
are exact. No unitarity assumption is made about a decoded matrix. -/

set_option autoImplicit false
namespace Paper.Seeded.GatePrecision
open Finset FinalLayer
open Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.LightCone Paper.Seeded.Strip Paper.Seeded.FinitePrecision
open Paper.Seeded.Sampler
noncomputable section

abbrev Code := EdgeSpace → EdgeSpace → ℤ × ℤ

/-- One extra fractional bit per component suffices for a complex error of 2^(-r). -/
def encode (r : ℕ) (U : Gate EdgeSpace) : Code := fun a b =>
  (⌊(U.val a b).re * (2 : ℝ) ^ (r + 1)⌋, ⌊(U.val a b).im * (2 : ℝ) ^ (r + 1)⌋)

def coeff (r : ℕ) (c : Code) (a b : EdgeSpace) : ℂ :=
  ⟨(c a b).1 / (2 : ℝ) ^ (r + 1), (c a b).2 / (2 : ℝ) ^ (r + 1)⟩

private lemma signed_floor (x : ℝ) (b : ℕ) :
    |x - (⌊x * 2 ^ b⌋ : ℝ) / 2 ^ b| ≤ 1 / 2 ^ b := by
  have h : (0 : ℝ) < 2 ^ b := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h).mpr (Int.floor_le _))),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ h, add_comm]
  exact (Int.lt_floor_add_one _).le

theorem coeff_error (r : ℕ) (U : Gate EdgeSpace) (a b : EdgeSpace) :
    ‖U.val a b - coeff r (encode r U) a b‖ ≤ 1 / (2 : ℝ) ^ r := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add (signed_floor (U.val a b).re (r+1))
    (signed_floor (U.val a b).im (r+1))).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

private lemma coeff_bound (r : ℕ) (U : Gate EdgeSpace) (a b : EdgeSpace) :
    ‖coeff r (encode r U) a b‖ ≤ 2 := by
  have h := (abs_norm_sub_norm_le _ _).trans (coeff_error r U a b)
  have h₁ : 1 / (2 : ℝ) ^ r ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) |>.trans (by norm_num)
  linarith [(abs_le.mp h).1, unitary_entry_norm_le_one U a b]

variable {L d : ℕ}

def entry (r : ℕ) (g : Site L × Site L × Gate EdgeSpace) : Site L × Site L × Code :=
  (g.1, g.2.1, encode r g.2.2)

def step (r : ℕ) (ψ : State (Site L)) (g : Site L × Site L × Code) : State (Site L) :=
  fun x => ∑ a : EdgeSpace, coeff r g.2.2 (x g.1, x g.2.1) a *
    ψ (Function.update (Function.update x g.2.1 a.2) g.1 a.1)

def approxRun (r : ℕ) (gs : Layer L) : State (Site L) :=
  (gs.map (entry r)).foldl (step r) (ketZero (Site L))

lemma sum_four {f : EdgeSpace → ℂ} {B : ℝ} (h : ∀ a, ‖f a‖ ≤ B) :
    ‖∑ a, f a‖ ≤ 4 * B := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) (fun a _ => h a)).trans
  simp [EdgeSpace, Qubit]

private lemma product_error (r : ℕ) (U : Gate EdgeSpace) (a b : EdgeSpace)
    {x y : ℂ} {B : ℝ} (hy : ‖y‖ ≤ B) (hxy : ‖x - y‖ ≤ 1 / (2 : ℝ)^r * B) :
    ‖U.val a b * x - coeff r (encode r U) a b * y‖ ≤ 2 * (1 / (2 : ℝ)^r * B) := by
  have he : ∀ u v : ℂ, u * x - v * y = u * (x - y) + (u - v) * y := by intros; ring
  rw [he, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  refine add_le_add ?_ (mul_le_mul (coeff_error r U a b) hy (norm_nonneg _) (by positivity))
  exact (mul_le_of_le_one_left (norm_nonneg _) (unitary_entry_norm_le_one U a b)).trans hxy

/-- A deliberately coarse sup-norm invariant, valid even for an empty gate list. -/
theorem amplitude_bounds (r : ℕ) (gs : Layer L) (x : Config (Site L)) :
    let ψ := applyGateList gs (ketZero (Site L))
    let φ := approxRun r gs
    ‖ψ x‖ ≤ 8 ^ gs.length ∧ ‖φ x‖ ≤ 8 ^ gs.length ∧
      ‖ψ x - φ x‖ ≤ 1 / (2 : ℝ)^r * 8 ^ gs.length := by
  induction gs using List.reverseRecOn generalizing x with
  | nil =>
    simp only [applyGateList, approxRun, List.map_nil, List.foldl_nil, List.length_nil,
      pow_zero, sub_self, norm_zero, ketZero]
    split <;> simp
  | append_singleton gs g ih =>
    let ψ := applyGateList gs (ketZero (Site L))
    let φ := approxRun r gs
    let B := (8 : ℝ) ^ gs.length
    have hb : 0 ≤ B := by unfold B; positivity
    simp only [applyGateList, approxRun, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ]
    change ‖applyGate (g.1, g.2.1) g.2.2 ψ x‖ ≤ B * 8 ∧
      ‖step r φ (entry r g) x‖ ≤ B * 8 ∧
      ‖applyGate (g.1, g.2.1) g.2.2 ψ x - step r φ (entry r g) x‖ ≤
        1 / (2 : ℝ)^r * (B * 8)
    unfold applyGate step entry
    refine ⟨?_, ?_, ?_⟩
    · apply le_trans (b := 4 * B) _ (by linarith)
      apply sum_four
      intro a
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (unitary_entry_norm_le_one _ _ _)).trans (ih _).1
    · apply le_trans (b := 4 * (2 * B)) _ (by linarith)
      apply sum_four
      intro a
      rw [norm_mul]
      exact mul_le_mul (coeff_bound _ _ _ _) (ih _).2.1 (norm_nonneg _) (by norm_num)
    · rw [← sum_sub_distrib]
      apply le_trans (b := 4 * (2 * (1 / (2 : ℝ)^r * B))) _ (le_of_eq (by ring))
      apply sum_four
      intro a
      exact product_error _ _ _ _ (ih _).2.1 (ih _).2.2

private lemma born_error (r : ℕ) (gs : Layer L) (x : Site L → Bool) :
    |bornProb (applyGateList gs (ketZero (Site L))) x - bornProb (approxRun r gs) x| ≤
      2 * (1 / (2 : ℝ)^r) * 64 ^ gs.length := by
  obtain ⟨hx, hy, hxy⟩ := amplitude_bounds r gs (configBoolEquiv _ x)
  unfold bornProb
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  apply (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hxy) (add_le_add hx hy)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans
  rw [show (64 : ℝ) = 8 * 8 by norm_num, mul_pow]
  exact le_of_eq (by ring)

theorem gate_count (L d : ℕ) : (circuitEdges L d).length ≤ d * (L * L) := by
  have hm (r : Fin 4) : (matchingEdges L r).length ≤ L * L := by
    rw [← List.toFinset_card_of_nodup (Paper.Seeded.CircuitDisintegration.matchingEdges_nodup L r),
        ← show (univ : Finset (Site L)).card = L * L by simp [Site]]
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro a ha b hb he
    by_contra hab
    exact (matchingEdges_disjoint (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab).1 he
  suffices ∀ ts : List ℕ, (ts.flatMap fun t =>
      matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).length ≤ ts.length * (L * L) by
    simpa only [List.length_range] using this (List.range d)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (hm _)

/-- A common precision for every query, independent of sites and gate values.
The actual real and imaginary parts have one additional fractional bit. -/
def precision (L d m : ℕ) := L * L + 1 + 6 * (d * (L * L)) + m

def gatesOn (U : Gates L d) (A : Finset (Site L)) (i : Site L) : Layer L :=
  (backwardCone (insert i A) (circuitLayers L d U)).flatten

def estimate (U : Gates L d) (m : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) : Bool → ℝ :=
  joint (bornProb (approxRun (precision L d m) (gatesOn U A i))) A i x

lemma budget (n M m : ℕ) :
    (2 : ℝ) ^ n * (2 * (1 / 2 ^ (n + 1 + 6 * M + m)) * 64 ^ M) = 1 / 2 ^ m := by
  rw [pow_add, pow_add, pow_succ, pow_mul]
  norm_num
  field_simp
  ring

/-- Error on an actual event, compared to the original untruncated circuit. -/
theorem estimate_error (U : Gates L d) (m : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    |joint (circuitBorn L d U) A i x s - estimate U m A i x s| ≤ 1 / 2 ^ m := by
  have hlen : (gatesOn U A i).length ≤ d * (L * L) := by
    have h := (cone_sublist (circuitLayers L d U) (insert i A)).length_le
    rw [circuitLayers_flatten, zipGates, List.length_map, List.length_finRange] at h
    exact h.trans (gate_count L d)
  let r := precision L d m
  let S := univ.filter (fun y => agreeOn A x y ∧ y i = s)
  have hc : (S.card : ℝ) ≤ 2 ^ (L * L) := by
    have h := card_le_univ S
    rw [Fintype.card_fun, Fintype.card_bool, show Fintype.card (Site L) = L*L by simp [Site]] at h
    exact_mod_cast h
  rw [joint_on_backwardCone, applyLayers_flatten, estimate, joint, joint, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S) fun y _ => born_error r (gatesOn U A i) y).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hlen) (by positivity))
    (by positivity) (by positivity)).trans
  exact (budget _ _ _).le

def rule (U : Gates L d) (m b : ℕ) : WindowRule L where
  prob A i x := down b (normalize (estimate U m A i x false) (estimate U m A i x true))
  bounds A i x := by
    have hs := normalize_spec (estimate U m A i x false) (estimate U m A i x true)
    have h := down_bounds b hs.1
    exact ⟨h.1, h.2.1.trans hs.2.1⟩
  congr := by
    intro A i x y h
    unfold estimate
    rw [joint_congr h _ i false, joint_congr h _ i true]

theorem rule_accuracy (U : Gates L d) (m b : ℕ) :
    LocalAccuracy (circuitBorn L d U) (rule U m b) m b :=
  fun A i x => local_of_joint (circuitBorn_nonneg L d U) A i x m b
    (estimate U m A i x) (estimate_error U m A i x)

/-- The mask used to select a gate depends only on its two site addresses. -/
private lemma aux_congr (r : ℕ) (A : Finset (Site L)) {ls ls' : List (Layer L)}
    (h : ls.map (List.map (entry r)) = ls'.map (List.map (entry r))) :
    (backwardConeAux A ls).map (List.map (entry r)) =
    (backwardConeAux A ls').map (List.map (entry r)) := by
  induction ls generalizing ls' A with
  | nil => cases ls' <;> simp_all [backwardConeAux]
  | cons l ls ih =>
    cases ls' with
    | nil => simp at h
    | cons l' ls' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [backwardConeAux, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih _ h.2⟩
      have he := congrArg (List.filter fun g : Site L × Site L × Code =>
        decide (g.1 ∈ A ∨ g.2.1 ∈ A)) h.1
      rw [List.filter_map, List.filter_map] at he
      exact he

def inputs (r : ℕ) (U : Gates L d) : Fin (circuitEdges L d).length → Code :=
  fun k => encode r (U k)

/-- Finite data suffices for each transition, including the choice of the cone. -/
theorem rule_congr (m b : ℕ) {U V : Gates L d}
    (h : inputs (precision L d m) U = inputs (precision L d m) V) :
    rule U m b = rule V m b := by
  let r := precision L d m
  have hls : (circuitLayers L d U).map (List.map (entry r)) =
      (circuitLayers L d V).map (List.map (entry r)) :=
    circuitLayers_map_congr (encode r) (fun k => congrFun h k)
  have he (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :
      estimate U m A i x = estimate V m A i x := by
    have hgs : (gatesOn U A i).map (entry r) = (gatesOn V A i).map (entry r) := by
      unfold gatesOn backwardCone
      rw [List.map_flatten, List.map_flatten, List.map_reverse, List.map_reverse]
      apply congrArg List.flatten
      apply congrArg List.reverse
      apply aux_congr
      rw [List.map_reverse, List.map_reverse, hls]
    unfold estimate approxRun
    rw [hgs]
  unfold rule
  simp_rw [he]

theorem measurable_inputs (r : ℕ) : Measurable (fun U : Gates L d => inputs r U) := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun a =>
    measurable_pi_lambda _ fun b => ?_
  have hc : Continuous (fun U : Gates L d => (U k).val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp
      (continuous_subtype_val.comp (continuous_apply k)))
  exact (((Complex.continuous_re.comp hc).measurable.mul measurable_const).floor).prodMk
    (((Complex.continuous_im.comp hc).measurable.mul measurable_const).floor)

/-- The law factors through a countable space of signed integer arrays. This avoids
assuming continuity of the floor operation at a dyadic boundary. -/
theorem measurable_rule (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    Measurable (fun U : Gates L d => (rule U m b).law T w z) := by
  let f := fun U : Gates L d => (rule U m b).law T w z
  let g := fun U : Gates L d => inputs (precision L d m) U
  have he : f = (f ∘ Function.invFun g) ∘ g := by
    funext U
    have hi : g (Function.invFun g (g U)) = g U := Function.invFun_eq ⟨U, rfl⟩
    simp only [Function.comp_apply, f, rule_congr m b hi]
  change Measurable f
  rw [he]
  exact (measurable_of_countable _).comp (measurable_inputs _)

end
end Paper.Seeded.GatePrecision
