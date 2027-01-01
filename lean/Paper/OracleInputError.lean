import Paper.OracleInput

/-! Uniform numerical bounds for arbitrary answers on the selected gate list. -/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.HaarMeasure
noncomputable section

variable {L d r : ℕ}

/-- Reference state of a retained word list at a specified scale. -/
def decoded (r : ℕ) (zs : List (WordGate L)) : State (Site L) :=
  zs.foldl (step r) (ketZero (Site L))

private lemma sum_four {f : EdgeSpace → ℂ} {B : ℝ} (h : ∀ a, ‖f a‖ ≤ B) :
    ‖∑ a, f a‖ ≤ 4 * B := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) (fun a _ => h a)).trans
  simp [EdgeSpace, Qubit]

private lemma product_error {U : Gate EdgeSpace} {z : Code} (h : Close r U z) (a b : EdgeSpace)
    {x y : ℂ} {B : ℝ} (hy : ‖y‖ ≤ B) (hxy : ‖x - y‖ ≤ 1 / (2 : ℝ)^r * B) :
    ‖U.val a b * x - coeff r z a b * y‖ ≤ 2 * (1 / (2 : ℝ)^r * B) := by
  have he : ∀ u v : ℂ, u * x - v * y = u * (x - y) + (u - v) * y := by intros; ring
  rw [he, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  refine add_le_add ?_ (mul_le_mul (h a b) hy (norm_nonneg _) (by positivity))
  exact (mul_le_of_le_one_left (norm_nonneg _) (unitary_entry_norm_le_one U a b)).trans hxy


/-- Induct by adding a gate to the output end. The two lists can contain the
same edge many times and the integer labels need not be unique. -/
private theorem reverse_bounds {zs : List (WordGate L)} {gs : Layer L}
    (h : List.Forall₂ (AtGate r) zs gs) (x : Config (Site L)) :
    let ψ := applyGateList gs.reverse (ketZero (Site L))
    let φ := decoded r zs.reverse
    ‖ψ x‖ ≤ 8 ^ zs.length ∧ ‖φ x‖ ≤ 8 ^ zs.length ∧
      ‖ψ x - φ x‖ ≤ 1 / (2 : ℝ)^r * 8 ^ zs.length := by
  induction h generalizing x with
  | nil =>
    simp only [applyGateList, decoded, List.reverse_nil, List.foldl_nil, List.length_nil,
      pow_zero, sub_self, norm_zero, ketZero]
    split <;> simp
  | @cons z g zs gs hz _ ih =>
    let ψ := applyGateList gs.reverse (ketZero (Site L))
    let φ := decoded r zs.reverse
    let B := (8 : ℝ)^zs.length
    have hb : 0 ≤ B := by unfold B; positivity
    simp only [applyGateList, decoded, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_cons, pow_succ]
    change ‖applyGate (g.1, g.2.1) g.2.2 ψ x‖ ≤ B * 8 ∧
      ‖step r φ z x‖ ≤ B * 8 ∧
      ‖applyGate (g.1, g.2.1) g.2.2 ψ x - step r φ z x‖ ≤ 1 / (2 : ℝ)^r * (B * 8)
    unfold applyGate step
    rw [hz.1, hz.2.1]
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
      exact mul_le_mul (hz.2.2.norm _ _) (ih _).2.1 (norm_nonneg _) (by norm_num)
    · rw [← sum_sub_distrib]
      apply le_trans (b := 4 * (2 * (1 / (2 : ℝ)^r * B))) _ (le_of_eq (by ring))
      apply sum_four
      intro a
      exact product_error hz.2.2 _ _ (ih _).2.1 (ih _).2.2


theorem amplitude_bounds {zs : List (WordGate L)} {gs : Layer L}
    (h : List.Forall₂ (AtGate r) zs gs) (x : Config (Site L)) :
    let ψ := applyGateList gs (ketZero (Site L))
    let φ := decoded r zs
    ‖ψ x‖ ≤ 8 ^ zs.length ∧ ‖φ x‖ ≤ 8 ^ zs.length ∧
      ‖ψ x - φ x‖ ≤ 1 / (2 : ℝ)^r * 8 ^ zs.length := by
  simpa only [List.reverse_reverse, List.length_reverse] using reverse_bounds (List.rel_reverse h) x

lemma born_error {zs : List (WordGate L)} {gs : Layer L}
    (h : List.Forall₂ (AtGate r) zs gs) (x : Site L → Bool) :
    |bornProb (applyGateList gs (ketZero (Site L))) x - bornProb (decoded r zs) x| ≤
      2 * (1 / (2 : ℝ)^r) * 64 ^ zs.length := by
  obtain ⟨hx, hy, hxy⟩ := amplitude_bounds h (configBoolEquiv _ x)
  unfold bornProb
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  apply (mul_le_mul ((abs_norm_sub_norm_le _ _).trans hxy) (add_le_add hx hy)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans
  rw [show (64 : ℝ) = 8 * 8 by norm_num, mul_pow]
  exact le_of_eq (by ring)

lemma error_budget (n M m : ℕ) :
    (2 : ℝ) ^ n * (2 * (1 / 2 ^ (n + 1 + 6 * M + m)) * 64 ^ M) = 1 / 2 ^ m := by
  rw [pow_add, pow_add, pow_succ, pow_mul]
  norm_num
  field_simp
  ring

def estimate (ls : Table L) (r : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) : Bool → ℝ :=
  joint (bornProb (decoded r (queries ls A i))) A i x

/-- The error bound is pointwise, uniform over oracle choices, sites, and
records. Cancelling unitaries is done before estimating the entry errors. -/
theorem estimate_error {U : Gates L d} {m : ℕ} {ls : Table L}
    (h : Accurate U (precision L d m) ls)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    |joint (circuitBorn L d U) A i x s - estimate ls (precision L d m) A i x s| ≤ 1 / 2 ^ m := by
  have hlen : (queries ls A i).length ≤ d * (L * L) := cone_count h A i
  let S := univ.filter (fun y => agreeOn A x y ∧ y i = s)
  have hc : (S.card : ℝ) ≤ 2 ^ (L * L) := by
    have h := card_le_univ S
    rw [Fintype.card_fun, Fintype.card_bool, show Fintype.card (Site L) = L*L by simp [Site]] at h
    exact_mod_cast h
  rw [joint_on_backwardCone, applyLayers_flatten, estimate, joint, joint, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S) fun y _ => born_error (query_related h A i) y).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hlen) (by positivity))
    (by positivity) (by positivity)).trans
  exact (error_budget _ _ _).le


/-! The following equalities give the exact semantics for any integer list.
The large state and the full configuration sum are proof devices. -/

private theorem mul_eq (u v : Pair) :
    asComplex (mul u v) = asComplex u * asComplex v := by
  apply Complex.ext <;> simp [asComplex, mul]

private theorem sum_eq (f : EdgeSpace → Pair) :
    asComplex (∑ a, f a) = ∑ a, asComplex (f a) := by
  apply Complex.ext <;> simp [asComplex, Complex.re_sum, Complex.im_sum, Prod.fst_sum, Prod.snd_sum]

private theorem coeff_eq (r : ℕ) (c : Code) (a b : EdgeSpace) :
    asComplex (c a b) = coeff r c a b * (2 : ℂ)^(r+1) := by
  rw [← show ((2 : ℝ) : ℂ) = 2 by norm_num, ← Complex.ofReal_pow]
  apply Complex.ext <;> simp only [asComplex, coeff, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] <;> field_simp

/-- Every prefix uses exactly the indicated common scale. -/
theorem run_eq (gs : List (WordGate L)) (r : ℕ) (x : Config (Site L)) :
    asComplex (run gs x) =
      decoded r gs x * (2 : ℂ) ^ exponent r gs.length := by
  induction gs using List.reverseRecOn generalizing x with
  | nil =>
    simp only [run, decoded, List.foldl_nil, ketZero, List.length_nil,
      exponent, mul_zero, pow_zero, mul_one]
    split <;> apply Complex.ext <;> simp [asComplex]
  | append_singleton gs g ih =>
    let φ := run gs
    simp only [run, decoded, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    change asComplex (advance φ g x) =
      step r (decoded r gs) g x * (2 : ℂ) ^ exponent r (gs.length + 1)
    rw [advance, sum_eq, step, sum_mul]
    apply sum_congr rfl
    intro a _
    unfold φ
    rw [mul_eq, ih, coeff_eq r]
    unfold exponent
    rw [Nat.mul_succ, pow_add]
    ring

theorem amplitude_size {gs : List (WordGate L)} {es : Layer L}
    (h : List.Forall₂ (AtGate r) gs es) (x : Config (Site L)) :
    let z := run gs x
    max z.1.natAbs z.2.natAbs ≤ 2 ^ ((r + 4) * gs.length) := by
  intro z
  have hs : ‖asComplex z‖ ≤ (2 : ℝ) ^ ((r + 4) * gs.length) := by
    unfold z
    rw [run_eq, norm_mul, norm_pow, Complex.norm_ofNat]
    apply (mul_le_mul_of_nonneg_right (amplitude_bounds h x).2.1 (by positivity)).trans
    rw [show (r + 4) * gs.length = 3 * gs.length + exponent r gs.length by
      unfold exponent; ring, pow_add, pow_mul]
    norm_num
  have h₁ := (Complex.abs_re_le_norm _).trans hs
  have h₂ := (Complex.abs_im_le_norm _).trans hs
  simp only [asComplex] at h₁ h₂
  rw [← Int.cast_abs, ← Int.cast_natAbs] at h₁ h₂
  apply max_le
  · exact_mod_cast h₁
  · exact_mod_cast h₂

private theorem square_eq (z : Pair) : (square z : ℝ) = ‖asComplex z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [square, Nat.cast_add, Nat.cast_pow, Int.cast_natAbs, Int.cast_abs,
    sq_abs, asComplex]
  ring

theorem numerator_eq (gs : List (WordGate L)) (r : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (numerator gs A i x s : ℝ) =
      joint (bornProb (decoded r gs)) A i x s * ((2 : ℝ) ^ exponent r gs.length)^2 := by
  unfold numerator joint
  rw [Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [square_eq, run_eq, norm_mul, norm_pow, Complex.norm_ofNat, mul_pow]
  rfl

/-- Magnitudes of the integers kept for an event. Every summand is nonnegative. -/
theorem numerator_size {gs : List (WordGate L)} {es : Layer L}
    (h : List.Forall₂ (AtGate r) gs es) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    numerator gs A i x s ≤ 2 ^ (L * L + 1 + 2 * ((r + 4) * gs.length)) := by
  let S := univ.filter (fun y : Site L → Bool => (∀ v ∈ A, y v = x v) ∧ y i = s)
  have hc : S.card ≤ 2 ^ (L * L) := by
    simpa [Fintype.card_fun, Site] using card_le_univ S
  let B := 2 ^ ((r + 4) * gs.length)
  apply le_trans (b := ∑ _y ∈ S, (B^2 + B^2))
  · apply sum_le_sum
    intro y _
    have h := max_le_iff.mp (amplitude_size h (fun v => if y v then 1 else 0))
    exact Nat.add_le_add (Nat.pow_le_pow_left h.1 _) (Nat.pow_le_pow_left h.2 _)
  · rw [sum_const, smul_eq_mul]
    apply (Nat.mul_le_mul_right _ hc).trans
    unfold B
    rw [pow_add, pow_succ, Nat.mul_comm 2 ((r + 4) * gs.length), pow_mul]
    exact le_of_eq (by ring)

theorem tickets_eq (b u v : ℕ) {D : ℝ} (hD : 0 < D) :
    tickets b u v = ⌊FinitePrecision.normalize (u / D) (v / D) * 2 ^ b⌋₊ := by
  unfold FinitePrecision.normalize tickets
  rw [max_eq_right (by positivity : (0 : ℝ) ≤ u / D),
    max_eq_right (by positivity : (0 : ℝ) ≤ v / D), ← add_div, ← Nat.cast_add]
  by_cases h : u + v = 0
  · rw [if_pos h, h, Nat.cast_zero, zero_div, if_pos rfl, div_mul_eq_mul_div, one_mul]
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), Nat.floor_div_natCast, ← Nat.cast_pow,
      Nat.floor_natCast]
  · have hp : (↑(u + v) : ℝ) ≠ 0 := by exact_mod_cast h
    rw [if_neg h, if_neg (div_ne_zero hp hD.ne'), div_div_div_cancel_right₀ hD.ne',
      div_mul_eq_mul_div, Nat.floor_div_natCast, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast]


theorem tickets_le (b u v : ℕ) : tickets b u v ≤ 2^b := by
  unfold tickets
  split
  · exact Nat.div_le_self _ _
  · rename_i h
    apply (Nat.div_le_div_right (Nat.mul_le_mul_right (2^b) (Nat.le_add_right u v))).trans
    exact (Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)).le

theorem numerator_congr {A : Finset (Site L)} {x y : Site L → Bool}
    (h : agreeOn A x y) (gs : List (WordGate L)) (i : Site L) (s : Bool) :
    numerator gs A i x s = numerator gs A i y s := by
  apply sum_congr _ fun _ _ => rfl
  ext z
  have he : (∀ v ∈ A, z v = x v) ↔ (∀ v ∈ A, z v = y v) :=
    ⟨fun g v hv => (g v hv).trans (h v hv).symm, fun g v hv => (g v hv).trans (h v hv)⟩
  simp only [mem_filter, he]

/-- The law on an arbitrary integer table. Its definition makes no use of
the exact circuit, the denominator of the gates or a precision certificate. -/
def rule (ls : Table L) (b : ℕ) : WindowRule L where
  prob A i x :=
    let u := numerator (queries ls A i) A i x
    (tickets b (u false) (u true) : ℝ) / 2^b
  bounds A i x := by
    dsimp only
    refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < 2^b)).mpr ?_⟩
    exact_mod_cast tickets_le b _ _
  congr := by
    intro A i x y h
    dsimp only
    rw [numerator_congr h _ i false, numerator_congr h _ i true]

theorem rule_prob (ls : Table L) (b r : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) :
    (rule ls b).prob A i x =
      down b (FinitePrecision.normalize (estimate ls r A i x false) (estimate ls r A i x true)) := by
  let gs := queries ls A i
  let D := ((2 : ℝ) ^ exponent r gs.length)^2
  have hD : 0 < D := by unfold D; positivity
  have hu (s : Bool) : (numerator gs A i x s : ℝ) / D = estimate ls r A i x s :=
    (div_eq_iff hD.ne').mpr (numerator_eq gs r A i x s)
  rw [← hu, ← hu, down, ← tickets_eq b _ _ hD]
  rfl

theorem rule_accuracy {U : Gates L d} {m : ℕ} {ls : Table L}
    (h : Accurate U (precision L d m) ls) (b : ℕ) :
    LocalAccuracy (circuitBorn L d U) (rule ls b) m b := by
  intro A i x
  rw [rule_prob ls b (precision L d m)]
  exact local_of_joint (circuitBorn_nonneg L d U) A i x m b
    (estimate ls (precision L d m) A i x) (estimate_error h A i x)

end
end Paper.OracleInput
