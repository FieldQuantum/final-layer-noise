import Paper.Seeded.GatePrecision

/-! An integer reference implementation of one rounded window query. This uses
enumeration, with a common denominator for each prefix of the encoded gate list. -/

set_option autoImplicit false
namespace Paper.Seeded.IntegerQuery
open Finset FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Strip Paper.Seeded.GatePrecision Paper.Seeded.Sampler Paper.Seeded.FinitePrecision

variable {L d : ℕ}

abbrev WordGate (L : ℕ) := Site L × Site L × Code
abbrev Pair := ℤ × ℤ
abbrev Vector (L : ℕ) := Config (Site L) → Pair

def mul (u v : Pair) : Pair :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def advance (ψ : Vector L) (g : WordGate L) : Vector L := fun x =>
  ∑ a : EdgeSpace, mul (g.2.2 (x g.1, x g.2.1) a)
    (ψ (Function.update (Function.update x g.2.1 a.2) g.1 a.1))

def run (gs : List (WordGate L)) : Vector L :=
  gs.foldl advance (fun x => if x = (fun _ => 0) then (1, 0) else (0, 0))

def square (z : Pair) : ℕ := z.1.natAbs ^ 2 + z.2.natAbs ^ 2

def numerator (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ :=
  ∑ y ∈ univ.filter (fun y : Site L → Bool => (∀ v ∈ A, y v = x v) ∧ y i = s),
    square (run gs (fun v => if y v then 1 else 0))

/-- Number of b-bit strings producing false. Includes the zero-denominator case. -/
def tickets (b u v : ℕ) : ℕ :=
  if u + v = 0 then 2 ^ b / 2 else (u * 2 ^ b) / (u + v)

def draw (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (b : ℕ) (seed : Fin (2 ^ b)) : Bool :=
  decide (tickets b (numerator gs A i x false) (numerator gs A i x true) ≤ seed.val)

noncomputable section

def asComplex (z : Pair) : ℂ := ⟨z.1, z.2⟩

theorem mul_eq (u v : Pair) :
    asComplex (mul u v) = asComplex u * asComplex v := by
  apply Complex.ext <;> simp [asComplex, mul]

theorem sum_eq (f : EdgeSpace → Pair) :
    asComplex (∑ a, f a) = ∑ a, asComplex (f a) := by
  apply Complex.ext <;> simp [asComplex, Complex.re_sum, Complex.im_sum, Prod.fst_sum, Prod.snd_sum]

theorem coeff_eq (r : ℕ) (c : Code) (a b : EdgeSpace) :
    asComplex (c a b) = coeff r c a b * (2 : ℂ)^(r+1) := by
  rw [← show ((2 : ℝ) : ℂ) = 2 by norm_num, ← Complex.ofReal_pow]
  apply Complex.ext <;> simp only [asComplex, coeff, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] <;> field_simp

def exponent (r k : ℕ) := (r + 1) * k

/-- Every prefix uses exactly the indicated common scale. -/
theorem run_eq (gs : Layer L) (r : ℕ) (x : Config (Site L)) :
    asComplex (run (gs.map (entry r)) x) =
      approxRun r gs x * (2 : ℂ) ^ exponent r gs.length := by
  induction gs using List.reverseRecOn generalizing x with
  | nil =>
    simp only [run, approxRun, List.map_nil, List.foldl_nil, ketZero, List.length_nil,
      exponent, mul_zero, pow_zero, mul_one]
    split <;> apply Complex.ext <;> simp [asComplex]
  | append_singleton gs g ih =>
    let φ := run (gs.map (entry r))
    simp only [run, approxRun, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    change asComplex (advance φ (entry r g) x) =
      step r (approxRun r gs) (entry r g) x * (2 : ℂ) ^ exponent r (gs.length + 1)
    rw [advance, sum_eq, step, sum_mul]
    apply sum_congr rfl
    intro a _
    unfold φ
    rw [mul_eq, ih, coeff_eq r]
    unfold exponent
    rw [Nat.mul_succ, pow_add]
    ring

theorem amplitude_size (gs : Layer L) (r : ℕ) (x : Config (Site L)) :
    let z := run (gs.map (entry r)) x
    max z.1.natAbs z.2.natAbs ≤ 2 ^ ((r + 4) * gs.length) := by
  intro z
  have hs : ‖asComplex z‖ ≤ (2 : ℝ) ^ ((r + 4) * gs.length) := by
    unfold z
    rw [run_eq, norm_mul, norm_pow, Complex.norm_ofNat]
    apply (mul_le_mul_of_nonneg_right (amplitude_bounds r gs x).2.1 (by positivity)).trans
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

theorem square_eq (z : Pair) : (square z : ℝ) = ‖asComplex z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [square, Nat.cast_add, Nat.cast_pow, Int.cast_natAbs, Int.cast_abs,
    sq_abs, asComplex]
  ring

theorem numerator_eq (gs : Layer L) (r : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (numerator (gs.map (entry r)) A i x s : ℝ) =
      joint (bornProb (approxRun r gs)) A i x s * ((2 : ℝ) ^ exponent r gs.length)^2 := by
  unfold numerator joint
  rw [Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [square_eq, run_eq, norm_mul, norm_pow, Complex.norm_ofNat, mul_pow]
  rfl

/-- Magnitudes of the integers kept for an event. Every summand is nonnegative. -/
theorem numerator_size (gs : Layer L) (r : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    numerator (gs.map (entry r)) A i x s ≤ 2 ^ (L * L + 1 + 2 * ((r + 4) * gs.length)) := by
  let S := univ.filter (fun y : Site L → Bool => (∀ v ∈ A, y v = x v) ∧ y i = s)
  have hc : S.card ≤ 2 ^ (L * L) := by
    simpa [Fintype.card_fun, Site] using card_le_univ S
  let B := 2 ^ ((r + 4) * gs.length)
  apply le_trans (b := ∑ _y ∈ S, (B^2 + B^2))
  · apply sum_le_sum
    intro y _
    have h := max_le_iff.mp (amplitude_size gs r (fun v => if y v then 1 else 0))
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

def query (U : Gates L d) (m : ℕ) (A : Finset (Site L)) (i : Site L) : List (WordGate L) :=
  (gatesOn U A i).map (entry (precision L d m))

theorem word_count {k n : ℕ} (hk : k ≤ n) :
    (univ.filter fun a : Fin n => a.val < k).card = k := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp
  · rw [show (univ.filter fun a : Fin n => a.val < k) = Iio (⟨k, h⟩ : Fin n) by
      ext a; simp [Fin.lt_def]]
    exact Fin.card_Iio _

/-- Exact probability of a binary draw, including clipping at zero total mass.
No real-valued operation is needed after the input list has been provided. -/
theorem draw_false (U : Gates L d) (m b : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) :
    ((univ.filter fun seed => draw (query U m A i) A i x b seed = false).card : ℝ) /
      2 ^ b = (rule U m b).prob A i x := by
  let gs := gatesOn U A i
  let r := precision L d m
  let D := ((2 : ℝ) ^ exponent r gs.length)^2
  have hD : 0 < D := by unfold D; positivity
  let u := fun s => numerator (query U m A i) A i x s
  have hu (s : Bool) : (u s : ℝ) / D = estimate U m A i x s :=
    (div_eq_iff hD.ne').mpr (numerator_eq gs r A i x s)
  let p := FinitePrecision.normalize (estimate U m A i x false) (estimate U m A i x true)
  have he : tickets b (u false) (u true) = ⌊p * 2 ^ b⌋₊ := by
    rw [tickets_eq b _ _ hD, hu, hu]
  have ht : tickets b (u false) (u true) ≤ 2 ^ b := by
    rw [he]
    have hp : p ≤ 1 := (normalize_spec _ _).2.1
    have hh := Nat.floor_mono (mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 ^ b) hp)
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, Nat.floor_natCast] at hh
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  simp only [draw, decide_eq_false_iff_not, not_le]
  rw [word_count ht, he]
  rfl

theorem draw_kernel (U : Gates L d) (m b : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    ((univ.filter fun seed => draw (query U m A i) A i x b seed = s).card : ℝ) /
      2 ^ b = (rule U m b).kernel A i x s := by
  cases s with
  | false => exact draw_false U m b A i x
  | true =>
    have h := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun seed => draw (query U m A i) A i x b seed = false)
    simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at h
    change _ = 1 - (rule U m b).prob A i x
    rw [← draw_false, eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

end
end Paper.Seeded.IntegerQuery
