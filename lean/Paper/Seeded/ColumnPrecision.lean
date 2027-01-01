import Paper.Seeded.ColumnPrecisionRule

/-!
# Exact law of the sweep for an arbitrary encoder

All columns use one supplied array of signed gate numerators. At a fixed
precision the conditional denominator is common to both outcomes. Their
ratio therefore uses integers only, including the zero-total branch.
The output law and the measurable rule agree without a closeness
hypothesis. Closeness is needed separately in 'rule_accuracy'.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnPrecision
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.LightCone
open Paper.Seeded.GatePrecision Paper.Seeded.IntegerQuery Paper.Seeded.FinitePrecision
open Paper.Seeded.Strip Paper.HaarMeasure Paper.Seeded.ColumnInput

noncomputable section
variable {L d : ℕ}

theorem run_eq (E : Encoder) (gs : Layer L) (p : ℕ) (x : Config (Site L)) :
    asComplex (run (gs.map (word E)) x) =
      decoded E p gs x * (2 : ℂ) ^ exponent p gs.length := by
  induction gs using List.reverseRecOn generalizing x with
  | nil =>
    simp only [run, decoded, List.map_nil, List.foldl_nil, ketZero, List.length_nil,
      exponent, mul_zero, pow_zero, mul_one]
    split <;> apply Complex.ext <;> simp [asComplex]
  | append_singleton gs g ih =>
    let φ := run (gs.map (word E))
    simp only [run, decoded, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    change asComplex (advance φ (word E g) x) =
      step p (decoded E p gs) (word E g) x * (2 : ℂ) ^ exponent p (gs.length + 1)
    rw [advance, IntegerQuery.sum_eq, step, sum_mul]
    apply sum_congr rfl
    intro a _
    unfold φ
    rw [IntegerQuery.mul_eq, ih, coeff_eq p]
    unfold exponent
    rw [Nat.mul_succ, pow_add]
    ring

theorem mass_eq (E : Encoder) (U : Gates L d) (m : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (numerator (ColumnInput.cone (coded E U) A i) A i x s : ℝ) =
      mass E U m A i x s * ((2 : ℝ)^exponent (precision L d m) (gatesOn U A i).length)^2 := by
  rw [cone_map]
  unfold numerator mass joint
  rw [Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [square_eq, run_eq E _ (precision L d m), norm_mul, norm_pow, Complex.norm_ofNat, mul_pow]
  rfl

theorem draw_false (E : Encoder) (U : Gates L d) (m b : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) :
    ((univ.filter fun seed =>
      draw (ColumnInput.cone (coded E U) A i) A i x b seed = false).card : ℝ) /
      2 ^ b = (rule E U m b).prob A i x := by
  let D := ((2 : ℝ)^exponent (precision L d m) (gatesOn U A i).length)^2
  have hD : 0 < D := by unfold D; positivity
  let u := fun s => numerator (ColumnInput.cone (coded E U) A i) A i x s
  have hu (s : Bool) : (u s : ℝ) / D = mass E U m A i x s :=
    (div_eq_iff hD.ne').mpr (mass_eq E U m A i x s)
  let p := FinitePrecision.normalize (mass E U m A i x false) (mass E U m A i x true)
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

theorem draw_kernel (E : Encoder) (U : Gates L d) (m b : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    ((univ.filter fun seed =>
      draw (ColumnInput.cone (coded E U) A i) A i x b seed = s).card : ℝ) /
      2 ^ b = (rule E U m b).kernel A i x s := by
  cases s with
  | false => exact draw_false E U m b A i x
  | true =>
    have h := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun seed => draw (ColumnInput.cone (coded E U) A i) A i x b seed = false)
    simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at h
    change _ = 1 - (rule E U m b).prob A i x
    rw [← draw_false, eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

def output (E : Encoder) (U : Gates L d) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2 ^ b)) : ↥T → Bool :=
  let B := retainedWindow T w
  let G := fun i => ColumnInput.cone (coded E U) (B i) i
  fun i => sweep T B G seed (L*L) i.val

theorem output_iff (E : Encoder) (U : Gates L d) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2 ^ b)) (z : ↥T → Bool) :
    output E U T w b seed = z ↔ ∀ i : ↥T,
      let A := retainedWindow T w i
      draw (ColumnInput.cone (coded E U) A i) A i (pad T z) b (seed i) = z i := by
  have hr (i : ↥T) : IntegerQuery.rank i.val < L * L := ((rowMajor L).symm i.val).isLt
  rw [funext_iff]
  simpa only [hr, forall_true_left] using
    prefix_iff T w (fun i => ColumnInput.cone (coded E U) (retainedWindow T w i) i) seed z (L*L)

theorem output_law (E : Encoder) (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => output E U T w b seed = z).card : ℝ) /
      Fintype.card (↥T → Fin (2 ^ b)) = (rule E U m b).law T w z := by
  let p := fun (i : ↥T) (a : Fin (2 ^ b)) =>
    let A := retainedWindow T w i
    draw (ColumnInput.cone (coded E U) A i) A i (pad T z) b a = z i
  have hc : (univ.filter fun seed => output E U T w b seed = z).card =
        ∏ i : ↥T, (univ.filter (p i)).card := by
    have he : (univ.filter fun seed => output E U T w b seed = z) =
        univ.filter (fun seed => ∀ i, p i (seed i)) := by
      ext seed
      simp only [mem_filter, output_iff, p]
    rw [he, ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypePiEquivPi (p := p)), Fintype.card_pi]
    exact prod_congr rfl (fun i _ => Fintype.card_subtype (p i))
  rw [hc, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib,
      WindowRule.law, ← prod_coe_sort T]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpad : pad T z i.val = z i := by simp [pad]
  rw [hpad]
  exact draw_kernel E U m b (retainedWindow T w i) i (pad T z) (z i)

end
end Paper.Seeded.ColumnPrecision
