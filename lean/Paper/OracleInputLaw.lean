import Paper.OracleInputError

/-! Finite words and the joint output law for arbitrary integer tables. -/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer Paper.ChannelsConcrete
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds

variable {L d r : ℕ}

variable {b : ℕ}

private lemma draw_congr {A : Finset (Site L)} {x y : Site L → Bool}
    (h : agreeOn A x y) (E : List (WordGate L)) (i : Site L) (u : Fin (2 ^ b)) :
    draw E A i x b u = draw E A i y b u := by
  rw [draw, draw, numerator_congr h _ i false, numerator_congr h _ i true]

private lemma prefix_iff (T : Finset (Site L)) (w : ℕ) (E : Site L → List (WordGate L))
    (seed : ↥T → Fin (2 ^ b)) (z : ↥T → Bool) (k : ℕ) :
    let B := retainedWindow T w
    (∀ i : ↥T, rank i.val < k → sweep T B E seed k i.val = z i) ↔
      ∀ i : ↥T, rank i.val < k → draw (E i) (B i) i (pad T z) b (seed i) = z i := by
  intro B
  induction k with
  | zero => simp
  | succ k ih =>
    have stay (i : ↥T) (hi : rank i.val < k) :
        sweep T B E seed (k+1) i.val = sweep T B E seed k i.val := by
      simp [sweep, hi.ne]
    have now (i : ↥T) (hi : rank i.val = k)
        (hp : ∀ j : ↥T, rank j.val < k → sweep T B E seed k j.val = z j) :
        sweep T B E seed (k+1) i.val = draw (E i) (B i) i (pad T z) b (seed i) := by
      rw [sweep]
      dsimp only
      rw [if_pos hi, dif_pos i.property]
      apply draw_congr
      intro j hj
      have hjT := (mem_inter.mp hj).1
      have hjr : rank j < rank i.val := (mem_filter.mp (mem_filter.mp (mem_inter.mp hj).2).1).2
      simp only [pad, dif_pos hjT]
      exact (hp ⟨j,hjT⟩ (hi ▸ hjr)).symm
    constructor
    · intro h i hi
      have hp := fun (j : ↥T) (hj : rank j.val < k) =>
        (stay j hj).symm.trans (h j (Nat.lt_succ_of_lt hj))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|he
      · exact ih.mp hp i he
      · exact (now i he hp).symm.trans (h i hi)
    · intro h i hi
      have hp := ih.mpr fun j hj => h j (Nat.lt_succ_of_lt hj)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|he
      · exact (stay i he).trans (hp i he)
      · exact (now i he hp).trans (h i hi)


theorem draw_false (ls : Table L) (b : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) :
    ((univ.filter fun seed => draw (queries ls A i) A i x b seed = false).card : ℝ) /
      2 ^ b = (rule ls b).prob A i x := by
  simp only [draw, decide_eq_false_iff_not, not_le]
  rw [word_count (tickets_le _ _ _)]
  rfl

theorem draw_kernel (ls : Table L) (b : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    ((univ.filter fun seed => draw (queries ls A i) A i x b seed = s).card : ℝ) /
      2 ^ b = (rule ls b).kernel A i x s := by
  cases s with
  | false => exact draw_false ls b A i x
  | true =>
    have h := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun seed => draw (queries ls A i) A i x b seed = false)
    simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at h
    change _ = 1 - (rule ls b).prob A i x
    rw [← draw_false, eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- Reference retained sampler, using exactly one independent word per retained site. -/
def output (ls : Table L) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2 ^ b)) : ↥T → Bool :=
  let B := retainedWindow T w
  let E := fun i => queries ls (B i) i
  fun i => sweep T B E seed (L * L) i.val


theorem output_iff (ls : Table L) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2 ^ b)) (z : ↥T → Bool) :
    output ls T w b seed = z ↔ ∀ i : ↥T,
      let A := retainedWindow T w i
      draw (queries ls A i) A i (pad T z) b (seed i) = z i := by
  have hr (i : Site L) : rank i < L * L := ((rowMajor L).symm i).isLt
  rw [funext_iff]
  simpa only [hr, forall_true_left] using
    prefix_iff T w (fun i => queries ls (retainedWindow T w i) i) seed z (L*L)

/-- Count whole seed strings. Conditioning on a generated prefix never changes
the unused words. This identity includes the case T = ∅. -/
theorem output_law (ls : Table L) (T : Finset (Site L)) (w b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => output ls T w b seed = z).card : ℝ) /
      Fintype.card (↥T → Fin (2 ^ b)) = (rule ls b).law T w z := by
  let p := fun (i : ↥T) (a : Fin (2 ^ b)) =>
    let A := retainedWindow T w i
    draw (queries ls A i) A i (pad T z) b a = z i
  have hc : (univ.filter fun seed => output ls T w b seed = z).card =
      ∏ i : ↥T, (univ.filter (p i)).card := by
    have he : (univ.filter fun seed => output ls T w b seed = z) =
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
  exact draw_kernel ls b (retainedWindow T w i) i (pad T z) (z i)


noncomputable section

private theorem independent_words (P : Site L → Fin (2^b) → Prop)
    [∀ i, DecidablePred (P i)] :
    ((univ.filter fun r : Words L b => ∀ i, P i (r i)).card : ℝ) /
      Fintype.card (Words L b) =
      ∏ i, ((univ.filter (P i)).card : ℝ) / 2^b := by
  have h : (univ.filter fun r : Words L b => ∀ i, P i (r i)).card =
      ∏ i, (univ.filter (P i)).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)),
      Fintype.card_pi]
    exact prod_congr rfl (fun i _ => Fintype.card_subtype (P i))
  simp only [h, Words, Fintype.card_pi, Nat.cast_prod, ← prod_div_distrib,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private theorem complement_count {g : ℕ} (hg : g ≤ 2^b) :
    ((univ.filter fun a : Fin (2^b) => g ≤ a.val).card : ℝ) / 2^b =
      1 - (g : ℝ) / 2^b := by
  have h := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun a : Fin (2^b) => a.val < g)
  simp only [not_lt, word_count hg, card_univ, Fintype.card_fin] at h
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

private theorem append_prob (q : ℝ) (S : Finset (Site L)) (x : Site L → Bool)
    (p : (↥(univ \ S) → Bool) → ℝ) :
    push p (fillKernel q S) x = p (fun i => x i.val) * ∏ i ∈ S, bit q (x i) := by
  let z : ↥(univ \ S) → Bool := fun i => x i.val
  have he (y : ↥(univ \ S) → Bool) : agreeOn (univ \ S) (pad (univ \ S) y) x ↔ z = y := by
    constructor
    · intro h
      funext i
      simpa [pad,z] using h i.val i.property
    · rintro rfl i hi
      simp [pad,hi,z]
  simp only [push, fillKernel, he, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq, z]

/-- Condition only on the selected set. The remaining words are independent,
including when all sites, or no sites, have been masked. -/
theorem complete_law (ls : Table L) (w : ℕ) {u : ℕ} (hu : u ≤ 2^b)
    (S : Finset (Site L)) (x : Site L → Bool) :
    ((univ.filter fun r : Words L b => complete (queries ls) w u S r = x).card : ℝ) /
      Fintype.card (Words L b) =
      push ((rule ls b).law (univ \ S) w) (fillKernel (u / (2 : ℝ)^b) S) x := by
  let T := univ \ S
  let z : ↥T → Bool := fun i => x i.val
  let B := retainedWindow T w
  let P := fun i (a : Fin (2^b)) =>
    (if i ∈ S then decide (u ≤ a.val)
     else draw (queries ls (B i) i) (B i) i (pad T z) b a) = x i
  have he : (univ.filter fun r : Words L b => complete (queries ls) w u S r = x) =
      univ.filter fun r => ∀ i, P i (r i) := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
    let seed : ↥T → Fin (2^b) := fun i => r i.val
    have hkeep (i) (hi : i ∈ T) :
        complete (queries ls) w u S r i = output ls T w b seed ⟨i,hi⟩ := by
      unfold complete
      simp only [context_eq, if_neg (mem_sdiff.mp hi).2]
      rfl
    constructor
    · intro h i
      have hz : output ls T w b seed = z := by
        funext j
        rw [← hkeep j.val j.property, h]
      by_cases hi : i ∈ S
      · simpa [P,complete,hi] using congrFun h i
      · have ht : i ∈ T := mem_sdiff.mpr ⟨mem_univ _,hi⟩
        simp only [P, if_neg hi]
        exact (output_iff ls T w b seed z).mp hz ⟨i,ht⟩
    · intro h
      have hz : output ls T w b seed = z := by
        refine (output_iff ls T w b seed z).mpr fun i => ?_
        simpa only [P,if_neg (mem_sdiff.mp i.property).2] using h i.val
      funext i
      by_cases hi : i ∈ S
      · simpa [P,complete,hi] using h i
      · rw [hkeep i (mem_sdiff.mpr ⟨mem_univ i,hi⟩), hz]
  rw [he, independent_words P, ← prod_sdiff (subset_univ S), append_prob,
    WindowRule.law]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hz : pad T z i = x i := by simp [pad,z,show i ∈ T from hi]
    simp only [P, if_neg (mem_sdiff.mp hi).2]
    exact (draw_kernel ls b (B i) i (pad T z) (x i)).trans (congrArg _ hz.symm)
  · refine prod_congr rfl fun i hi => ?_
    simp only [P, if_pos hi]
    cases x i
    · simp only [decide_eq_false_iff_not, not_le, word_count hu]; rfl
    · simp only [decide_eq_true_eq]
      exact complement_count hu

/-- Count pairs of word arrays by first grouping the flag array by its mask. -/
private theorem count_mix {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] (a : X → Z) (P : Z → Y → Prop) [∀ z, DecidablePred (P z)] :
    ((univ.filter fun r : X × Y => P (a r.1) r.2).card : ℝ) / Fintype.card (X × Y) =
      ∑ z, ((univ.filter fun x => a x = z).card : ℝ) / Fintype.card X *
        (((univ.filter (P z)).card : ℝ) / Fintype.card Y) := by
  rw [← sum_boole, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_fiberwise univ a, Finset.sum_div]
  apply sum_congr rfl
  intro z _
  rw [div_mul_div_comm]
  congr 1
  rw [← nsmul_eq_mul, ← sum_const, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  have hz := (mem_filter.mp hx).2
  subst z
  rfl

theorem execute_law (ls : Table L) (w : ℕ) {g u : ℕ} (hg : g ≤ 2^b) (hu : u ≤ 2^b)
    (x : Site L → Bool) :
    ((univ.filter fun r : Seed L b => execute (queries ls) w g u r = x).card : ℝ) /
      Fintype.card (Seed L b) =
      fill (g / (2 : ℝ)^b) (u / (2 : ℝ)^b) (fun T => (rule ls b).law T w) x := by
  have he := count_mix (mask (b := b) (L := L) g)
    (fun S (r : Words L b) => complete (queries ls) w u S r = x)
  simp only [mask_law hg, complete_law ls w hu] at he
  exact he


/-- Distribution obtained by counting actual pairs of words. -/
def law (ls : Table L) (w b g u : ℕ) (x : Site L → Bool) : ℝ :=
  ((univ.filter fun r : Seed L b => simulate ls w g u r = x).card : ℝ) /
    Fintype.card (Seed L b)

theorem simulate_law (ls : Table L) (w : ℕ) {g u : ℕ} (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    law ls w b g u =
      fill (g / (2 : ℝ)^b) (u / (2 : ℝ)^b) (fun T => (rule ls b).law T w) :=
  funext (execute_law ls w hg hu)

end
end Paper.OracleInput
