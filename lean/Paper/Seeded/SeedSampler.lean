import Paper.Seeded.IntegerQuery

/-! Operational semantics of a row sweep with one independent uniform b-bit word
per retained site. The gate lists are provided in integer form. -/
set_option autoImplicit false
namespace Paper.Seeded.IntegerQuery
open Finset FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.GatePrecision Paper.Seeded.Sampler Paper.Seeded.FinitePrecision

variable {L d b : ℕ}

def rank (i : Site L) : ℕ := i.1.val * L + i.2.val

/-- A reference sweep. Step k updates only the site of row-major rank k.
The two input tables B and E specify the retained windows and encoded cones. -/
def sweep (T : Finset (Site L)) (B : Site L → Finset (Site L))
    (E : Site L → List (WordGate L)) (seed : ↥T → Fin (2 ^ b)) : ℕ → Site L → Bool
  | 0 => fun _ => false
  | k + 1 =>
    let prev := sweep T B E seed k
    fun i => if rank i = k then
      if h : i ∈ T then draw (E i) (B i) i prev b (seed ⟨i,h⟩) else false
    else prev i

private lemma draw_congr {A : Finset (Site L)} {x y : Site L → Bool}
    (h : agreeOn A x y) (E : List (WordGate L)) (i : Site L) (u : Fin (2 ^ b)) :
    draw E A i x b u = draw E A i y b u := by
  have he (s : Bool) : numerator E A i x s = numerator E A i y s := by
    apply sum_congr _ fun _ _ => rfl
    ext z
    have he' : (∀ v ∈ A, z v = x v) ↔ (∀ v ∈ A, z v = y v) :=
      ⟨fun g v hv => (g v hv).trans (h v hv).symm, fun g v hv => (g v hv).trans (h v hv)⟩
    simp only [mem_filter, he']
  rw [draw, draw, he, he]

lemma prefix_iff (T : Finset (Site L)) (w : ℕ) (E : Site L → List (WordGate L))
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

noncomputable section

def output (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ)
    (seed : ↥T → Fin (2 ^ b)) : ↥T → Bool :=
  let B := retainedWindow T w
  let E := fun i => query U m (B i) i
  fun i => sweep T B E seed (L * L) i.val

theorem output_iff (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ)
    (seed : ↥T → Fin (2 ^ b)) (z : ↥T → Bool) :
    output U T w m b seed = z ↔ ∀ i : ↥T,
      let A := retainedWindow T w i
      draw (query U m A i) A i (pad T z) b (seed i) = z i := by
  have hr (i : Site L) : rank i < L * L := ((rowMajor L).symm i).isLt
  rw [funext_iff]
  simpa only [hr, forall_true_left] using
    prefix_iff T w (fun i => query U m (retainedWindow T w i) i) seed z (L*L)

/-- Count whole seed strings. Conditioning on a generated prefix never changes
the unused words. This identity includes the case T = ∅. -/
theorem output_law (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => output U T w m b seed = z).card : ℝ) /
      Fintype.card (↥T → Fin (2 ^ b)) = (rule U m b).law T w z := by
  let p := fun (i : ↥T) (a : Fin (2 ^ b)) =>
    let A := retainedWindow T w i
    draw (query U m A i) A i (pad T z) b a = z i
  have hc : (univ.filter fun seed => output U T w m b seed = z).card =
      ∏ i : ↥T, (univ.filter (p i)).card := by
    have he : (univ.filter fun seed => output U T w m b seed = z) =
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
  exact draw_kernel U m b (retainedWindow T w i) i (pad T z) (z i)

/-- Distribution induced by the finite sample space of seed arrays. -/
def seedLaw (U : Gates L d) (w m b : ℕ) (T : Finset (Site L)) (z : ↥T → Bool) : ℝ :=
  ((univ.filter fun seed => output U T w m b seed = z).card : ℝ) /
    Fintype.card (↥T → Fin (2 ^ b))

theorem seedLaw_eq (U : Gates L d) (w m b : ℕ) (T : Finset (Site L)) :
    seedLaw U w m b T = (rule U m b).law T w :=
  funext (output_law U T w m b)

end
end Paper.Seeded.IntegerQuery
