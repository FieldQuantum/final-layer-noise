import Paper.Seeded.Readout

/-!
# Three uniform words per site implement the rounded output law

The first independent array selects the erased sites, the second drives
a retained sampler, and the third supplies the erased bits. All arrays
have the same fixed shape. The distribution proof sums out the unused
coordinates, so there is no division by the probability of a mask.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnReadout
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete
open Paper.Seeded.FinitePrecision

abbrev Words (L b : ℕ) := Site L → Fin (2^b)
abbrev Seeds (L b : ℕ) := Words L b × Words L b × Words L b
abbrev Draw (L b : ℕ) := (T : Finset (Site L)) → (↥T → Fin (2^b)) → ↥T → Bool

variable {L b g u : ℕ}

def mask (g : ℕ) (r : Words L b) : Finset (Site L) := univ.filter fun i => (r i).val < g

def complete (u : ℕ) (S : Finset (Site L)) (z : ↥(univ \ S) → Bool)
    (q : Words L b) (i : Site L) : Bool :=
  if i ∈ S then decide (u ≤ (q i).val) else pad (univ \ S) z i

def sample (g u : ℕ) (F : Draw L b) (r t q : Words L b) : Site L → Bool :=
  let S := mask g r
  let z := F (univ \ S) (fun i => t i.val)
  complete u S z q

noncomputable def prob {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (y : β) : ℝ :=
  ((univ.filter fun a => f a = y).card : ℝ) / Fintype.card α

section Uniform
variable {α β γ δ : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq δ]

/-- Composing independent draws, with the second function allowed to
depend on the output of the first. -/
theorem bind (f : α → β) (k : β → γ → δ) :
    prob (fun a : α × γ => k (f a.1) a.2) = push (prob f) (fun y => prob (k y)) := by
  funext z
  simp only [push, prob, ← sum_boole, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, div_mul_div_comm, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]

/-- Restricting a uniform word array to a fixed set is uniform on
smaller arrays. The complement contributes a common multiplicity. -/
theorem restrict [Nonempty γ] (T : Finset β) (f : (↥T → γ) → δ) :
    prob (fun t : β → γ => f (fun i => t i.val)) = prob f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : β => i ∈ T) (fun _ => γ)
  let U := {i : β // i ∉ T} → γ
  funext y
  have h := e.sum_comp (fun a => if f a.1 = y then (1 : ℝ) else 0)
  simp only [Equiv.piEquivPiSubtypeProd_apply, e] at h
  simp only [prob, ← sum_boole]
  rw [h, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  change (∑ a, ∑ _ : U, if f a = y then (1 : ℝ) else 0) / _ = _
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm (Fintype.card U : ℝ), mul_div_mul_right _ _ hU]

/-- A coordinatewise predicate on a word array. -/
theorem independent (p : β → γ → Prop) [∀ i, DecidablePred (p i)] :
    ((univ.filter fun t : β → γ => ∀ i, p i (t i)).card : ℝ) / Fintype.card (β → γ) =
      ∏ i, ((univ.filter (p i)).card : ℝ) / Fintype.card γ := by
  have hc : (univ.filter fun t : β → γ => ∀ i, p i (t i)).card =
      ∏ i, (univ.filter (p i)).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := p)),
      Fintype.card_pi]
    exact prod_congr rfl fun i _ => Fintype.card_subtype (p i)
  rw [hc, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]

end Uniform

private theorem word_false (hu : u ≤ 2^b) :
    prob (fun a : Fin (2^b) => decide (u ≤ a.val)) false = (u : ℝ) / 2^b := by
  simp only [prob, decide_eq_false_iff_not, not_le, IntegerQuery.word_count hu,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem word (hu : u ≤ 2^b) (z : Bool) :
    prob (fun a : Fin (2^b) => decide (u ≤ a.val)) z = bit ((u : ℝ) / 2^b) z := by
  cases z
  · exact word_false hu
  · change _ = 1 - (u : ℝ) / 2^b
    rw [← word_false hu, eq_sub_iff_add_eq]
    have h := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun a : Fin (2^b) => decide (u ≤ a.val) = false)
    simp only [Bool.not_eq_false, card_univ] at h
    unfold prob
    rw [← add_div, add_comm, ← Nat.cast_add, h]
    simp [div_self, pow_ne_zero]

theorem mask_law (hg : g ≤ 2^b) :
    prob (mask (L := L) (b := b) g) = maskWeight ((g : ℝ) / 2^b) := by
  funext S
  let p (i : Site L) (a : Fin (2^b)) := (a.val < g ↔ i ∈ S)
  have he (r : Words L b) : mask g r = S ↔ ∀ i, p i (r i) := by
    simp only [mask, Finset.ext_iff, mem_filter, mem_univ, true_and, p]
  have hi (i : Site L) :
      ((univ.filter (p i)).card : ℝ) / Fintype.card (Fin (2^b)) =
        if i ∈ S then (g : ℝ) / 2^b else 1 - (g : ℝ) / 2^b := by
    by_cases hm : i ∈ S
    · simp [p, hm, IntegerQuery.word_count hg]
    · simpa [prob, p, hm, bit] using word hg true
  have hs : (univ.filter fun i => i ∉ S) = univ \ S := by ext; simp
  unfold prob
  simp only [he]
  rw [independent p]
  simp only [hi, prod_ite, hs, filter_mem_eq_inter, univ_inter, prod_const, maskWeight]

theorem complete_law (hu : u ≤ 2^b) (S : Finset (Site L)) (z : ↥(univ \ S) → Bool) :
    prob (complete (b := b) u S z) = fillKernel ((u : ℝ)/2^b) S z := by
  funext x
  let p (i : Site L) (a : Fin (2^b)) :=
    (if i ∈ S then decide (u ≤ a.val) else pad (univ \ S) z i) = x i
  have he (r : Words L b) : complete u S z r = x ↔ ∀ i, p i (r i) := funext_iff
  have hi (i : Site L) :
      ((univ.filter (p i)).card : ℝ) / Fintype.card (Fin (2^b)) =
        if i ∈ S then bit ((u : ℝ) / 2^b) (x i)
        else if pad (univ \ S) z i = x i then 1 else 0 := by
    by_cases hm : i ∈ S
    · simpa only [p, hm, ↓reduceIte] using word hu (x i)
    · by_cases hz : pad (univ \ S) z i = x i <;> simp [p, hm, hz, div_self]
  have hs : (univ.filter fun i => i ∉ S) = univ \ S := by ext; simp
  unfold prob
  simp only [he]
  rw [independent p]
  simp only [hi]
  rw [prod_ite, hs, filter_mem_eq_inter, univ_inter, mul_comm, prod_boole, fillKernel]
  congr 1
  simp only [agreeOn, eq_comm]

/-- The actual finite sampler's law is precisely the readout mixture.
This also covers an empty retained set and thresholds 0 and 2^b. -/
theorem law (hg : g ≤ 2^b) (hu : u ≤ 2^b) (F : Draw L b) :
    prob (fun a : Seeds L b => sample g u F a.1 a.2.1 a.2.2) =
      fill ((g : ℝ)/2^b) ((u : ℝ)/2^b) (fun T => prob (F T)) := by
  let k (S : Finset (Site L)) (a : Words L b × Words L b) :=
    complete u S (F (univ \ S) (fun i => a.1 i.val)) a.2
  have he (S : Finset (Site L)) : prob (k S) =
      push (prob (F (univ \ S))) (fillKernel ((u : ℝ)/2^b) S) := by
    let T := univ \ S
    let f (a : Words L b) := F T (fun i => a i.val)
    have hr : prob f = prob (F T) := restrict T (F T)
    have hc (z : ↥T → Bool) : prob (complete (b := b) u S z) =
        fillKernel ((u : ℝ)/2^b) S z := complete_law hu S z
    exact (bind f (complete (b := b) u S)).trans (by rw [hr, funext hc])
  exact (bind (mask (L := L) (b := b) g) k).trans (by rw [mask_law hg, funext he]; rfl)

theorem digits {p : ℝ} (b : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : ⌊p * 2^b⌋₊ ≤ 2^b := by
  have h : (⌊p * 2^b⌋₊ : ℝ) ≤ 2^b :=
    (Nat.floor_le (mul_nonneg hp (by positivity))).trans
      (mul_le_of_le_one_left (by positivity) hp')
  exact_mod_cast h

theorem law_down {γ q : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : Draw L b) :
    prob (fun a : Seeds L b => sample ⌊γ * 2^b⌋₊ ⌊q * 2^b⌋₊ F a.1 a.2.1 a.2.2) =
      fill (down b γ) (down b q) (fun T => prob (F T)) :=
  law (digits b hγ hγ') (digits b hq hq') F

theorem seed_count (L b : ℕ) :
    Fintype.card (Seeds L b) = 2^(3 * (L*L) * b) := by
  simp only [Seeds, Words, Fintype.card_prod, Fintype.card_fun, Site, Fintype.card_fin]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

end Paper.Seeded.ColumnReadout
