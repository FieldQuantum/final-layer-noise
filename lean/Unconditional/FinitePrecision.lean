import FinalLayer.Hybrid
import FinalLayer.Window
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Finite-precision true-prefix hybrid, complex dyadic tensor contraction
telescoping and bit-length bounds, dyadic draw and ternary-weight rounding,
total error budget, and doubled-strip backward-cone cut-width bounds (SM Sec. VII.C & VIII.A). -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real
noncomputable section

/-! ### 1. Sequential binary sampler and true-prefix hybrid (SM Sec. VII.C) -/

/-- Prefix of length `k` of a bitstring `x : Fin n → Bool`. -/
def bitPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool) : Fin k → Bool :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Sequential law on `Fin n → Bool` determined by conditional probabilities
`cond k b ∈ [0,1]` of outputting `false` at step `k` given prefix `b : Fin k → Bool`. -/
def seqLaw {n : ℕ} (cond : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ k : Fin n, bit (cond k (bitPrefix k.1 k.2.le x)) (x k)

/-- Prefix marginal probability under `cond` of observing `b : Fin m → Bool`. -/
def seqMarg {n : ℕ} (cond : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ)
    (m : ℕ) (hm : m ≤ n) (b : Fin m → Bool) : ℝ :=
  ∏ j : Fin m, bit (cond ⟨j.1, lt_of_lt_of_le j.2 hm⟩ (fun i => b ⟨i.1, lt_trans i.2 j.2⟩)) (b j)

private theorem bit_sum_one (p : ℝ) : ∑ b : Bool, bit p b = 1 := by
  rw [Fintype.sum_bool]
  simp [bit]

private theorem bit_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bit p b := by
  cases b <;> simp [bit] <;> linarith

private theorem seqLaw_sum_tail {n : ℕ} (cond : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ)
    (m : ℕ) (hm : m ≤ n) (b : Fin m → Bool) :
    (∑ s : {k : Fin n // m ≤ k.1} → Bool,
      ∏ k : {k : Fin n // m ≤ k.1},
        let x : Fin n → Bool := fun j =>
          if hj : j.1 < m then b ⟨j.1, hj⟩ else s ⟨j, not_lt.mp hj⟩
        bit (cond k.1 (bitPrefix k.1.1 k.1.2.le x)) (x k.1)) = 1 := by
  -- Induction on `d = n - m`.
  obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_of_le hm).symm⟩
  induction d generalizing m with
  | zero =>
    have hm_eq : m = n := by omega
    have hemp : IsEmpty {k : Fin n // m ≤ k.1} := ⟨fun ⟨k, hk⟩ => by omega⟩
    have huniv : (univ : Finset ({k : Fin n // m ≤ k.1} → Bool)) = {isEmptyElim} := by
      ext f; simp only [mem_univ, mem_singleton, true_iff]; ext ⟨k, hk⟩; omega
    rw [huniv, Finset.sum_singleton]
    exact Finset.prod_eq_one fun ⟨k, hk⟩ _ => by omega
  | succ d ih =>
    have hm1 : m + 1 ≤ n := by omega
    have hmn : m < n := by omega
    let km : Fin n := ⟨m, hmn⟩
    let ksub : {k : Fin n // m ≤ k.1} := ⟨km, le_rfl⟩
    -- Split `s` into `s ksub : Bool` and `s' : {k : Fin n // m + 1 ≤ k.1} → Bool`.
    let eS : (Bool × ({k : Fin n // m + 1 ≤ k.1} → Bool)) ≃ ({k : Fin n // m ≤ k.1} → Bool) :=
      { toFun := fun p j =>
          if hj : j.1.1 = m then p.1
          else p.2 ⟨j.1, by have := j.2; omega⟩
        invFun := fun s => (s ksub, fun j => s ⟨j.1, by have := j.2; omega⟩)
        left_inv := fun ⟨b0, s'⟩ => by
          ext
          · simp [ksub, km]
          · rename_i j
            have hne : j.1.1 ≠ m := by have := j.2; omega
            simp [hne]
        right_inv := fun s => by
          ext ⟨j, hj⟩
          by_cases h : j.1 = m
          · simp only [dif_pos h]
            congr 1; apply Subtype.ext; exact Fin.ext h.symm
          · simp only [dif_neg h] }
    rw [← eS.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (b0 : Bool) (s' : {k : Fin n // m + 1 ≤ k.1} → Bool),
        let b' : Fin (m + 1) → Bool := fun i =>
          if hi : i.1 < m then b ⟨i.1, hi⟩ else b0
        (∏ k : {k : Fin n // m ≤ k.1},
          let x : Fin n → Bool := fun j =>
            if hj : j.1 < m then b ⟨j.1, hj⟩ else eS (b0, s') ⟨j, not_lt.mp hj⟩
          bit (cond k.1 (bitPrefix k.1.1 k.1.2.le x)) (x k.1)) =
        bit (cond km b) b0 *
        (∏ k : {k : Fin n // m + 1 ≤ k.1},
          let x' : Fin n → Bool := fun j =>
            if hj : j.1 < m + 1 then b' ⟨j.1, hj⟩ else s' ⟨j, not_lt.mp hj⟩
          bit (cond k.1 (bitPrefix k.1.1 k.1.2.le x')) (x' k.1)) := by
      intro b0 s' b'
      rw [← Finset.mul_prod_erase univ _ (mem_univ ksub)]
      congr 1
      · have hxkm : (if hj : km.1 < m then b ⟨km.1, hj⟩
            else eS (b0, s') ⟨km, not_lt.mp hj⟩) = b0 := by
          simp [km, eS]
        have hpref : bitPrefix km.1 km.2.le
            (fun j => if hj : j.1 < m then b ⟨j.1, hj⟩
              else eS (b0, s') ⟨j, not_lt.mp hj⟩) = b := by
          ext i
          simp [bitPrefix, km, i.2]
        change bit (cond km (bitPrefix km.1 km.2.le
            (fun j => if hj : j.1 < m then b ⟨j.1, hj⟩
              else eS (b0, s') ⟨j, not_lt.mp hj⟩)))
          (if hj : km.1 < m then b ⟨km.1, hj⟩
            else eS (b0, s') ⟨km, not_lt.mp hj⟩) = bit (cond km b) b0
        rw [hxkm, hpref]
      · refine Finset.prod_bij (fun k hk => ⟨k.1, by
            have hne : k ≠ ksub := Finset.ne_of_mem_erase hk
            have h1 : k.1.1 ≠ m := fun he => hne (Subtype.ext (Fin.ext he))
            have h2 := k.2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun k₁ _ k₂ _ h => Subtype.ext (by
            have := congrArg Subtype.val h; exact this))
          (fun j _ => ⟨⟨j.1, by have := j.2; omega⟩,
            Finset.mem_erase.mpr ⟨fun he => by
              have h1 : j.1.1 = m := congrArg (fun z => z.1.1) he
              have := j.2; omega, mem_univ _⟩, rfl⟩)
          (fun k hk => ?_)
        dsimp only
        have hx_eq : ∀ j : Fin n,
            (if hj : j.1 < m then b ⟨j.1, hj⟩ else eS (b0, s') ⟨j, not_lt.mp hj⟩) =
            (if hj : j.1 < m + 1 then b' ⟨j.1, hj⟩ else s' ⟨j, not_lt.mp hj⟩) := by
          intro j
          by_cases h1 : j.1 < m
          · have h2 : j.1 < m + 1 := by omega
            simp [h1, h2, b']
          · by_cases h2 : j.1 = m
            · have h3 : j.1 < m + 1 := by omega
              simp [h1, h2, h3, b', eS]
            · have h3 : ¬ j.1 < m + 1 := by omega
              simp [h1, h2, h3, eS]
        simp_rw [hx_eq]
    have hsum_b0 : ∀ b0 : Bool,
        (∑ s' : {k : Fin n // m + 1 ≤ k.1} → Bool,
          ∏ k : {k : Fin n // m ≤ k.1},
            let x : Fin n → Bool := fun j =>
              if hj : j.1 < m then b ⟨j.1, hj⟩ else eS (b0, s') ⟨j, not_lt.mp hj⟩
            bit (cond k.1 (bitPrefix k.1.1 k.1.2.le x)) (x k.1)) =
        bit (cond km b) b0 := by
      intro b0
      simp_rw [hsplit b0]
      rw [← Finset.mul_sum]
      let b' : Fin (m + 1) → Bool := fun i =>
        if hi : i.1 < m then b ⟨i.1, hi⟩ else b0
      have htail := ih (m + 1) hm1 b' (by omega)
      rw [htail, mul_one]
    simp_rw [hsum_b0]
    exact bit_sum_one _

/-- Hybrid step: replacing step `m` of a sequential binary sampler from `p` to `q`
(using exact prefix `p` before `m` and `q` after `m`) shifts TV by at most
`∑ b : Fin m → Bool, seqMarg p m b * tv (bit (p m b)) (bit (q m b))`. -/
theorem seqLaw_hybrid_step {n : ℕ}
    (p q : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ)
    (hp0 : ∀ k b, 0 ≤ p k b) (hp1 : ∀ k b, p k b ≤ 1)
    (hq0 : ∀ k b, 0 ≤ q k b) (hq1 : ∀ k b, q k b ≤ 1)
    (m : Fin n) :
    let H : ℕ → ∀ k : Fin n, (Fin k.1 → Bool) → ℝ := fun t k b =>
      if k.1 < t then q k b else p k b
    tv (seqLaw (H m.1)) (seqLaw (H (m.1 + 1))) ≤
      ∑ b : Fin m.1 → Bool,
        seqMarg q m.1 m.2.le b * tv (bit (p m b)) (bit (q m b)) := by
  intro H
  have hH_ge : ∀ (t : ℕ) (k : Fin n) (b : Fin k.1 → Bool), 0 ≤ H t k b ∧ H t k b ≤ 1 := by
    intro t k b; dsimp only [H]; split_ifs
    · exact ⟨hq0 k b, hq1 k b⟩
    · exact ⟨hp0 k b, hp1 k b⟩
  -- Split `x : Fin n → Bool` into prefix `b : Fin m → Bool`, current bit `b0 : Bool`,
  -- and suffix `s : {k : Fin n // m + 1 ≤ k.1} → Bool`.
  let eX : ((Fin m.1 → Bool) × Bool × ({k : Fin n // m.1 + 1 ≤ k.1} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun ⟨b, b0, s⟩ j =>
        if hj1 : j.1 < m.1 then b ⟨j.1, hj1⟩
        else if hj2 : j.1 = m.1 then b0
        else s ⟨j, by omega⟩
      invFun := fun x =>
        (fun i => x ⟨i.1, lt_trans i.2 m.2⟩, x m, fun j => x j.1)
      left_inv := fun ⟨b, b0, s⟩ => by
        ext
        · rename_i i; simp [i.2]
        · simp
        · rename_i j
          have h1 : ¬ j.1.1 < m.1 := by have := j.2; omega
          have h2 : j.1.1 ≠ m.1 := by have := j.2; omega
          simp [h1, h2]
      right_inv := fun x => by
        ext j
        by_cases h1 : j.1 < m.1
        · simp [h1]
        · by_cases h2 : j.1 = m.1
          · simp only [dif_neg h1, dif_pos h2]
            congr 1; exact Fin.ext h2.symm
          · simp [h1, h2] }
  have hfactor : ∀ (t : ℕ) (ht : t = m.1 ∨ t = m.1 + 1)
      (b : Fin m.1 → Bool) (b0 : Bool) (s : {k : Fin n // m.1 + 1 ≤ k.1} → Bool),
      seqLaw (H t) (eX (b, b0, s)) =
        seqMarg q m.1 m.2.le b *
        bit (if t = m.1 then p m b else q m b) b0 *
        (∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
          bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1)) := by
    intro t ht b b0 s
    unfold seqLaw
    -- Partition `univ : Finset (Fin n)` into `< m`, `= m`, and `> m`.
    have hsplit_fin :
        (univ : Finset (Fin n)) =
          (univ.filter fun k : Fin n => k.1 < m.1) ∪
          ({m} ∪ (univ.filter fun k : Fin n => m.1 + 1 ≤ k.1)) := by
      ext k; simp only [mem_univ, mem_union, mem_filter, mem_singleton, true_and, true_iff]
      by_cases h1 : k.1 < m.1
      · exact Or.inl h1
      · by_cases h2 : k.1 = m.1
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr (by omega))
    have hd1 : Disjoint (univ.filter fun k : Fin n => k.1 < m.1)
        ({m} ∪ (univ.filter fun k : Fin n => m.1 + 1 ≤ k.1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hk1 hk2
      rcases hk2 with rfl | h2 <;> omega
    have hd2 : Disjoint ({m} : Finset (Fin n))
        (univ.filter fun k : Fin n => m.1 + 1 ≤ k.1) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_singleton, mem_filter, mem_univ, true_and] at hk1 hk2
      subst hk1; omega
    conv_lhs => rw [hsplit_fin, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
    rw [mul_assoc]
    congr 1
    · -- Prefix `< m`: `H t = q` since `k < m ≤ t`.
      unfold seqMarg
      refine Finset.prod_bij (fun k hk => ⟨k.1, (mem_filter.mp hk).2⟩)
        (fun _ _ => mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
        (fun j _ => ⟨⟨j.1, lt_trans j.2 m.2⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
        (fun k hk => ?_)
      have hkm : k.1 < m.1 := (mem_filter.mp hk).2
      have hkt : k.1 < t := by rcases ht with rfl | rfl <;> omega
      have hxk : eX (b, b0, s) k = b ⟨k.1, hkm⟩ := by
        simp [eX, show k < m from hkm]
      have hpref : bitPrefix k.1 k.2.le (eX (b, b0, s)) =
          fun i => b ⟨i.1, lt_trans i.2 hkm⟩ := by
        ext i
        simp only [bitPrefix, eX, Equiv.coe_fn_mk, dif_pos (lt_trans i.2 hkm)]
      simp only [H, if_pos hkt, hxk, hpref]
    · congr 1
      · -- Current step `= m`: `H m = p`, `H (m+1) = q`.
        have hxm : eX (b, b0, s) m = b0 := by simp [eX]
        have hpref : bitPrefix m.1 m.2.le (eX (b, b0, s)) = b := by
          ext i
          simp only [bitPrefix, eX, Equiv.coe_fn_mk, dif_pos i.2]
        rw [hxm, hpref]
        rcases ht with rfl | rfl
        · simp [H]
        · simp [H]
      · -- Suffix `≥ m + 1`: `H t = p` since `¬ k < t`.
        refine Finset.prod_bij (fun k hk => ⟨k, (mem_filter.mp hk).2⟩)
          (fun _ _ => mem_univ _)
          (fun k₁ _ k₂ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
          (fun k hk => ?_)
        have hkm : m.1 + 1 ≤ k.1 := (mem_filter.mp hk).2
        have hkt : ¬ k.1 < t := by rcases ht with rfl | rfl <;> omega
        simp only [H, if_neg hkt]
  -- Evaluate TV directly using `eX`.
  unfold tv
  rw [← eX.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_div]
  apply sum_le_sum; intro b _
  rw [Fintype.sum_prod_type]
  have hmarg_nn : 0 ≤ seqMarg q m.1 m.2.le b :=
    Finset.prod_nonneg fun j _ => bit_nonneg (hq0 _ _) (hq1 _ _) _
  have hterm : ∀ (b0 : Bool) (s : {k : Fin n // m.1 + 1 ≤ k.1} → Bool),
      |seqLaw (H m.1) (eX (b, b0, s)) - seqLaw (H (m.1 + 1)) (eX (b, b0, s))| =
      seqMarg q m.1 m.2.le b * |bit (p m b) b0 - bit (q m b) b0| *
        (∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
          bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1)) := by
    intro b0 s
    rw [hfactor m.1 (Or.inl rfl) b b0 s, hfactor (m.1 + 1) (Or.inr rfl) b b0 s]
    simp only [↓reduceIte, Nat.add_eq_left, one_ne_zero]
    rw [show seqMarg q m.1 m.2.le b * bit (p m b) b0 *
        (∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
          bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1)) -
        seqMarg q m.1 m.2.le b * bit (q m b) b0 *
        (∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
          bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1)) =
      seqMarg q m.1 m.2.le b * (bit (p m b) b0 - bit (q m b) b0) *
        (∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
          bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1)) by ring]
    have htail_nn : 0 ≤ ∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
        bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1) :=
      Finset.prod_nonneg fun k _ => bit_nonneg (hp0 _ _) (hp1 _ _) _
    rw [abs_mul, abs_mul, abs_of_nonneg hmarg_nn, abs_of_nonneg htail_nn]
  simp_rw [hterm]
  have hsum_s : ∀ b0 : Bool,
      (∑ s : {k : Fin n // m.1 + 1 ≤ k.1} → Bool,
        seqMarg q m.1 m.2.le b * |bit (p m b) b0 - bit (q m b) b0| *
          (∏ k : {k : Fin n // m.1 + 1 ≤ k.1},
            bit (p k.1 (bitPrefix k.1.1 k.1.2.le (eX (b, b0, s)))) (eX (b, b0, s) k.1))) =
      seqMarg q m.1 m.2.le b * |bit (p m b) b0 - bit (q m b) b0| := by
    intro b0
    rw [← Finset.mul_sum]
    let b' : Fin (m.1 + 1) → Bool := fun i => if hi : i.1 < m.1 then b ⟨i.1, hi⟩ else b0
    have htail := seqLaw_sum_tail p (m.1 + 1) m.2 b'
    have hcongr : ∀ s : {k : Fin n // m.1 + 1 ≤ k.1} → Bool,
        eX (b, b0, s) = fun j => if hj : j.1 < m.1 + 1 then b' ⟨j.1, hj⟩ else s ⟨j, not_lt.mp hj⟩ := by
      intro s; ext j
      by_cases h1 : j.1 < m.1
      · have h2 : j.1 < m.1 + 1 := by omega
        simp only [eX, Equiv.coe_fn_mk, b', dif_pos h1, dif_pos h2]
      · by_cases h2 : j.1 = m.1
        · have h3 : j.1 < m.1 + 1 := by omega
          simp only [eX, Equiv.coe_fn_mk, b', dif_neg h1, dif_pos h2, dif_pos h3]
        · have h3 : ¬ j.1 < m.1 + 1 := by omega
          simp only [eX, Equiv.coe_fn_mk, dif_neg h1, dif_neg h2, dif_neg h3]
    simp_rw [hcongr]
    rw [htail, mul_one]
  simp_rw [hsum_s, ← Finset.mul_sum, mul_div_assoc]
  rfl

/-- Full true-prefix sequential hybrid inequality:
`TV(seqLaw p, seqLaw q) ≤ ∑ m, ∑ b, seqMarg q m b * TV(bit (p m b), bit (q m b))`.
(Symmetrically also bounded using `seqMarg p` by swapping `p` and `q`.) -/
theorem seqLaw_true_prefix_hybrid {n : ℕ}
    (p q : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ)
    (hp0 : ∀ k b, 0 ≤ p k b) (hp1 : ∀ k b, p k b ≤ 1)
    (hq0 : ∀ k b, 0 ≤ q k b) (hq1 : ∀ k b, q k b ≤ 1) :
    tv (seqLaw p) (seqLaw q) ≤
      ∑ m : Fin n, ∑ b : Fin m.1 → Bool,
        seqMarg p m.1 m.2.le b * tv (bit (p m b)) (bit (q m b)) := by
  -- Run the hybrid from `q` (step 0) to `p` (step n) so `seqMarg p` appears!
  let H : ℕ → ∀ k : Fin n, (Fin k.1 → Bool) → ℝ := fun t k b =>
    if k.1 < t then p k b else q k b
  have hH0 : seqLaw (H 0) = seqLaw q := by ext x; simp [seqLaw, H]
  have hHn : seqLaw (H n) = seqLaw p := by ext x; simp [seqLaw, H, Fin.is_lt]
  have hsymm : tv (seqLaw p) (seqLaw q) = tv (seqLaw (H 0)) (seqLaw (H n)) := by
    rw [hH0, hHn]
    unfold tv
    congr 1; apply sum_congr rfl; intro x _; exact abs_sub_comm _ _
  rw [hsymm]
  have hhyb := tv_hybrid (fun t => seqLaw (H t))
    (fun t => if ht : t < n then
      2 * ∑ b : Fin t → Bool,
        seqMarg p t ht.le b * tv (bit (p ⟨t, ht⟩ b)) (bit (q ⟨t, ht⟩ b))
      else 0) n (fun t ht => by
        dsimp only
        rw [dif_pos ht]
        have h1 := seqLaw_hybrid_step q p hq0 hq1 hp0 hp1 ⟨t, ht⟩
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        refine h1.trans_eq ?_
        apply sum_congr rfl; intro b _
        congr 1
        unfold tv; congr 1; apply sum_congr rfl; intro x _; exact abs_sub_comm _ _)
  refine hhyb.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun t => if ht : t < n then
      2 * ∑ b : Fin t → Bool,
        seqMarg p t ht.le b * tv (bit (p ⟨t, ht⟩ b)) (bit (q ⟨t, ht⟩ b))
      else 0) n]
  simp only [Fin.is_lt, ↓reduceDIte, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- SM Sec. VII.C finite-precision clipped-transition theorem:
If every joint prefix-next probability `(p(b, false), p(b, true))` is approximated
to absolute error `≤ ξ`, clipped to `[0, ∞)` and normalized, then the resulting
sequential law lies within TV `n · 2^n · ξ` of the exact law.
In particular, `ξ = ε / (32 n 2^n)` yields TV error `≤ ε / 32 ≤ ε / 16`. -/
theorem finite_precision_clipped_hybrid {n : ℕ}
    (p q : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ)
    (u0 u1 : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ)
    (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hp0 : ∀ k b, 0 ≤ p k b) (hp1 : ∀ k b, p k b ≤ 1)
    (hq0 : ∀ k b, 0 ≤ q k b) (hq1 : ∀ k b, q k b ≤ 1)
    (hu0 : ∀ k b, |seqMarg p k.1 k.2.le b * p k b - u0 k b| ≤ ξ)
    (hu1 : ∀ k b, |seqMarg p k.1 k.2.le b * (1 - p k b) - u1 k b| ≤ ξ)
    (hq_norm : ∀ k b, (max 0 (u0 k b) + max 0 (u1 k b)) * q k b = max 0 (u0 k b)) :
    tv (seqLaw p) (seqLaw q) ≤ (n : ℝ) * (2 : ℝ) ^ n * ξ := by
  refine (seqLaw_true_prefix_hybrid p q hp0 hp1 hq0 hq1).trans ?_
  have hstep : ∀ m : Fin n,
      (∑ b : Fin m.1 → Bool,
        seqMarg p m.1 m.2.le b * tv (bit (p m b)) (bit (q m b))) ≤ (2 : ℝ) ^ n * ξ := by
    intro m
    have hpt : ∀ b : Fin m.1 → Bool,
        seqMarg p m.1 m.2.le b * tv (bit (p m b)) (bit (q m b)) ≤ ξ := by
      intro b
      set M := seqMarg p m.1 m.2.le b
      have hM : 0 ≤ M := Finset.prod_nonneg fun j _ => bit_nonneg (hp0 _ _) (hp1 _ _) _
      have ha : 0 ≤ M * p m b := mul_nonneg hM (hp0 m b)
      have hb : 0 ≤ M * (1 - p m b) := mul_nonneg hM (sub_nonneg.mpr (hp1 m b))
      have hsum : M * p m b + M * (1 - p m b) = M := by ring
      have hp_eq : (M * p m b + M * (1 - p m b)) * p m b = M * p m b := by rw [hsum]
      have htr := transition_precision ha hb (hu0 m b) (hu1 m b) hp_eq (hq_norm m b)
        (hq0 m b) (hq1 m b)
      rwa [hsum] at htr
    calc (∑ b : Fin m.1 → Bool,
            seqMarg p m.1 m.2.le b * tv (bit (p m b)) (bit (q m b)))
        ≤ ∑ _b : Fin m.1 → Bool, ξ := sum_le_sum fun b _ => hpt b
      _ = (2 : ℝ) ^ m.1 * ξ := by
          simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ (2 : ℝ) ^ n * ξ := by
          apply mul_le_mul_of_nonneg_right _ hξ
          exact pow_le_pow_right₀ (by norm_num) m.2.le
  calc (∑ m : Fin n, ∑ b : Fin m.1 → Bool,
          seqMarg p m.1 m.2.le b * tv (bit (p m b)) (bit (q m b)))
      ≤ ∑ _m : Fin n, (2 : ℝ) ^ n * ξ := sum_le_sum fun m _ => hstep m
    _ = (n : ℝ) * (2 : ℝ) ^ n * ξ := by
        simp [Finset.sum_const, Fintype.card_fin, mul_assoc]

theorem finite_precision_budget {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    let ξ := ε / (32 * (n : ℝ) * (2 : ℝ) ^ n)
    0 < ξ ∧ (n : ℝ) * (2 : ℝ) ^ n * ξ ≤ ε / 16 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨by positivity, ?_⟩
  have hne : (n : ℝ) * (2 : ℝ) ^ n ≠ 0 := by positivity
  have heq : (n : ℝ) * (2 : ℝ) ^ n * (ε / (32 * (n : ℝ) * (2 : ℝ) ^ n)) = ε / 32 := by
    field_simp [hne]; ring
  rw [heq]; linarith

/-! ### 2. Complex dyadic rounding, product telescoping, and bit complexity (SM Sec. VII.C) -/

/-- Round a real number down to a dyadic rational with `B` fractional bits. -/
def dyadicRound (B : ℕ) (x : ℝ) : ℝ :=
  (⌊x * (2 : ℝ) ^ B⌋ : ℝ) / (2 : ℝ) ^ B

/-- Componentwise dyadic rounding of a complex number to `B` fractional bits. -/
def complexRound (B : ℕ) (z : ℂ) : ℂ :=
  ⟨dyadicRound B z.re, dyadicRound B z.im⟩

theorem dyadicRound_err (B : ℕ) (x : ℝ) :
    |x - dyadicRound B x| ≤ (2 : ℝ)⁻¹ ^ B := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hlo : (⌊x * (2 : ℝ) ^ B⌋ : ℝ) ≤ x * (2 : ℝ) ^ B := Int.floor_le _
  have hhi : x * (2 : ℝ) ^ B < (⌊x * (2 : ℝ) ^ B⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hsub : 0 ≤ x - dyadicRound B x := by
    unfold dyadicRound
    rw [sub_nonneg, div_le_iff₀ h2]; exact hlo
  rw [abs_of_nonneg hsub, inv_pow]
  unfold dyadicRound
  rw [sub_div' h2.ne', div_le_iff₀ h2, inv_mul_cancel₀ h2.ne']
  linarith

theorem complexRound_err (B : ℕ) (z : ℂ) :
    ‖z - complexRound B z‖ ≤ 2 * (2 : ℝ)⁻¹ ^ B := by
  have hre := dyadicRound_err B z.re
  have him := dyadicRound_err B z.im
  have hsq : ‖z - complexRound B z‖ ^ 2 ≤ (2 * (2 : ℝ)⁻¹ ^ B) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr : (z - complexRound B z).re = z.re - dyadicRound B z.re := rfl
    have hi : (z - complexRound B z).im = z.im - dyadicRound B z.im := rfl
    rw [hr, hi, ← sq, ← sq]
    have h1 : (z.re - dyadicRound B z.re) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : (z.im - dyadicRound B z.im) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ B)]
  nlinarith [norm_nonneg (z - complexRound B z), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) B]

/-- Complex product telescoping inequality: if `‖a j‖ ≤ M`, `‖b j‖ ≤ M`, and
`‖a j - b j‖ ≤ δ` for `j : Fin m`, then `‖∏ a - ∏ b‖ ≤ m · M^(m-1) · δ`. -/
theorem complex_prod_telescope {m : ℕ} (a b : Fin m → ℂ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j‖ ≤ M) (hb : ∀ j, ‖b j‖ ≤ M) (hd : ∀ j, ‖a j - b j‖ ≤ δ) :
    ‖(∏ j : Fin m, a j) - (∏ j : Fin m, b j)‖ ≤ (m : ℝ) * M ^ (m - 1) * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    let pa := ∏ j : Fin m, a j.castSucc
    let pb := ∏ j : Fin m, b j.castSucc
    have hid : pa * a (Fin.last m) - pb * b (Fin.last m) =
        (pa - pb) * a (Fin.last m) + pb * (a (Fin.last m) - b (Fin.last m)) := by ring
    rw [hid]
    have hpb : ‖pb‖ ≤ M ^ m := by
      calc ‖pb‖ = ∏ j : Fin m, ‖b j.castSucc‖ := norm_prod _ _
        _ ≤ ∏ _j : Fin m, M := Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hb _)
        _ = M ^ m := by simp
    have hih := ih (fun j => a j.castSucc) (fun j => b j.castSucc)
      (fun j => ha _) (fun j => hb _) (fun j => hd _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖pa - pb‖ * ‖a (Fin.last m)‖ ≤ ((m : ℝ) * M ^ (m - 1) * δ) * M :=
      mul_le_mul hih (ha (Fin.last m)) (norm_nonneg _) (by positivity)
    have h2 : ‖pb‖ * ‖a (Fin.last m) - b (Fin.last m)‖ ≤ M ^ m * δ :=
      mul_le_mul hpb (hd (Fin.last m)) (norm_nonneg _) (by positivity)
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_mul, Nat.cast_one] at h1 h2 ⊢
      linarith
    | succ k =>
      have hpow : M ^ k * M = M ^ (k + 1) := by rw [pow_succ]
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      have h1' : ‖pa - pb‖ * ‖a (Fin.last (k + 1))‖ ≤ ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * δ := by
        calc ‖pa - pb‖ * ‖a (Fin.last (k + 1))‖
            ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * δ * M := h1
          _ = ((k + 1 : ℕ) : ℝ) * (M ^ k * M) * δ := by ring
          _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * δ := by rw [hpow]
      push_cast at h1' ⊢
      linarith

/-- Contraction rounding theorem (SM Sec. VII.C):
Summing `T` complex products of `m` unit-bounded entries (`‖a t j‖ ≤ 1`),
rounding every entry to `B` fractional bits with
`2^B ≥ max 2 (2 * T * m * 2^m / ξ)` yields real-part contraction error `≤ ξ`. -/
theorem contraction_rounding_error {T m B : ℕ} (a : Fin T → Fin m → ℂ) {ξ : ℝ}
    (hξ : 0 < ξ) (ha : ∀ t j, ‖a t j‖ ≤ 1) (hB1 : 1 ≤ B)
    (hB : (2 * (T : ℝ) * (m : ℝ) * (2 : ℝ) ^ m) / ξ ≤ (2 : ℝ) ^ B) :
    |((∑ t : Fin T, ∏ j : Fin m, a t j) -
      (∑ t : Fin T, ∏ j : Fin m, complexRound B (a t j))).re| ≤ ξ := by
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hround_bnd : ∀ t j, ‖complexRound B (a t j)‖ ≤ 2 := by
    intro t j
    have h1 := complexRound_err B (a t j)
    have hinv : (2 : ℝ)⁻¹ ^ B ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hB1
    have htri : ‖complexRound B (a t j)‖ ≤ ‖a t j‖ + ‖a t j - complexRound B (a t j)‖ := by
      have h := norm_sub_le (a t j) (a t j - complexRound B (a t j))
      simpa using h
    linarith [ha t j]
  have hterm : ∀ t : Fin T,
      ‖(∏ j : Fin m, a t j) - (∏ j : Fin m, complexRound B (a t j))‖ ≤
        (m : ℝ) * (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ)⁻¹ ^ B) := fun t =>
    complex_prod_telescope (a t) (fun j => complexRound B (a t j))
      (by norm_num) (by positivity)
      (fun j => (ha t j).trans (by norm_num))
      (fun j => hround_bnd t j)
      (fun j => complexRound_err B (a t j))
  calc |((∑ t : Fin T, ∏ j : Fin m, a t j) -
          (∑ t : Fin T, ∏ j : Fin m, complexRound B (a t j))).re|
      ≤ ‖(∑ t : Fin T, ∏ j : Fin m, a t j) -
          (∑ t : Fin T, ∏ j : Fin m, complexRound B (a t j))‖ := Complex.abs_re_le_norm _
    _ = ‖∑ t : Fin T, ((∏ j : Fin m, a t j) - (∏ j : Fin m, complexRound B (a t j)))‖ := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ t : Fin T, ‖(∏ j : Fin m, a t j) - (∏ j : Fin m, complexRound B (a t j))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _t : Fin T, (m : ℝ) * (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ)⁻¹ ^ B) :=
        sum_le_sum fun t _ => hterm t
    _ = (T : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ)⁻¹ ^ B)) := by
        simp [Finset.sum_const, Fintype.card_fin]
    _ ≤ ξ := by
        have hpow_le : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
        have h1 : (T : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ)⁻¹ ^ B)) ≤
            (2 * (T : ℝ) * (m : ℝ) * (2 : ℝ) ^ m) / (2 : ℝ) ^ B := by
          rw [inv_pow, div_eq_mul_inv]
          have hnn : 0 ≤ (T : ℝ) * (m : ℝ) * 2 * ((2 : ℝ) ^ B)⁻¹ := by positivity
          have := mul_le_mul_of_nonneg_left hpow_le hnn
          linarith
        refine h1.trans ?_
        rw [div_le_iff₀ h2B]
        rw [div_le_iff₀ hξ] at hB
        linarith

/-- Explicit bit-length bound for complex dyadic contraction (SM Sec. VII.C):
Every rounded entry is `(intRe + i * intIm) / 2^B` with `|intRe|, |intIm| ≤ 2^B + 1`;
hence a product of `m` rounded entries has common denominator `2^(m * B)`,
and any partial sum of `≤ T` terms has numerator magnitude `≤ T · 2^m · (2^B + 1)^m`. -/
theorem contraction_dyadic_magnitude {T m B : ℕ} (a : Fin T → Fin m → ℂ)
    (ha : ∀ t j, ‖a t j‖ ≤ 1) :
    ‖((2 : ℝ) ^ (m * B) : ℂ) * (∑ t : Fin T, ∏ j : Fin m, complexRound B (a t j))‖ ≤
      (T : ℝ) * (2 * ((2 : ℝ) ^ B + 1)) ^ m := by
  have h1 : ∀ t j, ‖((2 : ℝ) ^ B : ℂ) * complexRound B (a t j)‖ ≤ 2 * ((2 : ℝ) ^ B + 1) := by
    intro t j
    have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have hre_bnd : |dyadicRound B (a t j).re| ≤ 1 + (2 : ℝ)⁻¹ ^ B := by
      have htri := abs_sub_abs_le_abs_sub (dyadicRound B (a t j).re) (a t j).re
      have ha_re : |(a t j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (ha t j)
      have herr := dyadicRound_err B (a t j).re
      rw [abs_sub_comm] at herr
      linarith
    have him_bnd : |dyadicRound B (a t j).im| ≤ 1 + (2 : ℝ)⁻¹ ^ B := by
      have htri := abs_sub_abs_le_abs_sub (dyadicRound B (a t j).im) (a t j).im
      have ha_im : |(a t j).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (ha t j)
      have herr := dyadicRound_err B (a t j).im
      rw [abs_sub_comm] at herr
      linarith
    have hnorm : ‖complexRound B (a t j)‖ ≤ 2 * (1 + (2 : ℝ)⁻¹ ^ B) := by
      have hsq : ‖complexRound B (a t j)‖ ^ 2 ≤ (2 * (1 + (2 : ℝ)⁻¹ ^ B)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change dyadicRound B (a t j).re * dyadicRound B (a t j).re +
          dyadicRound B (a t j).im * dyadicRound B (a t j).im ≤ _
        rw [← sq, ← sq]
        have hr2 : dyadicRound B (a t j).re ^ 2 ≤ (1 + (2 : ℝ)⁻¹ ^ B) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_bnd 2
        have hi2 : dyadicRound B (a t j).im ^ 2 ≤ (1 + (2 : ℝ)⁻¹ ^ B) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_bnd 2
        nlinarith [sq_nonneg (1 + (2 : ℝ)⁻¹ ^ B)]
      nlinarith [norm_nonneg (complexRound B (a t j)), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) B]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc (2 : ℝ) ^ B * ‖complexRound B (a t j)‖
        ≤ (2 : ℝ) ^ B * (2 * (1 + (2 : ℝ)⁻¹ ^ B)) := mul_le_mul_of_nonneg_left hnorm h2B.le
      _ = 2 * ((2 : ℝ) ^ B + 1) := by
          rw [inv_pow]; field_simp [h2B.ne']
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t : Fin T, ‖((2 : ℝ) ^ (m * B) : ℂ) * ∏ j : Fin m, complexRound B (a t j)‖
      ≤ ∑ _t : Fin T, (2 * ((2 : ℝ) ^ B + 1)) ^ m := by
        apply sum_le_sum; intro t _
        have hpow : (((2 : ℂ) ^ (m * B))) = ∏ _j : Fin m, (2 : ℂ) ^ B := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
        rw [show ((2 : ℝ) ^ (m * B) : ℂ) = (2 : ℂ) ^ (m * B) by push_cast; rfl,
          hpow, ← Finset.prod_mul_distrib, norm_prod]
        calc ∏ j : Fin m, ‖((2 : ℝ) ^ B : ℂ) * complexRound B (a t j)‖
            ≤ ∏ _j : Fin m, (2 * ((2 : ℝ) ^ B + 1)) :=
              Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => h1 t j)
          _ = (2 * ((2 : ℝ) ^ B + 1)) ^ m := by simp
    _ = (T : ℝ) * (2 * ((2 : ℝ) ^ B + 1)) ^ m := by
        simp [Finset.sum_const, Fintype.card_fin]

/-! ### 3. Dyadic sampling draws and ternary weight down-rounding (SM Sec. VII.C & VIII.A) -/

/-- Rounding `n` independent Bernoulli probabilities each by at most `δ` changes
the product distribution in TV by at most `n · δ` (SM Sec. VII.C). -/
theorem dyadic_draw_coupling_prod {n : ℕ} (p q : Fin n → ℝ) {δ : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (herr : ∀ i, |p i - q i| ≤ δ) :
    tv (fun x : Fin n → Bool => ∏ i : Fin n, bit (p i) (x i))
       (fun x : Fin n → Bool => ∏ i : Fin n, bit (q i) (x i)) ≤ (n : ℝ) * δ := by
  let P : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ := fun k _ => p k
  let Q : ∀ k : Fin n, (Fin k.1 → Bool) → ℝ := fun k _ => q k
  have h1 := seqLaw_true_prefix_hybrid P Q (fun k _ => hp0 k) (fun k _ => hp1 k)
    (fun k _ => hq0 k) (fun k _ => hq1 k)
  change tv (fun x : Fin n → Bool => ∏ i : Fin n, bit (p i) (x i))
       (fun x : Fin n → Bool => ∏ i : Fin n, bit (q i) (x i)) ≤ _ at h1
  refine h1.trans ?_
  calc (∑ m : Fin n, ∑ b : Fin m.1 → Bool,
          seqMarg P m.1 m.2.le b * tv (bit (p m)) (bit (q m)))
      = ∑ m : Fin n, (∑ b : Fin m.1 → Bool, seqMarg P m.1 m.2.le b) * tv (bit (p m)) (bit (q m)) := by
        apply sum_congr rfl; intro m _; rw [← Finset.sum_mul]
    _ = ∑ m : Fin n, tv (bit (p m)) (bit (q m)) := by
        apply sum_congr rfl; intro m _
        have hsum1 : ∑ b : Fin m.1 → Bool, seqMarg P m.1 m.2.le b = 1 := by
          unfold seqMarg
          change ∑ b : Fin m.1 → Bool, ∏ j : Fin m.1, bit (p ⟨j.1, lt_trans j.2 m.2⟩) (b j) = 1
          rw [(Fintype.prod_sum (fun (j : Fin m.1) (b0 : Bool) =>
            bit (p ⟨j.1, lt_trans j.2 m.2⟩) b0)).symm]
          simp_rw [bit_sum_one, Finset.prod_const_one]
        rw [hsum1, one_mul]
    _ ≤ ∑ _m : Fin n, δ := by
        apply sum_le_sum; intro m _
        rw [tv_bit, show (2 * p m - 1) - (2 * q m - 1) = 2 * (p m - q m) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact herr m
    _ = (n : ℝ) * δ := by simp [Finset.sum_const, Fintype.card_fin]

/-- Ternary weight down-rounding (SM Sec. VIII.A):
Given weights `w₀ = λ₊ - λ₋`, `w₁ = λ₋`, `w₂ = 1 - λ₊` (nonneg summing to `1`)
and grid spacing `δ > 0`, rounding `w₀` and `w₁` down to multiples of `δ` and
assigning `1 - w̃₀ - w̃₁` to the third branch avoids division by `γ_eff`, gives a valid
ternary distribution, and incurs TV error at most `2δ` per site. -/
theorem ternary_weight_down_round {hi lo δ : ℝ}
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1) (hδ : 0 < δ) :
    let w : Fin 3 → ℝ := ![hi - lo, lo, 1 - hi]
    let w0 := δ * (⌊(hi - lo) / δ⌋ : ℝ)
    let w1 := δ * (⌊lo / δ⌋ : ℝ)
    let w' : Fin 3 → ℝ := ![w0, w1, 1 - w0 - w1]
    (∀ k : Fin 3, 0 ≤ w' k) ∧ (∑ k : Fin 3, w' k = 1) ∧ tv w w' ≤ 2 * δ := by
  intro w w0 w1 w'
  have h0_nn : 0 ≤ w0 := by
    dsimp only [w0]
    have hfl : (0 : ℤ) ≤ ⌊(hi - lo) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hδ.le)
    exact mul_nonneg hδ.le (Int.cast_nonneg.mpr hfl)
  have h1_nn : 0 ≤ w1 := by
    dsimp only [w1]
    have hfl : (0 : ℤ) ≤ ⌊lo / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hlo hδ.le)
    exact mul_nonneg hδ.le (Int.cast_nonneg.mpr hfl)
  have h0_le : w0 ≤ hi - lo := by
    dsimp only [w0]
    have hfl := Int.floor_le ((hi - lo) / δ)
    have := mul_le_mul_of_nonneg_left hfl hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have h1_le : w1 ≤ lo := by
    dsimp only [w1]
    have hfl := Int.floor_le (lo / δ)
    have := mul_le_mul_of_nonneg_left hfl hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have h0_gt : hi - lo - δ < w0 := by
    dsimp only [w0]
    have hfl := Int.lt_floor_add_one ((hi - lo) / δ)
    have := mul_lt_mul_of_pos_left hfl hδ
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    linarith
  have h1_gt : lo - δ < w1 := by
    dsimp only [w1]
    have hfl := Int.lt_floor_add_one (lo / δ)
    have := mul_lt_mul_of_pos_left hfl hδ
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    linarith
  refine ⟨fun k => by fin_cases k <;> simp [w'] <;> linarith,
    by simp [w', Fin.sum_univ_three], ?_⟩
  unfold tv
  rw [Fin.sum_univ_three]
  simp only [w, w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
  rw [abs_of_nonneg (by linarith : 0 ≤ hi - lo - w0),
    abs_of_nonneg (by linarith : 0 ≤ lo - w1),
    abs_of_nonpos (by linarith : 1 - hi - (1 - w0 - w1) ≤ 0)]
  linarith

/-- Total finite-precision error budget (SM Sec. VII.C & VIII.A):
ideal strip error `≤ ε/2`, clipped transition error `≤ ε/16`,
three dyadic draw stages `≤ 3ε/16`, and POVM/ternary error `≤ ε/8` sum to `≤ 7ε/8 < ε`. -/
theorem total_error_budget {ε e_strip e_clip e_draws e_povm : ℝ} (hε : 0 < ε)
    (hs : e_strip ≤ ε / 2) (hc : e_clip ≤ ε / 16)
    (hd : e_draws ≤ 3 * ε / 16) (hp : e_povm ≤ ε / 8) :
    e_strip + e_clip + e_draws + e_povm < ε := by
  linarith

/-! ### 4. Strip backward-cone height and doubled vertical cut width (SM Sec. VII.C) -/

/-- Backward lightcone row support of a `(w + 1)`-row window `[r - w, r]` under a
depth-`d` nearest-neighbor 2D circuit has at most `w + 1 + 2d` rows. -/
theorem strip_cone_row_count (L r w d : ℕ) :
    (Finset.univ.filter fun row : Fin L =>
      r ≤ row.1 + w + d ∧ row.1 ≤ r + d).card ≤ w + 1 + 2 * d := by
  let lo := r - (w + d)
  have hinj : (Finset.univ.filter fun row : Fin L =>
      r ≤ row.1 + w + d ∧ row.1 ≤ r + d).card ≤ (Finset.Icc lo (r + d)).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun row hrow => ?_) (fun a _ b _ h => Fin.ext h)
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hrow
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hrow.2⟩)
  refine hinj.trans ?_
  rw [Nat.card_Icc]
  omega

/-- Doubled-circuit vertical cut width across the past cone of a `(w + 1)`-row strip:
each row carries `2d` time-ordered doubled-circuit horizontal legs across a column cut
plus `2` column-internal legs, totaling at most `2 * (d + 1) * (w + 1 + 2d)` indices. -/
theorem strip_vertical_cut_width (L r w d : ℕ) :
    2 * (d + 1) * (Finset.univ.filter fun row : Fin L =>
      r ≤ row.1 + w + d ∧ row.1 ≤ r + d).card ≤
    2 * (d + 1) * (w + 1 + 2 * d) :=
  Nat.mul_le_mul_left _ (strip_cone_row_count L r w d)

end
end FinalLayer.Repaired
