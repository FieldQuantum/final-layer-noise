import Paper.ArxivRevealOrder
import Paper.ReviewTensorlocalReveal
import Paper.SquareFarBias

/-!
# Methods (457–486) and SM S3 (390, 448–451), including null reveal outcomes

A positive old record need not have two positive refinements. The quotient
is used only after checking the chosen refinement. The mean bit shift permits
any assignment on null refinements, as in SM S2. The identity circuit shows
what would go wrong if the quotient were imposed on every refinement.
-/

set_option autoImplicit false
namespace Paper.ReleaseMethods
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CycleCircuit.Reveal Paper.Sampler
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {p : (V → Bool) → ℝ} {F : Finset V} {i j : V} {x : V → Bool}

/-- The posterior at a prescribed bit. Both the original record and its
refinement are represented by bit strings on the whole lattice. -/
def posterior (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (b : Bool) (fallback : ℝ) : ℝ :=
  let y := Function.update x j b
  if marginalOn p (insert j F) y = 0 then fallback
  else condBitOn p (insert j F) i y true

/-- The domain of the quotient is exactly the set of positive refinements.
Even when the refinement is null the weighted identity holds for any value
assigned to the posterior. -/
theorem branch (hp : ∀ y, 0 ≤ p y) (hj : j ∉ F) (hm : 0 < marginalOn p F x)
    (i : V) (b : Bool) :
    let y := Function.update x j b
    let q := condBitOn p F j x b
    let r := condBitOn p F i x true
    let c := bitCovariance p F i j x
    let s : ℝ := if b then 1 else -1
    (0 < q ↔ 0 < marginalOn p (insert j F) y) ∧
    (0 < q → condBitOn p (insert j F) i y true - r = s * c / q) ∧
    (q = 0 → c = 0 ∧ condBitOn p (insert j F) i y true = 1 / 2) ∧
    ∀ t : ℝ, q * (posterior p F i j x b t - r) = s * c := by
  intro y q r c s
  have hy : agreeOn F x y := BandChain.reads_update hj x b
  have hjb : y j = b := Function.update_self j b x
  have hmy : 0 < marginalOn p F y := (marginalOn_congr hy).symm ▸ hm
  have hq : marginalOn p F x * q = marginalOn p (insert j F) y := by
    rw [← marginalOn_mul_condBitOn hp, hjb, ← marginalOn_congr hy, ← condBitOn_congr hy]
  have hc : bitCovariance p F i j y = c := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    unfold c
    rw [← covariance_bit, ← covariance_bit, ← condCovOn_congr hy]
  have hw : q * (condBitOn p (insert j F) i y true - r) = s * c := by
    have h := (Methods.signed_bit hp F i j y hmy).1
    rw [hjb, ← condBitOn_congr hy, ← condBitOn_congr hy, hc] at h
    exact h
  refine ⟨by rw [← hq, mul_pos_iff_of_pos_left hm], ?_, ?_, ?_⟩
  · intro h
    exact (eq_div_iff h.ne').mpr ((mul_comm _ q).trans hw)
  · intro h
    have hn := hq.symm.trans (by rw [h, mul_zero])
    rw [h, zero_mul] at hw
    exact ⟨(mul_eq_zero.mp hw.symm).resolve_left (by unfold s; split <;> norm_num),
      by norm_num [condBitOn, bit, condFalseOn, hn]⟩
  · intro t
    unfold posterior
    by_cases h : marginalOn p (insert j F) y = 0
    · have hz := (mul_eq_zero.mp (hq.trans h)).resolve_left hm.ne'
      rw [hz, zero_mul] at hw ⊢
      exact hw
    · exact (if_neg h : (if marginalOn p (insert j F) y = 0 then t
        else condBitOn p (insert j F) i y true) = _).symm ▸ hw

/-- With positive probability of the actual full string, every reveal in
every fixed order has a positive denominator. -/
theorem observed (hp : ∀ y, 0 ≤ p y) (hj : j ∉ F) (hx : 0 < p x) (i : V) :
    let q := condBitOn p F j x (x j)
    0 < q ∧ condBitOn p (insert j F) i x true - condBitOn p F i x true =
      (if x j then 1 else -1) * bitCovariance p F i j x / q := by
  have hm (A : Finset V) : 0 < marginalOn p A x :=
    hx.trans_le (single_le_sum (f := p) (fun y _ => hp y)
      (mem_filter.mpr ⟨mem_univ x, show agreeOn A x x from fun _ _ => rfl⟩))
  have h := branch hp hj (hm F) i (x j)
  rw [Function.update_eq_self] at h
  have hq := h.1.mpr (hm _)
  exact ⟨hq,h.2.1 hq⟩

/-- Conditional on the old record, the two weighted contributions are
equal in absolute value even for a deterministic reveal. -/
theorem absolute (hp : ∀ y, 0 ≤ p y) (hj : j ∉ F) (hm : 0 < marginalOn p F x)
    (i : V) (t : Bool → ℝ) :
    (∑ b, condBitOn p F j x b * |posterior p F i j x b (t b) - condBitOn p F i x true|) =
      2 * |bitCovariance p F i j x| := by
  have h (b : Bool) : condBitOn p F j x b *
      |posterior p F i j x b (t b) - condBitOn p F i x true| = |bitCovariance p F i j x| := by
    rw [← abs_of_nonneg (condBitOn_nonneg hp F j x b), ← abs_mul,
      (branch hp hj hm i b).2.2.2 (t b)]
    cases b <;> simp
  rw [Fintype.sum_bool,h,h,two_mul]

/-- The actual mean shift in Methods (3) can be computed using these
posteriors, with independent choices for each null refinement. -/
theorem records {L : ℕ} {p : (Site L → Bool) → ℝ} {F : Finset (Site L)} {j : Site L}
    (hp : ∀ y, 0 ≤ p y) (hj : j ∉ F) (i : Site L) (t : (↥F → Bool) → Bool → ℝ) :
    delta p F i j = ∑ z ∈ univ.filter (fun z => 0 < marginalDist p F z),
      marginalDist p F z * ∑ b, condBitOn p F j (pad F z) b *
        |posterior p F i j (pad F z) b (t z b) - condBitOn p F i (pad F z) true| := by
  rw [(ArxivReveal.reveal_records hp F i j).2, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [absolute hp hj (mem_filter.mp hz).2, mul_left_comm]

/-- A physical counterexample to dividing on a null branch solely because
the old record is positive. All gates are the SU(4) identity, at any depth.
For any unread j, the all-zero record has mass one. The requested one has
mass zero. Lean's total division would return zero, while the sampler's
fair default changes the conditional probability by one half. -/
theorem identity_branch {L : ℕ} (σ : ℕ → Fin 4) (d : ℕ)
    {F : Finset (Site L)} {j : Site L} (hj : j ∉ F) (i : Site L) :
    let p := born σ L d 1
    let x := fun _ : Site L => false
    let y := Function.update x j true
    let q := condBitOn p F j x true
    let c := bitCovariance p F i j x
    let u := condBitOn p (insert j F) i y true - condBitOn p F i x true
    marginalOn p F x = 1 ∧ marginalOn p (insert j F) y = 0 ∧
      q = 0 ∧ c = 0 ∧ u = 1 / 2 ∧ u ≠ c / q := by
  intro p x y q c u
  have hs (A : Finset (Site L → Bool)) (hx : x ∈ A) : ∑ z ∈ A, p z = 1 := by
    unfold p
    simp_rw [SquareFar.Scheduled.identity_probability]
    rw [sum_ite_eq', if_pos hx]
  have he : agreeOn F x x := fun _ _ => rfl
  have hm : marginalOn p F x = 1 := hs _ (mem_filter.mpr ⟨mem_univ _, he⟩)
  have hz (k : Site L) : condBitOn p F k x true = 0 := by
    have hn : ∑ z ∈ univ.filter (fun z => agreeOn F x z ∧ z k = false), p z = 1 :=
      hs _ (mem_filter.mpr ⟨mem_univ _, he, rfl⟩)
    simp [condBitOn, bit, condFalseOn, hm, hn]
  have hq : q = 0 := hz j
  have hb := branch (born_nonneg σ L d 1) hj (hm.symm ▸ zero_lt_one : 0 < marginalOn p F x) i true
  have hnull : marginalOn p (insert j F) y = 0 := by
    have h := mt hb.1.mpr (not_lt.mpr hq.le)
    exact le_antisymm (not_lt.mp h) (marginalOn_nonneg (born_nonneg σ L d 1) _ _)
  obtain ⟨hc,hr⟩ := hb.2.2.1 hq
  have hu : u = 1 / 2 := by
    unfold u
    rw [hr, hz, sub_zero]
  exact ⟨hm,hnull,hq,hc,hu,by rw [hu,hq,div_zero]; norm_num⟩

end
end Paper.ReleaseMethods
