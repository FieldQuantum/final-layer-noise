import FinalLayer.SwapLabels

/-! A deterministic four-layer charging bound. The list may include edges crossing the chosen region. Only internal edges must be visited and have degree bounded by four. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def active (g : ℕ) (e : ℕ → Edge) (S : ℕ → Finset Point) :=
  (range g).filter fun t => ¬((e t).1 ∈ S t ↔ (e t).2 ∈ S t)

def incident (E : Finset Edge) (x : Point) := E.filter fun p => p.1 = x ∨ p.2 = x

structure Sweep (E : Finset Edge) (g : ℕ) (e : ℕ → Edge) (S : ℕ → Finset Point) : Prop where
  visits : ∀ p ∈ E, ∃ t < g, e t = p
  degree : ∀ x, (incident E x).card ≤ 4
  updates : ∀ t < g, ∀ x, ¬(x ∈ S t ↔ x ∈ S (t+1)) →
    t ∈ active g e S ∧ (x = (e t).1 ∨ x = (e t).2)

variable {E : Finset Edge} {g : ℕ} {e : ℕ → Edge} {S : ℕ → Finset Point}

theorem untouched (h : Sweep E g e S) (x : Point)
    (hx : ∀ t ∈ active g e S, x ≠ (e t).1 ∧ x ≠ (e t).2)
    (k : ℕ) (hk : k ≤ g) : x ∈ S k ↔ x ∈ S 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Iff.trans _ (ih (by omega))
    symm
    by_contra hn
    obtain ⟨ht,ht'⟩ := h.updates k hk x hn
    exact ht'.elim (hx k ht).1 (hx k ht).2

theorem charge (h : Sweep E g e S) :
    (badEdges E (S 0)).card ≤ 8*(active g e S).card := by
  let H := fun t => incident E (e t).1 ∪ incident E (e t).2
  have hs : badEdges E (S 0) ⊆ (active g e S).biUnion H := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨t,ht,hp'⟩ := h.visits p hp
    by_contra hmiss
    have hx (x : Point) (he : p.1 = x ∨ p.2 = x) :
        ∀ s ∈ active g e S, x ≠ (e s).1 ∧ x ≠ (e s).2 := by
      intro s hs
      constructor
      · intro eq
        subst x
        exact hmiss (mem_biUnion.mpr ⟨s,hs,mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)⟩)
      · intro eq
        subst x
        exact hmiss (mem_biUnion.mpr ⟨s,hs,mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)⟩)
    have h₁ := hx p.1 (Or.inl rfl)
    have h₂ := hx p.2 (Or.inr rfl)
    have ht' : t ∈ active g e S := by
      refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
      rw [hp',untouched h _ h₁ t ht.le,untouched h _ h₂ t ht.le]
      exact hn
    exact (h₁ t ht').1 (congrArg Prod.fst hp'.symm)
  have hc : ∀ t ∈ active g e S, (H t).card ≤ 8 :=
    fun _ _ => (card_union_le _ _).trans (Nat.add_le_add (h.degree _) (h.degree _))
  apply (card_le_card hs).trans
  exact card_biUnion_le.trans ((sum_le_sum hc).trans (by simp [mul_comm]))

/-- A branch of an unlike-edge twirl is sampled with probability one
half and weighted by four fifths. -/
theorem sweep_penalty (h : Sweep E g e S) :
    (4/5:ℝ)^(active g e S).card ≤
      exp (-(log (5/4)/8)*(badEdges E (S 0)).card) := by
  have he : (4/5:ℝ) = exp (-log (5/4)) := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  have hh : ((badEdges E (S 0)).card:ℝ) ≤ 8*((active g e S).card:ℝ) := by exact_mod_cast charge h
  rw [he,← exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ)≤5/4))]

theorem charged_groups (k n : ℕ) (u d : ℕ → ℕ)
    (h : ∀ j < n, k ≤ 18*u j) (hc : ∀ j < n, u j ≤ 8*d j) :
    (4/5:ℝ)^(∑ j ∈ range n, d j) ≤ exp (-(log (5/4)/144)*n*k) := by
  have he : (4/5:ℝ) = exp (-log (5/4)) := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  have ht : ∀ j ∈ range n, k ≤ 144*d j := by
    intro j hj
    have h₁ := h j (mem_range.mp hj)
    have h₂ := hc j (mem_range.mp hj)
    omega
  have hs := sum_le_sum ht
  rw [sum_const,smul_eq_mul,card_range,← mul_sum] at hs
  have hh : (n:ℝ)*k ≤ 144*((∑ j ∈ range n, d j : ℕ):ℝ) := by exact_mod_cast hs
  rw [he,← exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ)≤5/4))]

end
end FinalLayer
