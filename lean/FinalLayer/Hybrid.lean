import FinalLayer.Channels

/-! True-prefix changes, marginalization and stable transitions. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

def PrefixChange {X : Type*} [Fintype X] (p q : X → ℝ) (e : ℝ) : Prop :=
  (p = q ∧ e = 0) ∨
  ∃ (l : ℕ) (μ a b : Fin l → ℝ) (K : Fin l → Bool → X → ℝ),
    (∀ z, 0 ≤ μ z) ∧ (∀ z, Stochastic (K z)) ∧
    p = push μ (fun z => push (bit (a z)) (K z)) ∧
    q = push μ (fun z => push (bit (b z)) (K z)) ∧
    e = ∑ z, μ z * |(2*a z - 1) - (2*b z - 1)|

theorem prefix_change {X : Type*} [Fintype X] {p q : X → ℝ} {e : ℝ}
    (H : PrefixChange p q e) : tv p q ≤ e/2 := by
  rcases H with ⟨rfl, rfl⟩ | ⟨l, μ, a, b, K, hμ, hK, rfl, rfl, rfl⟩
  · simp [tv]
  apply (tv_mix hμ _ _).trans
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro z _
  rw [← div_eq_mul_inv, mul_div_assoc, ← tv_bit]
  exact mul_le_mul_of_nonneg_left (tv_push _ _ (hK z)) (hμ z)

theorem averaged_hybrid {S : Type*} [Fintype S] {X : S → Type*}
    [∀ s, Fintype (X s)] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (n : ℕ) (P : ∀ s, ℕ → X s → ℝ) (e : ℕ → S → ℝ)
    (H : ∀ s, ∀ i < n, PrefixChange (P s i) (P s (i+1)) (e i s)) :
    (∑ s, μ s * tv (P s 0) (P s n)) ≤
      (∑ i ∈ range n, ∑ s, μ s * e i s) / 2 := by
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro s _
  rw [← mul_sum, ← div_eq_mul_inv, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ s)
  exact tv_hybrid (P s) (fun i => e i s) n (fun i hi => prefix_change (H s i hi))

theorem filled_hybrid {S Y : Type*} [Fintype S] [Fintype Y] {X : S → Type*}
    [∀ s, Fintype (X s)] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (n : ℕ) (P : ∀ s, ℕ → X s → ℝ) (e : ℕ → S → ℝ)
    (H : ∀ s, ∀ i < n, PrefixChange (P s i) (P s (i+1)) (e i s))
    (K : ∀ s, X s → Y → ℝ) (hK : ∀ s, Stochastic (K s)) :
    tv (push μ (fun s => push (P s 0) (K s))) (push μ (fun s => push (P s n) (K s))) ≤
      (∑ i ∈ range n, ∑ s, μ s * e i s) / 2 :=
  (tv_readout hμ (fun s => P s 0) (fun s => P s n) K hK).trans
    (averaged_hybrid hμ n P e H)

theorem signed_marginal {Z : Type*} [Fintype Z] (a b : Z → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) (u : ℝ) :
    ((∑ z, a z) + (∑ z, b z)) *
      |((∑ z, a z) - (∑ z, b z)) / ((∑ z, a z) + (∑ z, b z)) - u| ≤
    ∑ z, (a z+b z) * |(a z-b z)/(a z+b z) - u| := by
  have hid : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x+y)*|(x-y)/(x+y) - u| = |x-y - (x+y)*u| := by
    intro x y hx hy
    rcases (add_nonneg hx hy).eq_or_lt with h | h
    · rw [show x = 0 by linarith, show y = 0 by linarith]
      simp
    rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, mul_sub, mul_div_cancel₀ _ h.ne']
  rw [hid _ _ (sum_nonneg fun z _ => ha z) (sum_nonneg fun z _ => hb z)]
  simp_rw [fun z => hid _ _ (ha z) (hb z)]
  rw [← sum_sub_distrib, ← sum_add_distrib, sum_mul, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem clip_error {x y ξ : ℝ} (hx : 0 ≤ x) (hy : |x-y| ≤ ξ) :
    |x - max 0 y| ≤ ξ := by
  rcases le_total 0 y with h | h
  · rwa [max_eq_right h]
  rw [max_eq_left h, sub_zero, abs_of_nonneg hx]
  exact (show x ≤ x-y by linarith).trans ((le_abs_self _).trans hy)

/-- The clipped law may use any q in [0,1] when its total mass vanishes. -/
theorem transition_precision {a b u v p q ξ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : |a-u| ≤ ξ) (hv : |b-v| ≤ ξ)
    (hp : (a+b)*p = a) (hq : (max 0 u + max 0 v)*q = max 0 u)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (a+b) * tv (bit p) (bit q) ≤ ξ := by
  have hid : (a+b)*(p-q) = (1-q)*(a-max 0 u) - q*(b-max 0 v) := by linarith
  have htv : tv (bit p) (bit q) = |p-q| := by
    rw [tv_bit, show (2*p-1)-(2*q-1) = 2*(p-q) by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have hm := add_nonneg ha hb
  rw [htv, ← abs_of_nonneg hm, ← abs_mul, hid]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq1), abs_of_nonneg hq0]
  have h₁ := mul_le_mul_of_nonneg_left (clip_error ha hu) (sub_nonneg.mpr hq1)
  have h₂ := mul_le_mul_of_nonneg_left (clip_error hb hv) hq0
  linarith

end
end FinalLayer
