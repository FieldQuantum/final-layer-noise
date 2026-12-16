import FinalLayer.Crossings

/-! Uniform bounds on connected sets. Fixed numerical cutoffs make the
large-depth requirement on the joint estimate explicit. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def activity : ℝ := exp (-12)

theorem activity_pos : 0 < activity := exp_pos _

theorem activity_small : activity ≤ 1/4096 := by
  have he : (2:ℝ)^12 ≤ exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  rw [← exp_nat_mul] at he
  norm_num at he
  rw [activity,exp_neg,one_div]
  simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4096) he

theorem activity_tail {r k : ℕ} (hr : r ≤ k) : activity^k ≤ exp (-2*r) := by
  unfold activity
  rw [← exp_nat_mul,exp_le_exp]
  have h : (r:ℝ) ≤ k := by exact_mod_cast hr
  linarith

theorem sum_cover {I J : Type*} (A : Finset I) (B : Finset J) (f : I → ℝ)
    (q : I → J → Prop) [∀ y, DecidablePred (fun x => q x y)]
    (hf : ∀ x ∈ A, 0 ≤ f x) (h : ∀ x ∈ A, ∃ y ∈ B, q x y) :
    (∑ x ∈ A, f x) ≤ ∑ y ∈ B, ∑ x ∈ A with q x y, f x := by
  simp_rw [sum_filter]
  rw [sum_comm (s := B)]
  apply sum_le_sum
  intro x hx
  obtain ⟨y,hy,he⟩ := h x hx
  apply le_trans _ (single_le_sum (s := B) (f := fun y => if q x y then f x else 0)
    (fun i _ => by dsimp only; split <;> simp [hf x hx]) hy)
  simpa only [if_pos he] using (le_refl (f x))

theorem size_anchor_mass (D : Finset Point) (p : Point) (L : Finset (Finset Point))
    (s : ℕ) (hl : ∀ C ∈ L, C ⊆ D ∧ island touch C ∧ meets p C ∧ C.card = s) :
    (∑ C ∈ L, activity^C.card) ≤ (1/2:ℝ)^s := by
  have hx (x : Point) :
      (∑ C ∈ L with x ∈ C, activity^C.card) ≤ (1/8:ℝ)^s := by
    let T := L.filter (fun C => x ∈ C)
    have ht : ∀ C ∈ T, C ⊆ D ∧ island touch C ∧ x ∈ C := by
      intro C hc
      obtain ⟨h,h'⟩ := mem_filter.mp hc
      exact ⟨(hl C h).1,(hl C h).2.1,h'⟩
    have hv := mul_le_mul_of_nonneg_right (rooted_mass D x T ht) (by positivity : (0:ℝ) ≤ (1/8:ℝ)^s)
    rw [sum_mul,one_mul] at hv
    apply le_trans _ hv
    apply sum_le_sum
    intro C hc
    rw [(hl C (mem_filter.mp hc).1).2.2.2, ← mul_pow]
    exact pow_le_pow_left₀ activity_pos.le (activity_small.trans (by norm_num)) _
  have hcover := sum_cover L (arc p s) (fun C => activity^C.card)
    (fun C x => x ∈ C) (fun _ _ => pow_nonneg activity_pos.le _) (by
      intro C hc
      obtain ⟨_,hi,hm,rfl⟩ := hl C hc
      exact anchor hm hi)
  apply hcover.trans
  apply (sum_le_sum (fun x _ => hx x)).trans
  rw [sum_const,nsmul_eq_mul]
  have ha : ((arc p s).card:ℝ) ≤ 3^s := by exact_mod_cast arc_size p s
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem half_series (n : ℕ) : (∑ s ∈ range n, (1/2:ℝ)^(s+1)) + (1/2:ℝ)^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith

theorem anchor_mass (D : Finset Point) (p : Point) (L : Finset (Finset Point))
    (hl : ∀ C ∈ L, C ⊆ D ∧ island touch C ∧ meets p C) :
    (∑ C ∈ L, activity^C.card) ≤ 1 := by
  have hs : ∀ C ∈ L, C.card-1 ∈ range D.card := by
    intro C hc
    have h₁ := card_le_card (hl C hc).1
    have h₂ := card_pos.mpr (hl C hc).2.1.1
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun C => C.card-1) hs]
  apply le_trans _ (show (∑ s ∈ range D.card, (1/2:ℝ)^(s+1)) ≤ 1 by
    linarith [half_series D.card,show 0 ≤ (1/2:ℝ)^D.card by positivity])
  apply sum_le_sum
  intro s _
  apply size_anchor_mass D p
  intro C hc
  obtain ⟨h,h'⟩ := mem_filter.mp hc
  obtain ⟨hd,hi,hm⟩ := hl C h
  have := card_pos.mpr hi.1
  exact ⟨hd,hi,hm,by omega⟩

theorem large_mass (D : Finset Point) (R : ℕ) (L : Finset (Finset Point))
    (hl : ∀ C ∈ L, C ⊆ D ∧ island touch C ∧ R ≤ C.card) :
    (∑ C ∈ L, (activity^2)^C.card) ≤ D.card * exp (-(R:ℝ)) := by
  have hc := sum_cover L D (fun C => (activity^2)^C.card) (fun C x => x ∈ C)
    (fun _ _ => by positivity) (by
      intro C hC
      obtain ⟨x,hx⟩ := (hl C hC).2.1.1
      exact ⟨x,(hl C hC).1 hx,hx⟩)
  apply hc.trans
  have hr : (D.card:ℝ) * exp (-(R:ℝ)) = ∑ _x ∈ D, exp (-(R:ℝ)) := by simp
  rw [hr]
  apply sum_le_sum
  intro x _
  let T := L.filter (fun C => x ∈ C)
  have hv := rooted_mass D x T (by
    intro C hC
    obtain ⟨h,hx⟩ := mem_filter.mp hC
    exact ⟨(hl C h).1,(hl C h).2.1,hx⟩)
  apply le_trans _ (mul_le_of_le_one_left (exp_pos _).le hv)
  rw [sum_mul]
  apply sum_le_sum
  intro C hC
  rw [sq,mul_pow]
  have hh := activity_tail (hl C (mem_filter.mp hC).1).2.2
  exact mul_le_mul (pow_le_pow_left₀ activity_pos.le (activity_small.trans (by norm_num)) _)
    (hh.trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) R])))
    (pow_nonneg activity_pos.le _) (by positivity)

end
end FinalLayer
