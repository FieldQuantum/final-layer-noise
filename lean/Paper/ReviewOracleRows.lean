import Paper.SquareFarRows

/-!
# Marginal disagreement under arbitrary couplings

The upper bound on TV and the union bound both apply to a single joint
law on full strings. Only the final evaluation of the agreement event
uses independence of the fresh replacement coins.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset FinalLayer Paper.Sampler Paper.SquareFar
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {p q : (V → Bool) → ℝ} {c : (V → Bool) → (V → Bool) → ℝ}

def disagreement (c : (V → Bool) → (V → Bool) → ℝ) (A : Finset V) :=
  ∑ x, ∑ y, c x y * (if Paper.Sampler.restrict A x = Paper.Sampler.restrict A y then 0 else 1)

theorem any_coupling (hn : ∀ x y, 0 ≤ c x y)
    (hl : ∀ x, ∑ y, c x y = p x) (hr : ∀ y, ∑ x, c x y = q y)
    (hp : ∑ x, p x = 1) (A : Finset V) :
    tv (marginalDist p A) (marginalDist q A) ≤ disagreement c A := by
  have hq : ∑ x, q x = 1 := by
    simp_rw [← hr]
    rw [sum_comm]
    simp only [hl,hp]
  let H := fun z => if marginalDist q A z ≤ marginalDist p A z then (1:ℝ) else 0
  have ht : tv (marginalDist p A) (marginalDist q A) =
      (∑ z, marginalDist p A z * H z) - ∑ z, marginalDist q A z * H z := by
    have ha (z) : |marginalDist p A z - marginalDist q A z| =
        2*(marginalDist p A z * H z - marginalDist q A z * H z) +
          (marginalDist q A z - marginalDist p A z) := by
      unfold H
      split
      next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring
    unfold tv
    simp_rw [ha]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,
      marginal_sum hp,marginal_sum hq]
    ring
  rw [ht,marginal_expect,marginal_expect]
  let g := fun x => H (Paper.Sampler.restrict A x)
  have hu : (∑ x, ∑ y, c x y * (g x - g y)) =
      (∑ x, p x * g x) - ∑ y, q y * g y := by
    simp_rw [mul_sub,sum_sub_distrib]
    congr 1
    · simp_rw [← sum_mul,hl]
    · rw [sum_comm]
      simp_rw [← sum_mul,hr]
  rw [← hu,disagreement]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hn x y)
  by_cases h : Paper.Sampler.restrict A x = Paper.Sampler.restrict A y
  · simp only [g,h,if_true,sub_self,le_refl]
  · rw [if_neg h]
    unfold g H
    split <;> split <;> norm_num

theorem disagreement_union (hn : ∀ x y, 0 ≤ c x y) (A : Finset V) :
    disagreement c A ≤ ∑ i ∈ A, disagreement c {i} := by
  unfold disagreement
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hpos (i : V) :
      0 ≤ c x y * (if Paper.Sampler.restrict {i} x = Paper.Sampler.restrict {i} y then 0 else 1) := by
    split <;> simp [hn]
  by_cases h : Paper.Sampler.restrict A x = Paper.Sampler.restrict A y
  · rw [if_pos h,mul_zero]
    exact sum_nonneg fun _ _ => hpos _
  rw [if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
  have hne : Paper.Sampler.restrict {i.val} x ≠ Paper.Sampler.restrict {i.val} y :=
    fun he => hi (congrFun he ⟨i.val,mem_singleton_self _⟩)
  apply le_trans _ (single_le_sum (f := fun j =>
    c x y * (if Paper.Sampler.restrict {j} x = Paper.Sampler.restrict {j} y then 0 else 1)) (fun _ _ => hpos _) i.property)
  simp only [if_neg hne,le_refl]

theorem disagreement_exact {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hp : ∑ x, p x = 1) (A : Finset V) :
    disagreement (coupled γ p) A = 1 - (1-γ/2)^A.card := by
  rw [eq_sub_iff_add_eq,← coupled_agreement h0 h1 hp A,disagreement,← sum_add_distrib]
  apply Eq.trans _ hp
  apply sum_congr rfl
  intro x _
  rw [← coupled_left h0 h1 p x,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> simp

/-- The two inequalities, with the single-site probabilities explicit. -/
theorem coupling_bounds {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hp : ∑ x, p x = 1) (hn : ∀ x, 0 ≤ p x) (A : Finset V) :
    tv (marginalDist p A) (marginalDist (depol γ p) A) ≤ 1 - (1-γ/2)^A.card ∧
    1 - (1-γ/2)^A.card ≤ (A.card:ℝ)*γ/2 := by
  have hh := coupled_nonneg h0 h1 hn
  rw [← disagreement_exact h0 h1 hp A]
  refine ⟨any_coupling hh (coupled_left h0 h1 p) (coupled_right γ p) hp A,
    (disagreement_union hh A).trans ?_⟩
  simp only [disagreement_exact h0 h1 hp,card_singleton,pow_one,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end Paper.ReviewOracle
