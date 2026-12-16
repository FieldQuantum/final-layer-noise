import FinalLayer.Finite

/-! Binary readout after diagonalizing the effect for outcome zero. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

def rate (hi lo : ℝ) : ℝ := 1 - (hi - lo)
def bias (hi lo : ℝ) : ℝ := lo / rate hi lo

theorem rate_bounds {hi lo : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ hi) (hhi : hi ≤ 1) :
    0 ≤ rate hi lo ∧ rate hi lo ≤ 1 ∧ 0 ≤ bias hi lo ∧ bias hi lo ≤ 1 ∧
    rate hi lo * bias hi lo = lo := by
  have hb : lo ≤ rate hi lo := by unfold rate; linarith
  have h0 := hlo.trans hb
  refine ⟨h0, by unfold rate; linarith, div_nonneg hlo h0, ?_⟩
  unfold bias
  rcases h0.eq_or_lt with he | hp
  · have hz : lo = 0 := by linarith
    rw [← he, div_zero, zero_mul]
    exact ⟨zero_le_one, hz.symm⟩
  · exact ⟨(div_le_one hp).mpr hb, mul_div_cancel₀ _ hp.ne'⟩

theorem noise_content_maximal (hi lo t q : ℝ)
    (hz : t*q ≤ lo) (ho : t*(1-q) ≤ 1-hi) : t ≤ rate hi lo := by
  unfold rate
  nlinarith

def readout (hi lo : ℝ) (x y : Bool) : ℝ := bit (if x then lo else hi) y

theorem readout_decomposition {hi lo : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ hi) (hhi : hi ≤ 1)
    (x y : Bool) :
    readout hi lo x y = rate hi lo * bit (bias hi lo) y +
      (1-rate hi lo) * (if x = y then 1 else 0) := by
  have he := (rate_bounds hlo h hhi).2.2.2.2
  unfold rate at he ⊢
  cases x <;> cases y <;> simp [readout, bit] <;> nlinarith

theorem damping {γ : ℝ} (hγ : 0 < γ) : rate 1 γ = γ ∧ bias 1 γ = 1 := by
  have h : rate 1 γ = γ := by unfold rate; ring
  exact ⟨h, by unfold bias; rw [h, div_self hγ.ne']⟩

/-- The two output density matrices have off-diagonal entries a+ib and c+id.
The last hypothesis says their sum differs from the identity. -/
theorem nonunital_positive {hi lo a b c d : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hpos₀ : a^2+b^2 ≤ hi*(1-hi)) (hpos₁ : c^2+d^2 ≤ lo*(1-lo))
    (hne : ¬ (hi+lo = 1 ∧ a+c = 0 ∧ b+d = 0)) : 0 < rate hi lo := by
  by_contra! h
  unfold rate at h
  have hh : hi = 1 := by linarith
  have hl : lo = 0 := by linarith
  rw [hh] at hpos₀
  rw [hl] at hpos₁
  have ha : a = 0 := by nlinarith [sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  have hc : c = 0 := by nlinarith [sq_nonneg d]
  have hd : d = 0 := by nlinarith [sq_nonneg c]
  exact hne ⟨by linarith, by linarith, by linarith⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

def retained (p : (I → Bool) → ℝ) (S : Finset I) (y : I → Bool) : ℝ :=
  ∑ x, p x * ∏ i ∈ univ \ S, (if x i = y i then 1 else 0)

def maskWeight (γ : ℝ) (S : Finset I) : ℝ :=
  γ ^ S.card * (1-γ) ^ (univ \ S).card

theorem mask_normalized (γ : ℝ) :
    ∑ S ∈ (univ : Finset I).powerset, maskWeight γ S = 1 := by
  have h := prod_add (fun _ : I => γ) (fun _ => 1-γ) univ
  simpa [maskWeight] using h.symm

theorem mask_expansion {hi lo : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ hi) (hhi : hi ≤ 1)
    (p : (I → Bool) → ℝ) (y : I → Bool) :
    (∑ x, p x * ∏ i, readout hi lo (x i) (y i)) =
    ∑ S ∈ (univ : Finset I).powerset, maskWeight (rate hi lo) S *
      retained p S y * ∏ i ∈ S, bit (bias hi lo) (y i) := by
  simp_rw [readout_decomposition hlo h hhi, prod_add, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  unfold maskWeight retained
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  ring

theorem tv_readout {S Y : Type*} [Fintype S] [Fintype Y] {X : S → Type*}
    [∀ s, Fintype (X s)] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (p q : ∀ s, X s → ℝ) (K : ∀ s, X s → Y → ℝ) (hK : ∀ s, Stochastic (K s)) :
    tv (push w (fun s => push (p s) (K s))) (push w (fun s => push (q s) (K s))) ≤
    ∑ s, w s * tv (p s) (q s) := by
  apply (tv_mix hw _ _).trans
  apply sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (tv_push _ _ (hK s)) (hw s)

end
end FinalLayer
