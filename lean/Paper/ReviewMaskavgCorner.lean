import Paper.ReviewTensorlocalTarget
import Paper.FullBand

/-!
# S4. The exact remaining two-dimensional geometric sum
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

open BandAudit Paper.BandClosure

variable {L w N : ℕ} {P : Parameters} {γ e τ : ℝ}

/-- Replacing the two one-based indices by the distances to the opposite
edges counts each pair once. The formula holds even on the empty square. -/
theorem s22c (N : ℕ) (D : ℝ) (hτ : 0 < τ) :
    (∑ f ∈ range N, ∑ t ∈ range N, D^2*exp (-τ*((f:ℝ)+t)/2)) =
      D^2 * (∑ f ∈ range N, exp (-τ*f/2))^2 ∧
    D^2 * (∑ f ∈ range N, exp (-τ*f/2))^2 ≤ D^2/(1-exp (-τ/2))^2 := by
  have h (i : ℕ) : exp (-τ*i/2) = exp (-τ/2)^i := by
    rw [← exp_nat_mul]
    congr 1
    ring
  constructor
  · rw [sq (∑ _ ∈ _, _),sum_mul_sum,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← exp_add]
    congr 2
    ring
  · simp_rw [h]
    have hs := finite_geom (exp_pos (-τ/2)).le (exp_lt_one_iff.mpr (by linarith)) N
    have h0 : 0 ≤ ∑ i ∈ range N, exp (-τ/2)^i := sum_nonneg fun _ _ => by positivity
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hs 2) (sq_nonneg D)).trans_eq ?_
    rw [div_pow,one_pow,mul_one_div]

def kappa (P : Parameters) : ℝ := (1-alpha P)*(1-exp (-1))/(4*(P.D:ℝ)^2)

theorem kappa_positive (P : Parameters) : 0 < kappa P := by
  have hD : (0:ℝ) < P.D := by exact_mod_cast P.side
  exact div_pos (mul_pos (sub_pos.mpr (alpha_bounds P).2)
    (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))) (by positivity)

theorem sharp_target (I : Inputs P L w γ e) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hw : 4*w ≤ L) (hbig : 12*P.D ≤ L)
    {f t : ℕ} (hf : f < I.N) (ht : t < I.N) :
    (∑ i, I.block f t i) ≤ blockFactor P *
      ((alpha P)^w + exp (-(1-alpha P)*((f:ℝ)+t)/2) *
        exp (-kappa P*min (sites L*γ) L)) := by
  have hD : (1 : ℝ) ≤ P.D := by exact_mod_cast P.side
  have hM : (L:ℝ) ≤ 2*P.D*(f+I.b f : ℕ) := by
    have hw' : 4*(w:ℝ) ≤ L := by exact_mod_cast hw
    have hbig' : 12*(P.D:ℝ) ≤ L := by exact_mod_cast hbig
    linarith only [hw',hbig',I.cover f hf]
  have h := Methods.s22b (alpha_bounds P).1.le (alpha_bounds P).2.le h₀ h₁ hD
    I.width hM t
  obtain ⟨hp,hp'⟩ := success_bounds h₀ h₁ I.N
  refine (target_sum I h₀ h₁ hwin f hf t ht).trans (mul_le_mul_of_nonneg_left
    ((capped hp hp' (alpha_bounds P).1.le _ _ _ _).trans (add_le_add le_rfl ?_))
    (block_nonneg P))
  dsimp only at h
  rw [show ∀ p : ℝ, 1-(1-alpha P)*p = 1-p+p*alpha P by intro; ring,sites,Nat.cast_pow]
  exact h

theorem summed_comparison (I : Inputs P L w γ e) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hw : 4*w ≤ L) (hbig : 12*P.D ≤ L) :
    e ≤ P.A * sites L * exp (-P.lam/2*w) + blockFactor P *
      (sites L * alpha P^w + corner P * exp (-kappa P * min (sites L*γ) L)) := by
  have hr := row_sum I hwin (le_refl _)
  rw [← neg_div] at hr
  refine I.decomposition.trans (add_le_add hr ?_)
  have ht := sum_le_sum (s := range I.N) (fun f hf => sum_le_sum (s := range I.N)
    (fun t ht => sharp_target I h₀ h₁ hwin hw hbig (mem_range.mp hf) (mem_range.mp ht)))
  refine ht.trans ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (block_nonneg P)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.sum_mul]
  apply add_le_add
  · rw [← mul_assoc,← sq]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (alpha_bounds P).1.le _)
    rw [sites,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast I.grid_le) 2
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    obtain ⟨h₁,h₂⟩ := s22c I.N 1 (sub_pos.mpr (alpha_bounds P).2)
    simpa only [BandClosure.corner,one_pow,one_mul,div_pow] using h₁.trans_le h₂

theorem split_tail (hκ : 0 ≤ τ) (hw : w ≤ L) (a : ℝ) :
    exp (-τ * min a L) ≤ exp (-τ*a) + exp (-τ*w) := by
  rcases le_total a (L:ℝ) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [min_eq_right h]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr hw) (neg_nonpos.mpr hκ))).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem rate_choice (P : Parameters) :
    ∃ c : ℝ, 0 < c ∧ c ≤ P.lam/2 ∧ c ≤ -log (alpha P) ∧ c ≤ kappa P := by
  have h := neg_pos.mpr (log_neg (alpha_bounds P).1 (alpha_bounds P).2)
  refine ⟨min (P.lam/2) (min (-log (alpha P)) (kappa P)),
    lt_min (half_pos P.decay) (lt_min h (kappa_positive P)),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

theorem error_at_rate (I : Inputs P L w γ e) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hw : 4*w ≤ L) (hbig : 12*P.D ≤ L)
    {c : ℝ} (hc : c ≤ P.lam/2) (ha : c ≤ -log (alpha P)) (hk : c ≤ kappa P) :
    e ≤ BandClosure.coefficient P * BandClosure.tail c L w γ := by
  have hn := sites_one (show 1 ≤ L by have := P.side; omega)
  have h₁' : exp (-P.lam/2*w) ≤ exp (-c*w) := by
    rw [neg_div,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)
  have h₂' : alpha P ^w ≤ exp (-c*w) := by
    rw [mul_comm (-c),exp_nat_mul]
    exact pow_le_pow_left₀ (alpha_bounds P).1.le
      ((log_le_iff_le_exp (alpha_bounds P).1).mp (by linarith)) _
  have h₃' : exp (-kappa P*min (sites L*γ) L) ≤
      exp (-c*w) + exp (-c*(sites L*γ)) := by
    rw [add_comm]
    refine (split_tail (kappa_positive P).le (by omega : w ≤ L) (sites L*γ)).trans ?_
    have hn' := zero_le_one.trans hn
    exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk)
      (mul_nonneg hn' h₀))) (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hk) (Nat.cast_nonneg _)))
  have hc₀ : 0 ≤ BandClosure.corner P := sq_nonneg _
  have hn₀ := zero_le_one.trans hn
  have hs := summed_comparison I h₀ h₁ hwin hw hbig
  rw [mul_comm (BandClosure.corner P)] at hs
  apply combine hn (show (L:ℝ)^2 ≤ sites L by rw [sites,Nat.cast_pow]) P.row_nn
    (block_nonneg P) hc₀
  rw [show (L:ℝ)^2 = sites L by rw [sites,Nat.cast_pow]]
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁' (mul_nonneg P.row_nn hn₀))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂' hn₀)
      (mul_le_mul_of_nonneg_right h₃' hc₀)) (block_nonneg P)))

end
end Paper.ReviewMaskavg
