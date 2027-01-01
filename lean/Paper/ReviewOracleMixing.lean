import Paper.SquareFarFlip
import Paper.SquareFarEmpty
import Paper.ReviewOracleSampling
import Paper.BandFlags

/-!
# What is lost by averaging the output laws first

For every finite array of at least two sites with independent losses of
rate 1/n, two retained laws have identical fair-filled mixtures. One is
the marginal of a uniform source. The other has empty-mask TV at least
one quarter. Thus the implication in S6 cannot be obtained from mixed TV
alone even at a sublogarithmic expected loss count.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset Real FinalLayer Paper.Sampler Paper.ChannelsConcrete
open Paper.SquareFar (uniform uniform_sum marginal_uniform flip_walsh_zero depol)
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {γ : ℝ}

private def deviation (γ : ℝ) (S : Finset V) : ℝ :=
  (if S = ∅ then 1 else 0) - (1-γ)^(Fintype.card V-1)

private def tilt (γ : ℝ) (i : V) (S : Finset V) (z : ↥(univ \ S) → Bool) : ℝ :=
  uniform _ z * (1 + deviation γ S *
    if h : i ∈ univ \ S then signBit (z ⟨i,h⟩) else 0)

private theorem tilt_valid (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : V) (S : Finset V) :
    (∀ z, 0 ≤ tilt γ i S z) ∧ ∑ z, tilt γ i S z = 1 := by
  constructor
  · intro z
    apply mul_nonneg (pow_nonneg (by norm_num) _)
    have hu : (1-γ)^(Fintype.card V-1) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 h0)
    have hl := pow_nonneg (sub_nonneg.mpr h1) (Fintype.card V-1)
    unfold deviation
    simp only [signBit]
    split_ifs <;> linarith
  · unfold tilt
    by_cases hi : i ∈ univ \ S
    · let v : ↥(univ \ S) := ⟨i,hi⟩
      have ht : (∑ z, uniform _ z * signBit (z v)) = 0 := by
        simpa only [walsh,character,prod_singleton] using
          flip_walsh_zero (p := uniform _) (fun _ => rfl) (mem_singleton_self v)
      unfold v at ht
      simp only [dif_pos hi,mul_add,mul_one,sum_add_distrib,uniform_sum]
      simp_rw [mul_left_comm _ (deviation γ S),← mul_sum,ht,mul_zero,add_zero]
    · simp only [dif_neg hi,mul_zero,add_zero,mul_one,uniform_sum]

private theorem retained_mass (γ : ℝ) (i : V) :
    (∑ S : Finset V, if i ∉ S then maskWeight γ S else 0) = 1-γ := by
  have h := BandFlags.maskWeight_flags γ (fun _ : Unit => i)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => false)
  simpa [BandFlags.flags,funext_iff] using h

private theorem deviation_sum (γ : ℝ) (i : V) :
    (∑ S : Finset V, (if i ∉ S then maskWeight γ S else 0)*deviation γ S) = 0 := by
  simp only [deviation,mul_sub,sum_sub_distrib,← sum_mul,retained_mass]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,if_pos (by simp : i ∉ (∅ : Finset V))]
  have h : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [SquareFar.empty_weight,SquareFar.emptyProbability,← pow_succ',Nat.sub_add_cancel h,
    sub_self]

private theorem tilt_mixture (γ : ℝ) (i : V) :
    push (maskWeight γ) (fun S => push (tilt γ i S) (fillKernel (1/2) S)) =
      depol γ (uniform V) := by
  funext x
  have hterm (S : Finset V) :
      maskWeight γ S * push (tilt γ i S) (fillKernel (1/2) S) x =
        maskWeight γ S * push (marginalDist (uniform V) (univ \ S)) (fillKernel (1/2) S) x +
          (if i ∉ S then maskWeight γ S else 0)*deviation γ S * (uniform V x * signBit (x i)) := by
    have hu (z : ↥(univ \ S) → Bool) :
        uniform _ z * (1/2)^S.card = uniform V x := by
      rw [uniform,uniform,Fintype.card_coe,← pow_add,
        card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    rw [fair_fill,fair_fill,marginal_uniform,tilt,mul_right_comm (uniform _ _),hu]
    by_cases hi : i ∈ S
    · simp only [dif_neg (by simp [hi] : i ∉ univ \ S),if_neg (not_not.mpr hi)]
      ring
    · simp only [dif_pos (by simp [hi] : i ∈ univ \ S),if_pos hi,Paper.Sampler.restrict]
      ring
  rw [SquareFar.depol_mask_mixture,push,push]
  simp only [hterm,sum_add_distrib,← sum_mul,deviation_sum,zero_mul,add_zero]

private theorem tilt_distance (γ : ℝ) (i : V) (h : (1-γ)^(Fintype.card V-1) ≤ 1) :
    tv (marginalDist (uniform V) (univ \ ∅)) (tilt γ i ∅) =
      (1-(1-γ)^(Fintype.card V-1))/2 := by
  have he (z : ↥((univ : Finset V) \ ∅) → Bool) :
      |uniform _ z - tilt γ i ∅ z| =
        uniform _ z * (1-(1-γ)^(Fintype.card V-1)) := by
    have hx : 0 ≤ uniform _ z * (1-(1-γ)^(Fintype.card V-1)) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (sub_nonneg.mpr h)
    have hi : i ∈ (univ : Finset V) \ ∅ := by simp
    rw [tilt,dif_pos hi,deviation,if_pos rfl]
    cases z ⟨i,hi⟩ <;> simp only [signBit,Bool.false_eq_true,if_false,if_true]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
  rw [marginal_uniform,tv]
  simp only [he,← sum_mul,uniform_sum,one_mul]

private theorem reciprocal_power {n : ℕ} (hn : 2 ≤ n) :
    (1-(1:ℝ)/n)^(n-1) ≤ 1/2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hq : (0:ℝ) < n-1 := by linarith
  have hu := one_add_mul_le_pow
    (show (-2:ℝ) ≤ (1:ℝ)/(n-1) from le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (n-1)
  rw [Nat.cast_sub (by omega), Nat.cast_one, mul_one_div,
    div_self hq.ne', one_add_one_eq_two] at hu
  have ht := one_div_le_one_div_of_le (by norm_num) hu
  rw [show 1-(1:ℝ)/n = (1+(1:ℝ)/(n-1))⁻¹ by field_simp,inv_pow,← one_div]
  exact ht

theorem cancellation (V : Type) [Fintype V] [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    let γ := (1:ℝ) / Fintype.card V
    ∃ Q : ∀ S : Finset V, (↥(univ \ S) → Bool) → ℝ,
      (∀ S, (∀ z, 0 ≤ Q S z) ∧ ∑ z, Q S z = 1) ∧
      push (maskWeight γ) (fun S => push (Q S) (fillKernel (1/2) S)) = depol γ (uniform V) ∧
      (1:ℝ)/4 ≤ tv (marginalDist (uniform V) (univ \ ∅)) (Q ∅) := by
  intro γ
  have hc : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have h0 : 0 ≤ γ := by unfold γ; positivity
  have h1 : γ ≤ 1 := (div_le_one (by linarith : (0:ℝ) < Fintype.card V)).mpr (by linarith)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  refine ⟨tilt γ i,tilt_valid h0 h1 i,tilt_mixture γ i,?_⟩
  have hh : (1-γ)^(Fintype.card V-1) ≤ 1/2 := reciprocal_power hn
  rw [tilt_distance _ _ (hh.trans (by norm_num))]
  linarith

theorem cancellation_square (L : ℕ) (hL : 2 ≤ L) :
    let γ := (1:ℝ) / ↑(L*L)
    let V := Paper.Circuit.Site L
    ∃ Q : ∀ S : Finset V, (↥(univ \ S) → Bool) → ℝ,
      (∀ S, (∀ z, 0 ≤ Q S z) ∧ ∑ z, Q S z = 1) ∧
      push (maskWeight γ) (fun S => push (Q S) (fillKernel (1/2) S)) = depol γ (uniform V) ∧
      (1:ℝ)/4 ≤ tv (marginalDist (uniform V) (univ \ ∅)) (Q ∅) := by
  have he : Fintype.card (Paper.Circuit.Site L) = L*L := by simp [Paper.Circuit.Site]
  simpa only [he] using cancellation (Paper.Circuit.Site L) (by rw [he]; nlinarith)

open Filter Asymptotics in
theorem reciprocal_sublog : SquareFar.Sublog (fun n => (1:ℝ)/n) := by
  unfold SquareFar.Sublog
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    exact fun he => ((log_pos (by exact_mod_cast hn : (1:ℝ) < n)).ne' he).elim
  · have h := (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Function.comp_apply,Pi.inv_apply,Pi.div_apply,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne',one_div]

end
end Paper.ReviewOracle
