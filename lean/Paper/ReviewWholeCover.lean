import Paper.ReviewWholeLong
import Paper.ShellTransferSeries

/-!
# SM S3, summing components near the prescribed unread blocks

The activity is variable. Splitting it into two square roots gives the
printed loss of one sixth in the exponent, followed by the factor two
reserved for summing over shapes.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer
open Paper.CycleCircuit (separate)
open Paper.ShellTransfer (shapeTerm exact_shape)
open scoped Classical
noncomputable section

def beta (z : ℝ) := |log z|/12

variable {z x q : ℝ} {D P : Finset Point}

theorem small_activity (hq : 0 < q) (hu : q ≤ exp (-49)) :
    let z := √(2*q)
    0 < z ∧ z ≤ exp (-24) ∧ 64*z ≤ 1/2 ∧ 64*√z ≤ 1/64 ∧ 2 ≤ beta z := by
  intro z
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ exp (-24) := by
    refine (Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩)
    rw [sq,← exp_add,show (-24:ℝ)+ -24 = 1+ -49 by norm_num,exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp (1:ℝ)]) hu hq.le (exp_pos _).le
  have ht : √z ≤ 1/4096 := by
    apply le_trans _ activity_small
    rw [activity]
    refine Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩
    rw [sq,← exp_add,show (-12:ℝ)+ -12 = -24 by norm_num]
    exact hz'
  have hb : log z ≤ -24 := (log_le_iff_le_exp hz).mpr hz'
  refine ⟨hz,hz',?_,by linarith,?_⟩
  · have h : exp (-24) ≤ activity := exp_le_exp.mpr (by norm_num)
    linarith [h.trans activity_small]
  unfold beta
  rw [abs_of_nonpos (by linarith : log z ≤ 0)]
  linarith

/-- The exact series is at most 72 times its argument for x ≤ 1/2. -/
theorem shape_linear (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (∑' s : ℕ, shapeTerm x s) ≤ 72*x := by
  rw [(exact_shape hx (by linarith)).tsum_eq]
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith : 1/2 ≤ 1-x) 3
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1-x) 3)]
  rw [mul_comm 72, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hx
  nlinarith

/-- The factor depending on m can be pulled outside the family sum. -/
theorem split_activity {m k : ℕ} (hz : 0 < z) (hu : z ≤ 1) (hm : m ≤ 3*k) :
    z^k ≤ exp (log z * m / 6) * (√z)^k := by
  have he : z^k = (√z)^k * (√z)^k := by
    rw [← mul_pow, Real.mul_self_sqrt hz.le]
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← log_le_iff_le_exp (by positivity),Real.log_pow,Real.log_sqrt hz.le]
  have hlog := log_nonpos hz.le hu
  have hm' : (m:ℝ) ≤ 3*k := by exact_mod_cast hm
  nlinarith

theorem assigned_mass (D P : Finset Point) (hz : 0 ≤ z) (hu : 64*z < 1) :
    let L := animals D (fun C => ∃ p ∈ P, near p C)
    (∑ C ∈ L, z^C.card) ≤ P.card * (∑' n : ℕ, shapeTerm (64*z) n) := by
  intro L
  obtain ⟨he,hc⟩ := assigned_shape_sum D P z
  have hs := (exact_shape (show 0 ≤ 64*z by positivity) hu).summable
  rw [he,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  refine le_trans ?_ (hs.sum_le_tsum (range D.card) (fun n _ => by unfold shapeTerm; positivity))
  refine sum_le_sum fun n _ => ?_
  have hk := Nat.cast_le (α := ℝ) |>.mpr (hc p n)
  push_cast at hk
  rw [shapeTerm,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (pow_nonneg hz _)

theorem near_series (D : Finset Point) (hs : separate P) (hz : 0 < z)
    (hu : z ≤ 1) (hx : 64*√z < 1) :
    partitionZ D (truth (allNear P)) z ≤
      exp (log z * P.card / 6) * exp (P.card * (∑' n : ℕ, shapeTerm (64*√z) n)) := by
  let F := family D (truth (allNear P))
  let Q := fun C : Finset Point => ∃ p ∈ P, near p C
  have hm : ∀ A B : Finset Point, A ⊆ B → Q A → Q B := by
    rintro A B h ⟨p,hp,hp'⟩
    exact ⟨p,hp,near_mono h hp'⟩
  have hsum := family_mass D Q hm F (fun _ h =>
    ⟨mem_powerset.mp (mem_filter.mp h).1,(near_support h).2⟩) (Real.sqrt_nonneg z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsum.trans (exp_le_exp.mpr (assigned_mass D P (Real.sqrt_nonneg z) hx))) (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun _ hw => split_activity hz hu (three_times hs hw)

theorem near_bound (D : Finset Point) (hs : separate P) (hz : 0 < z)
    (hu : z ≤ 1) (hx : 64*√z ≤ 1/64) (hb : 2 ≤ beta z) :
    partitionZ D (truth (allNear P)) z ≤ exp (-beta z * P.card) := by
  refine (near_series D hs hz hu (by linarith)).trans ?_
  rw [← exp_add,exp_le_exp]
  have h : (∑' n : ℕ, shapeTerm (64*√z) n) ≤ beta z := by
    refine (shape_linear (by positivity) (by linarith)).trans ?_
    linarith
  have he : beta z = -log z / 12 := by
    unfold beta
    rw [abs_of_nonpos (Real.log_nonpos hz.le hu)]
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P.card)
  rw [he] at this ⊢
  linarith

end
end Paper.ReviewWhole
