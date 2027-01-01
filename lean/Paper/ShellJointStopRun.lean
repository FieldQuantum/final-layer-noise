import Paper.ShellJointStopStep
import Paper.DepthGeometryFailures

/-!
# A run of failed tests cannot reach the final radius

The first 10018 failures force the inverse population above 10000.
All subsequent failures are charged to disjoint increments of the primitive,
including jumps across several row boundaries.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real Finset Paper.DepthGeometry
noncomputable section

theorem inverse_threshold {ℓ k : ℕ} (hℓ : 1320 ≤ ℓ) (hk : 10018 ≤ k) :
    10000 ≤ inverseCount ℓ k := by
  have hl : 3 < ℓ := by omega
  have h₁ : (1317:ℝ) ≤ (ℓ:ℝ)-3 := by
    have : (1320:ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have h₂ : (10018:ℝ) ≤ k := by exact_mod_cast hk
  by_contra! h
  have hu := pow_le_pow_left₀ (inverse_nonneg hl k) h.le 2
  have hv := pow_le_pow_left₀ (by norm_num) h₁ 2
  have hq : (inverseCount ℓ k)^2/(4*((ℓ:ℝ)-3)^2) ≤ 15 := by
    rw [div_le_iff₀ (by linarith : 0 < 4*((ℓ:ℝ)-3)^2)]
    linarith only [hu,hv]
  linarith only [h₂,h,hq,inverse_equation hl k]

theorem initial_budget {ℓ : ℝ} (hℓ : 1320 ≤ ℓ) :
    (2*6000 + 6 + 10000 + 10^8/(4*(ℓ-3)^2))/ℓ < 16683/1000 := by
  have hs := pow_le_pow_left₀ (by norm_num) (show (1317:ℝ) ≤ ℓ-3 by linarith) 2
  have hu : 10^8/(4*(ℓ-3)^2) ≤ 15 := by
    rw [div_le_iff₀ (by linarith : 0 < 4*(ℓ-3)^2)]
    linarith only [hs]
  rw [div_lt_iff₀ (by linarith)]
  linarith only [hu,hℓ]

private theorem telescope {n m : ℕ} {a c : ℝ} (w : ℕ → ℝ)
    (h : m ≤ n) (hf : ∀ j, m ≤ j → j < n → a ≤ w (j+1) - w j + c) :
    ((n:ℝ)-m)*a ≤ w n - w m + ((n:ℝ)-m)*c := by
  have hs := sum_le_sum (s := Ico m n) (fun j hj =>
    hf j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
  rw [sum_add_distrib,sum_Ico_sub w h,sum_const,sum_const,Nat.card_Ico,nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_sub h] at hs
  exact hs

theorem final_budget {x ℓ J W : ℝ} (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ)
    (hu : ℓ ≤ 1321*x) (hj : J ≤ (686/10)*ℓ)
    (hw : W < 48252/1000*√x) (ht : (J-22020)*(√x/ℓ) ≤ W + (J-22020)*corners x) :
    (J+1)/ℓ < 6497/100 := by
  have hc := corner_budget hx hu hj
  have h₁ : 0 < ℓ := by linarith
  have h₂ : 0 < √x := by linarith only [one_le_sqrt.mpr hx]
  have h₃ : (J-22020)/ℓ < (48252+31)/1000 := by
    apply lt_of_mul_lt_mul_right _ h₂.le
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [hw,ht,hc,corners_nonneg x]
  have h₄ : 22021/ℓ < 16683/1000 := by
    rw [div_lt_iff₀ h₁]
    linarith only [hx,hℓ]
  rw [show J+1 = J-22020+22021 by ring,add_div]
  linarith only [h₃,h₄]

/-- Scalar form of the contradiction. The arrays k and B are the occupied
population and the occupied boundary incidences, respectively. -/
theorem failed_run {x : ℝ} {ℓ J : ℕ} (hx : 1 ≤ x)
    (hℓ : 1320*x ≤ (ℓ:ℝ)) (hu : (ℓ:ℝ) ≤ 1321*x)
    (hJ : 686*ℓ < 10*(J+1)) (hJ' : 10*J ≤ 686*ℓ)
    (k B : ℕ → ℕ)
    (hg : ∀ j, B (j+1) ≤ 2*(k (j+1)-k j) ∧ B (j+1) ≤ (k (j+1)-k j)+4)
    (hf : ∀ j, 12003 ≤ j → j ≤ J →
      let t := inverseCount ℓ (k j)
      0 < B j ∧ t < 487872000*x^2 ∧
        (10000 ≤ t → √x * ((rowAt x t).p:ℝ) * t < (B j:ℝ)*ℓ)) : False := by
  have hx' : 0 < x := by linarith
  have hl : 1320 ≤ ℓ := by exact_mod_cast (show (1320:ℝ) ≤ ℓ by linarith)
  have hsmall : 3 < ℓ := by omega
  have hstart : 22020 ≤ J := by omega
  have hg' (j) (hj : 12002 ≤ j) (hj' : j < J) : k j < k (j+1) := by
    have := (hf (j+1) (by omega) hj').1
    have := (hg j).1
    omega
  have hpop (j) (hj : 12002 ≤ j) (hj' : j ≤ J) : j ≤ k j + 12002 := by
    induction j, hj using Nat.le_induction with
    | base => omega
    | succ j hj ih =>
      have := ih (by omega)
      have := hg' j hj hj'
      omega
  let t := fun j => inverseCount ℓ (k j)
  let w := fun j => potential (slope x ℓ) (t j / x^2)
  have ht (j) (hj : 22020 ≤ j) (hj' : j ≤ J) : 10000 ≤ t j :=
    inverse_threshold hl (by have := hpop j (by omega) hj'; omega)
  have hstep (j) (hj : 22020 ≤ j) (hj' : j < J) :
      √x/(ℓ:ℝ) ≤ w (j+1) - w j + corners x := by
    have hk := (hg' j (by omega) hj').le
    have hδ : population ℓ (t (j+1)) - population ℓ (t j) =
        ((k (j+1)-k j:ℕ):ℝ) := by
      rw [Nat.cast_sub hk]
      exact (congrArg₂ (· - ·) (inverse_equation hsmall (k (j+1)))
        (inverse_equation hsmall (k j))).symm
    refine test_step hx' (by exact_mod_cast hsmall)
      (lt_of_lt_of_le (by norm_num) (ht j hj hj'.le)) (inverse_mono hsmall hk)
      (B := (B (j+1):ℝ)) ?_ ?_ ((hf (j+1) (by omega) hj').2.2
        (ht (j+1) (by omega) hj'))
    · rw [hδ]
      exact_mod_cast (hg j).1
    · rw [hδ]
      exact_mod_cast (hg j).2
  have hw : w J - w 22020 < 48252/1000*√x := by
    have hl' := ht 22020 le_rfl hstart
    have hu' : t J < 487872000*x^2 := (hf J (by omega) le_rfl).2.1
    have ht' : 0 < t J := lt_of_lt_of_le (by norm_num) (ht J hstart le_rfl)
    exact potential_budget hx hℓ (div_le_div_of_nonneg_right hl' (sq_nonneg x))
      ((div_le_iff₀ (by positivity)).mpr hu'.le) (by positivity)
  have hJ₁ : (686:ℝ)*ℓ < 10*((J:ℝ)+1) := by exact_mod_cast hJ
  have hJ₂ : (10:ℝ)*J ≤ 686*ℓ := by exact_mod_cast hJ'
  have hsum := telescope w hstart hstep
  push_cast at hsum
  have hfin := final_budget hx hℓ hu (by linarith only [hJ₂]) hw hsum
  rw [div_lt_iff₀ (by linarith : 0 < (ℓ:ℝ))] at hfin
  linarith only [hfin,hJ₁, Nat.cast_nonneg (α := ℝ) ℓ]

end
end Paper.ShellJoint.Stopping
