import Paper.DepthProofPrice
import Paper.ShellJointRecordNumbers
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The incidence series and the turning point in the shell charge

The main bound uses finite record sums. Here the infinite series in the
displayed estimate is evaluated directly, and the two linear branches of
the loss as a function of the shell count are distinguished.
-/

set_option autoImplicit false
namespace Paper.DepthProof
open Paper.ShellJoint Paper.DepthNumbers Finset Real
noncomputable section

theorem incidence_series {x ℓ K : ℝ} (hx : 1 ≤ x) (hk : 1 ≤ K)
    (hK : K ≤ 140*1321*x) (hℓ : 1320*x ≤ ℓ) :
    let r := 9*K*exp (-ℓ/40)
    HasSum (fun i : ℕ => r^(i+1)) (r/(1-r)) ∧
    K + 4*K^3*(∑' i : ℕ, r^(i+1)) ≤ 5*K^3 ∧ log (5*K^3) < 50*x := by
  let r := 9*K*exp (-ℓ/40)
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r < 1/2 := by
    have h := discount_small hx hK hℓ
    unfold incidenceDiscount at h
    unfold r
    linarith only [h]
  have hs : HasSum (fun i : ℕ => r^(i+1)) (r/(1-r)) := by
    simp only [pow_succ',div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr (by linarith)).mul_left r
  refine ⟨hs,?_,(log_lt_iff_lt_exp (by positivity)).mpr (record_cube hx hk'.le hK)⟩
  change K + 4*K^3*(∑' i : ℕ, r^(i+1)) ≤ 5*K^3
  rw [hs.tsum_eq]
  have h₁ : K ≤ K^3 := le_self_pow₀ hk (by decide)
  have h₂ : r/(1-r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K^3 by positivity)]

def shellCharge (F ρ h : ℝ) :=
  15*h - ρ*(max (996/1000*F) (379/100*h) - 996/1000*F)

theorem turning_point (F ρ : ℝ) (hl : 15 ≤ 379/100*ρ) :
    let H := 996/1000*F/(379/100)
    StrictMonoOn (shellCharge F ρ) (Set.Iic H) ∧
      AntitoneOn (shellCharge F ρ) (Set.Ici H) ∧
      shellCharge F ρ H = 15*H := by
  intro H
  have lo {h : ℝ} (hh : h ≤ H) : shellCharge F ρ h = 15*h := by
    unfold H at hh
    rw [shellCharge,max_eq_left (by linarith)]
    ring
  have hi {h : ℝ} (hh : H ≤ h) :
      shellCharge F ρ h = 15*h - ρ*(379/100*h - 996/1000*F) := by
    unfold H at hh
    rw [shellCharge,max_eq_right (by linarith)]
  refine ⟨?_,?_,lo le_rfl⟩
  · intro a ha b hb hab
    rw [lo ha,lo hb]
    linarith only [hab]
  intro a ha b hb hab
  rw [hi ha,hi hb]
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hab)]

theorem charge_at_peak {F ρ h s : ℝ} (hF : 0 ≤ F) (hl : 15 ≤ 379/100*ρ)
    (hh : h ≤ s) : shellCharge F ρ h ≤ min (15*s) (15*F/(379/100)) := by
  let H := 996/1000*F/(379/100)
  obtain ⟨ha,hb,hc⟩ := turning_point F ρ hl
  have hc' : shellCharge F ρ h ≤ 15*H := by
    rw [← hc]
    rcases le_total h H with h₁|h₁
    · exact ha.monotoneOn h₁ (show H ≤ H from le_rfl) h₁
    exact hb (show H ≤ H from le_rfl) h₁ h₁
  apply le_min
  · have hρ : 0 ≤ ρ := by linarith
    have h₁ := mul_nonneg hρ (sub_nonneg.mpr (le_max_left (996/1000*F) (379/100*h)))
    unfold shellCharge
    linarith only [hh,h₁]
  unfold H at hc'
  linarith only [hF,hc']

theorem margin_exact (b : Band) :
    let r := table b
    let Y := baseline r.τ
    margin r Y = 996/1000 * rate r.τ - wire r.τ * r.p -
      min (15 / (379/100)) (15 * 6000 / r.a) - max (Y-2100) 0 / r.a ∧
      90064/1000000 < margin r Y := by
  intro r Y
  rw [max_eq_left (sub_nonneg.mpr (table_Y_lower b))]
  exact ⟨rfl,(table_baseline b).2.2⟩

end
end Paper.DepthProof
