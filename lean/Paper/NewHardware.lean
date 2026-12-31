import Paper.EmpiricalCalibrationTable

/-!
# Calibrated asymmetric readout in arXiv SM 2867–2900

A directional error pair determines the discard rate uniquely, including
the endpoint where no replacement occurs. The error bars and device records
are inputs to the model. For fixed faults and masks, restoring the discarded
bits preserves TV. Forgetting the faults and masks then gives an inequality.
-/

set_option autoImplicit false
namespace Paper.NewHardware
open Finset FinalLayer Paper.Heterogeneous Paper.Empirical Paper.Empirical.Patch
open Paper.Empirical.USTC Paper.Circuit Paper.Sampler Paper.ObservableMean
noncomputable section

/-- The second kernel parameter is the probability of reporting zero.
The article reports the complementary probability of reporting one. -/
theorem discard_unique {e₀ e₁ γ q : ℝ}
    (h₀ : localKernel γ q false true = e₀) (h₁ : localKernel γ q true false = e₁) :
    γ = e₀ + e₁ ∧ (γ ≠ 0 → 1 - q = e₀ / (e₀ + e₁)) := by
  simp [localKernel, bit] at h₀ h₁
  have he : γ = e₀ + e₁ := by linarith
  refine ⟨he, fun h => ?_⟩
  rw [← he, eq_div_iff h, mul_comm]
  exact h₀

/-- This particular scheme of retaining or replacing realizes exactly
the assignment channels whose off-diagonal rates sum to at most one. -/
theorem discard_iff (e₀ e₁ : ℝ) :
    (∃ γ q : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
      localKernel γ q false true = e₀ ∧ localKernel γ q true false = e₁) ↔
    0 ≤ e₀ ∧ 0 ≤ e₁ ∧ e₀ + e₁ ≤ 1 := by
  constructor
  · rintro ⟨γ,q,hγ,hq,h₀,h₁⟩
    have h := (local_stochastic hγ hq).1
    exact ⟨h₀ ▸ h false true, h₁ ▸ h true false, (discard_unique h₀ h₁).1 ▸ hγ.2⟩
  · rintro ⟨h₀,h₁,hs⟩
    have hq := (assignment_bounds (e₀ := fun _ : Unit => e₀) (e₁ := fun _ => e₁)
      (fun _ => ⟨h₀,h₁,hs⟩) ()).2
    obtain ⟨_,a,b,_⟩ := assignment_spec h₀ h₁ hs
    exact ⟨e₀+e₁, 1-e₀/(e₀+e₁), ⟨add_nonneg h₀ h₁,hs⟩, hq, a, b⟩

/-- Membership only checks the input domain. No hypothesis about the
order in which the two directional records were paired is needed. -/
def Calibrated (e₀ e₁ : ℝ) : Prop :=
  (e₀ ∈ values e0_31 1 ∧ e₁ ∈ values e1_31 1) ∨
  (e₀ ∈ values e0_83 1 ∧ e₁ ∈ values e1_83 1) ∨
  (e₀ = 0.013 ∧ e₁ = 0.013) ∨
  (e₀ = 1/10000 ∧ e₁ = 1/10000) ∨ (e₀ = 0 ∧ e₁ = 0)

theorem admissible {e₀ e₁ : ℝ} (h : Calibrated e₀ e₁) :
    0 ≤ e₀ ∧ 0 ≤ e₁ ∧ e₀ + e₁ ≤ 1 := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,_,_,p,q,_⟩ := rates31
    exact assignment_valid p q a b
  · obtain ⟨_,_,_,p,q,_⟩ := rates83
    exact assignment_valid p q a b
  all_goals norm_num

variable {R : Type} [DecidableEq R] [Fintype R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ}

/-- A fixed mask is a TV isometry for arbitrary site biases, even when
a replaced bit is deterministic. Restriction recovers every retained bit. -/
theorem restore_isometry {q : Rates V} (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (S : Mask V) (P Q : (∀ r, ↥(keep S r) → Bool) → ℝ) :
    tv (push P (restore q S)) (push Q (restore q S)) = tv P Q := by
  have h (y : Outcome V) :
      |push P (restore q S) y - push Q (restore q S) y| =
        push (fun z => |P z - Q z|) (restore q S) y := by
    rw [restore_value, restore_value, restore_value, ← sub_mul, abs_mul]
    have hp : 0 ≤ ∏ r, ∏ i ∈ S r, bit (q r i) (y r i) := by
      refine prod_nonneg fun r _ => prod_nonneg fun i _ => ?_
      unfold bit
      split
      · exact sub_nonneg.mpr (hq r i).2
      · exact (hq r i).1
    rw [abs_of_nonneg hp]
  unfold tv
  simp_rw [h, push]
  rw [sum_comm]
  simp_rw [← mul_sum, (restore_stochastic hq S).2, mul_one]

/-- The conditional shortfall measures TV even after filling the bits.
After mixing we have an upper bound for the two modeled output laws. -/
theorem calibrated_bound {Ω : Type} [Fintype Ω] {u : Ω → ℝ} (hu : ∀ a, 0 ≤ u a)
    (gs : Ω → List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (e₀ e₁ : Rates V)
    (h : ∀ r i, Calibrated (e₀ r i) (e₁ r i)) (w : ℕ) :
    let γ := fun r => discard (e₀ r) (e₁ r)
    let q := fun r => fillZero (e₀ r) (e₁ r)
    tv (push u (fun a => target (gs a) γ q)) (push u (fun a => sample (gs a) loc γ q w)) ≤
      mean u (fun a => estimate (gs a) loc γ w) ∧
    ∀ a S, mean (proposed (gs a) loc (keep S) w)
      (shortfall (exactLaw (gs a) (keep S)) (proposed (gs a) loc (keep S) w)) =
      tv (push (exactLaw (gs a) (keep S)) (restore q S))
        (push (proposed (gs a) loc (keep S) w) (restore q S)) := by
  intro γ q
  have hv := fun r i => admissible (h r i)
  have hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1 :=
    fun r i => (assignment_bounds (hv r) i).2
  refine ⟨estimate_bound hu gs loc e₀ e₁ hv w, fun a S => ?_⟩
  rw [conditional_mean, restore_isometry hq]

end
end Paper.NewHardware
