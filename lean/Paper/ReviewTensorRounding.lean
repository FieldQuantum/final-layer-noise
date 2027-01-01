import Paper.RoundingBridge

/-!
# Denominator cancellation in the conditional rounding estimate

The fallback at zero mass is any normalized law. The displayed steps
hold on a finite alphabet with the same constants as the binary case.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

section Normalize
variable {X : Type} [Fintype X]

def conditional (a fallback : X → ℝ) (s : X) :=
  if ∑ t, a t = 0 then fallback s else a s / ∑ t, a t

theorem conditional_spec {a f : X → ℝ} (ha : ∀ s, 0 ≤ a s)
    (hf : ∀ s, 0 ≤ f s) (hs : ∑ s, f s = 1) :
    (∀ s, 0 ≤ conditional a f s) ∧ (∑ s, conditional a f s) = 1 ∧
    ∀ s, (∑ t, a t) * conditional a f s = a s := by
  have hp := sum_nonneg (s := univ) fun s _ => ha s
  by_cases hz : ∑ t, a t = 0
  · simp only [conditional, hz, if_true, zero_mul]
    exact ⟨hf, hs, fun s => le_antisymm (ha s)
      ((single_le_sum (f := a) (fun t _ => ha t) (mem_univ s)).trans_eq hz)⟩
  · simp only [conditional, if_neg hz, ← sum_div]
    exact ⟨fun s => div_nonneg (ha s) hp, div_self hz, fun _ => mul_div_cancel₀ _ hz⟩

variable {a b P Q : X → ℝ}

theorem weighted_identity (ha : ∀ s, 0 ≤ a s) (hP : ∀ s, (∑ t, a t) * P s = a s)
    (Q : X → ℝ) :
    2 * (∑ t, a t) * tv P Q = ∑ s, |a s - (∑ t, a t) * Q s| := by
  rw [tv, show 2 * (∑ t, a t) * ((∑ s, |P s - Q s|) / 2) =
    (∑ t, a t) * ∑ s, |P s - Q s| by ring, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← hP s, ← mul_sub, abs_mul, abs_of_nonneg (sum_nonneg fun t _ => ha t)]

theorem weighted_triangle (a : X → ℝ) (hQ : ∀ s, 0 ≤ Q s)
    (hb : ∀ s, (∑ t, b t) * Q s = b s) :
    (∑ s, |a s - (∑ t, a t) * Q s|) ≤
    (∑ s, |a s - b s|) + |(∑ t, b t) - (∑ t, a t)| * (∑ s, Q s) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => (abs_sub_le _ (b s) _).trans ?_
  apply add_le_add le_rfl
  rw [← hb s, ← sub_mul, abs_mul, abs_of_nonneg (hQ s)]

theorem weighted_mass (a b : X → ℝ) (hQ : ∑ s, Q s = 1) :
    (∑ s, |a s - b s|) + |(∑ t, b t) - (∑ t, a t)| * (∑ s, Q s) ≤
      2 * ∑ s, |a s - b s| := by
  rw [hQ, mul_one, abs_sub_comm, ← sum_sub_distrib, two_mul]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

/-- The mass-weighted TV estimate remains valid when either total mass
vanishes. In particular no division by a true prefix mass is needed. -/
theorem cancellation {f g : X → ℝ} (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hf : ∀ s, 0 ≤ f s) (hf' : ∑ s, f s = 1)
    (hg : ∀ s, 0 ≤ g s) (hg' : ∑ s, g s = 1) :
    (∑ t, a t) * tv (conditional a f) (conditional b g) ≤ ∑ s, |a s - b s| := by
  obtain ⟨_, _, hP⟩ := conditional_spec ha hf hf'
  obtain ⟨hQ, hQ', hq⟩ := conditional_spec hb hg hg'
  have h := (weighted_triangle a hQ hq).trans (weighted_mass _ _ hQ')
  rw [← weighted_identity ha hP, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

end Normalize

theorem binary_joint {a b f g : Bool → ℝ} {ξ : ℝ} (ha : ∀ s, 0 ≤ a s)
    (hf : ∀ s, 0 ≤ f s) (hf' : ∑ s, f s = 1)
    (hg : ∀ s, 0 ≤ g s) (hg' : ∑ s, g s = 1)
    (he : ∀ s, |a s - b s| ≤ ξ) :
    (∑ t, a t) * tv (conditional a f) (conditional (fun s => max 0 (b s)) g) ≤ 2*ξ := by
  refine (cancellation ha (fun _ => le_max_left _ _) hf hf' hg hg').trans ?_
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (FinalLayer.clip_error (ha _) (he _))
    (FinalLayer.clip_error (ha _) (he _))

open Paper.Circuit Paper.Sampler

variable {L : ℕ} {ε ξ : ℝ}

theorem record_count (T : Finset (Site L)) (w : ℕ) (hξ : 0 ≤ ξ) :
    (∑ i ∈ T, (2:ℝ)^(retainedWindow T w i).card * (2*ξ)) ≤
      2 * ↑(L*L) * (2:ℝ)^(L*L) * ξ := by
  have hc (S : Finset (Site L)) : S.card ≤ L*L := by simpa [Site] using card_le_univ S
  calc
    _ ≤ ∑ _i ∈ T, (2:ℝ)^(L*L) * (2*ξ) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (hc _)
    _ ≤ ↑(L*L) * ((2:ℝ)^(L*L) * (2*ξ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc T)) (by positivity)
    _ = _ := by ring

theorem record_budget (hL : 0 < L) (hε : 0 ≤ ε) (T : Finset (Site L)) (w : ℕ) :
    let ξ := ε / (8 * ↑(L*L) * 2^(L*L))
    (∑ i ∈ T, (2:ℝ)^(retainedWindow T w i).card * (2*ξ)) ≤ ε/4 := by
  intro ξ
  refine (record_count T w (show 0 ≤ ξ by unfold ξ; positivity)).trans_eq ?_
  unfold ξ
  field_simp
  ring

end
end Paper.ReviewTensor
