import FinalLayer.Masks

/-! Conditional passage from block comparisons to the full sampling bound. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

theorem trials_affine (p A u : ℝ) (h : ℕ) (f : ℕ → ℝ) :
    trials p h (fun k => A * (u + f k)) = A * (u + trials p h f) := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    rw [trials, trials, ih f, ih (fun k => f (k+1))]
    ring

def SiteInput (A lam β η γ : ℝ) (N w h : ℕ) (Δ : ℝ) : Prop :=
  Δ ≤ A * (exp (-lam*w) + exp (-β*h)) ∨
    ∃ F : ℕ → ℕ → ℕ → ℝ,
      (∀ k ≤ h, Comparison (F k) (min k w) A (exp (-lam*w)) (exp (-β))
          (1-η) (η/((1+exp (-β))/2))) ∧
      Δ ≤ trials (1-(1-γ)^N) h (fun k => F k (min k w) 0)

theorem prediction_bound {β lam η₀ ρ D : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hη₀ : 0 < η₀) (hr : 0 < ρ) (hD : 0 < D) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ η₀ ∧ 0 < c ∧
      ∀ (A γ Δ : ℝ) (n N w h : ℕ), 0 ≤ A → 0 ≤ γ → γ ≤ 1 →
        (w : ℝ) ≤ D*N → (n : ℝ) ≤ D*N^2 → ρ*N ≤ h →
        SiteInput A lam β η γ N w h Δ →
        Δ ≤ 3*A * (exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨η, κ, hη, hη', hk, hbridge⟩ := block_to_site hβ hlam hη₀
  let c := min (lam/2) (min κ (min (β*ρ/D) ((1-exp (-κ))*ρ/2/D)))
  have ht : 0 < 1-exp (-κ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hc : 0 < c := by unfold c; positivity
  have hl : c ≤ lam/2 := min_le_left _ _
  have hk' : c ≤ κ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu : c ≤ min (β*ρ/D) ((1-exp (-κ))*ρ/2/D) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have htop := (le_div_iff₀ hD).mp (hu.trans (min_le_left _ _))
  have hrate := (le_div_iff₀ hD).mp (hu.trans (min_le_right _ _))
  refine ⟨η, c, hη, hη', hc, ?_⟩
  intro A γ Δ n N w h hA h0 h1 hw hn hh hs
  have he : ∀ t : ℝ, c ≤ t → exp (-t*w) ≤ exp (-c*w) := by
    intro t hx
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) (by positivity))
  have hscale : A * (3*exp (-c*w) + exp (-c*(n*γ))) ≤
      3*A * (exp (-c*w) + exp (-c*(n*γ))) := by
    nlinarith [mul_nonneg hA (exp_pos (-c*(n*γ))).le]
  apply le_trans _ hscale
  rcases hs with hs | ⟨F, hF, hΔ⟩
  · have hcomp : c*w ≤ β*h := by
      calc
        _ ≤ c*(D*N) := mul_le_mul_of_nonneg_left hw hc.le
        _ = c*D*N := (mul_assoc _ _ _).symm
        _ ≤ β*ρ*N := mul_le_mul_of_nonneg_right htop (by positivity)
        _ = β*(ρ*N) := mul_assoc _ _ _
        _ ≤ β*h := mul_le_mul_of_nonneg_left hh hβ.le
    have heb : exp (-β*h) ≤ exp (-c*w) := by rw [exp_le_exp]; linarith
    apply hs.trans
    apply mul_le_mul_of_nonneg_left _ hA
    linarith [he lam (by linarith), exp_pos (-c*w), exp_pos (-c*(n*γ))]
  · obtain ⟨hp, hp'⟩ := success_bounds h0 h1 N
    have hmask := mask_tail h0 h1 hk hr.le hc.le hk' hrate hw hn hh
    have hrow := trials_mono hp hp' h (fun k hkh =>
      hbridge A (min k w) w (F k) hA (min_le_right _ _) (hF k hkh))
    rw [trials_affine] at hrow
    apply (hΔ.trans hrow).trans
    apply mul_le_mul_of_nonneg_left _ hA
    linarith [he (lam/2) hl]

theorem conditional_sampling {β lam η₀ ρ D : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hη₀ : 0 < η₀) (hr : 0 < ρ) (hD : 0 < D) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ η₀ ∧ 0 < c ∧
      ∀ (B γ err : ℝ) (n N w h : ℕ) (e : ℕ → ℝ), 0 ≤ B → 0 ≤ γ → γ ≤ 1 →
        (w : ℝ) ≤ D*N → (n : ℝ) ≤ D*N^2 → ρ*N ≤ h →
        err ≤ (∑ i ∈ range n, e i) / 2 →
        (∀ i < n, SiteInput (B*(n:ℝ)^2) lam β η γ N w h (e i)) →
        err ≤ (3*B/2)*(n:ℝ)^3 * (exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨η, c, hη, hη', hc, step⟩ := prediction_bound hβ hlam hη₀ hr hD
  refine ⟨η, c, hη, hη', hc, ?_⟩
  intro B γ err n N w h e hB h0 h1 hw hn hh hybrid H
  have hsum := sum_le_sum (s := range n) (fun i hi =>
    step (B*(n:ℝ)^2) γ (e i) n N w h (by positivity) h0 h1 hw hn hh (H i (mem_range.mp hi)))
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  apply hybrid.trans
  apply (div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

end
end FinalLayer
