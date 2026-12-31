import Paper.NewBandSmall
import Paper.NewMethodsSweep

/-!
# Basic error from the one-loss expansion alone

The pre-band derivation combines the two halves of the physical sweep
at a single depth-dependent rate. It uses the literal S3 estimate and
its sufficient threshold. The separate grouped argument at depth 550
is available as NewMethods.basic_site.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {D d : ℕ} {lam β : ℝ}

/-- Uniform over admissible partitions, masks, bases and targets. -/
theorem uniform (hD : 1 ≤ D) (hl : 0 < lam) (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {L N d w : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D} {H γ : ℝ}
    {W : Site L → Gate Qubit} {i : Site L},
    Whole G σ d w W i H lam (exp (-β)) → Cyclic σ → 4 ≤ d → 16*D ≤ L →
    4*w ≤ L → 0 ≤ H → 0 ≤ γ → γ ≤ 1 →
    mean σ d w W γ i ≤ H*(3*exp (-c*w) + exp (-c*((L:ℝ)^2*γ))) := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨r,η,hr,_,hη,hη',hu,hpay,ha,ha'⟩ :=
    parameters (M := D^2) (by positivity) (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)) hl
  obtain ⟨c,hc,hs⟩ := NewMethods.sweep hD' hl hb ((exp_pos _).le.trans ha) ha'
  refine ⟨c,hc,?_⟩
  intro L N d w σ G H γ W i h hσ hd hbig hw hH h₀ h₁
  obtain ⟨he,ht⟩ := hs (L := L) (w := w) (by omega) h₀ h₁
  rcases le_or_gt (2*(i.1.val+1)) L with ht' | ht'
  · obtain ⟨hk,hbnd⟩ := early_mean h hbig ht' h₀ h₁
    have hs' := he _ (by exact_mod_cast hk)
    rw [← exp_nat_mul,mul_comm _ (-β)] at hbnd
    refine hbnd.trans (mul_le_mul_of_nonneg_left (hs'.trans ?_) hH)
    linarith only [exp_pos (-c*w),exp_pos (-c*((L:ℝ)^2*γ))]
  · obtain ⟨hk,hbnd⟩ := late_mean h hσ hd hbig ht' hw h₀ h₁ hu
      ((exp_pos _).trans hr) hη.le hη'.le hH hl hpay
    have hs' := ht _ N (by exact_mod_cast (grid_bounds G).2) (by exact_mod_cast hk)
    exact hbnd.trans (mul_le_mul_of_nonneg_left hs' hH)

private theorem pack {L w : ℕ} {x γ c : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hw : 4*w ≤ L) (hx : x ≤ 2)
    (h : 16*D ≤ L → x ≤ 64 * (↑(L*L):ℝ)^2 *
      (3*exp (-c*w) + exp (-c*((L:ℝ)^2*γ)))) :
    let n := (↑(L*L):ℝ)
    x ≤ (192 + 2*exp (c*(16*D))) * n^2 * (exp (-c*w) + exp (-c*(n*γ))) := by
  intro n
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ L*L from Nat.mul_pos hL hL)
  have hn' : 1 ≤ n^2 := one_le_pow₀ hn
  have he : 0 < exp (-c*(n*γ)) := exp_pos _
  have hf : 0 < exp (-c*w) := exp_pos _
  by_cases hbig : 16*D ≤ L
  · have hnL : (L:ℝ)^2 = n := by simp [n,pow_two]
    specialize h hbig
    rw [hnL] at h
    refine h.trans ?_
    calc
      _ ≤ 192*n^2*(exp (-c*w)+exp (-c*(n*γ))) := by
        change 64*n^2*(3*exp (-c*w)+exp (-c*(n*γ))) ≤ _
        linarith only [mul_pos (zero_lt_one.trans_le hn') he]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hm : (w:ℝ) ≤ 16*D := by exact_mod_cast (show w ≤ 16*D by omega)
    have hk : 1 ≤ exp (c*(16*D)) * exp (-c*w) := by
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hm hc.le]
    refine hx.trans ?_
    calc
      (2:ℝ) ≤ 2*exp (c*(16*D))*1*exp (-c*w) := by linarith only [hk]
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_left (by norm_num)
        · exact le_add_of_nonneg_right he.le

/-- The per-target bound of SM 1725 from the physical S3 tiling,
including both endpoint mask rates and all small lattices. -/
theorem sweep (hd : Local.threshold ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {L w : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}, Cyclic σ → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
    ∀ (W : Site L → Gate Qubit) (i : Site L),
      let n := (↑(L*L):ℝ)
      mean σ d w W γ i ≤ C*n^2*(exp (-c*w) + exp (-c*(n*γ))) := by
  let D := 40*d*CoarseGrid.K_of_d d
  have hd' := Local.depth_large hd
  have hK := CoarseGrid.K_of_d_pos (show 1 ≤ d by omega)
  have hD : 1 ≤ D := by unfold D; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb : 0 < NewSingle.beta d := by linarith only [NewSingle.beta_ge_two hd]
  obtain ⟨c,hc,hu⟩ := uniform hD (NewSingle.decay_pos hd) hb
  refine ⟨192 + 2*exp (c*(16*D)),c,by linarith only [exp_pos (c*(16*D))],hc,?_⟩
  intro L w σ γ hσ hw h₀ h₁ W i
  have hL : 1 ≤ L := by have := i.1.isLt; omega
  have hw' : 4*w ≤ L := by omega
  refine pack (D := D) hc hL hw' (mean_le_two h₀ h₁ σ d w W i) ?_
  intro hbig
  exact hu (whole hσ (by omega) hd W i w) hσ (by omega) hbig hw' (by positivity) h₀ h₁

end
end Paper.NewBand
