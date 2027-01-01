import Paper.Seeded.Readout

/-!
# Common erasures followed by mask-dependent stochastic kernels

The kernel takes the full retained string. In particular, an additional
replacement is applied after the retained draw and cannot change a later
conditional in that draw. This file is independent of the POVM reduction.
-/

set_option autoImplicit false
namespace Paper.Seeded.ProductLaw
open Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.GatePrecision Paper.Seeded.FinitePrecision
open Paper.Seeded.MainTheorems Paper.Seeded.IntegerQuery

noncomputable section
variable {L d : ℕ} {g : ℝ}

abbrev Post (L : ℕ) := ∀ S : Finset (Site L),
  (↥(univ \ S) → Bool) → (Site L → Bool) → ℝ

def mix (g : ℝ) (K : Post L) (law : ∀ T : Finset (Site L), (↥T → Bool) → ℝ) :=
  push (fun S => maskWeight g S) (fun S => push (law (univ \ S)) (K S))

def ideal (g : ℝ) (K : Post L) (U : Gates L d) :=
  mix g K (marginalDist (circuitBorn L d U))

def draws (g : ℝ) (K : Post L) (w b : ℕ) (U : Gates L d) :=
  mix g K (seedLaw U w (L*L+b) b)

theorem mask_pos (hg : 0 ≤ g) (hg' : g ≤ 1) (S : Finset (Site L)) :
    0 ≤ maskWeight g S :=
  mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _)

theorem mask_sum (L : ℕ) (g : ℝ) : ∑ S : Finset (Site L), maskWeight g S = 1 := by
  rw [← powerset_univ, mask_normalized]

variable {K J : Post L}

theorem conditional (hK : ∀ S, Stochastic (K S))
    {law : ∀ T : Finset (Site L), (↥T → Bool) → ℝ}
    (hn : ∀ T z, 0 ≤ law T z) (hs : ∀ T, ∑ z, law T z = 1) :
    Stochastic (fun S => push (law (univ \ S)) (K S)) := by
  constructor
  · exact fun S x => sum_nonneg fun z _ => mul_nonneg (hn _ z) ((hK S).1 z x)
  · intro S
    unfold push
    rw [sum_comm]
    simp_rw [← mul_sum, (hK S).2, mul_one, hs]

theorem normalized (hg : 0 ≤ g) (hg' : g ≤ 1) (hK : ∀ S, Stochastic (K S))
    {law : ∀ T : Finset (Site L), (↥T → Bool) → ℝ}
    (hn : ∀ T z, 0 ≤ law T z) (hs : ∀ T, ∑ z, law T z = 1) :
    (∀ x, 0 ≤ mix g K law x) ∧ ∑ x, mix g K law x = 1 := by
  obtain ⟨hp,ht⟩ := conditional hK hn hs
  constructor
  · exact fun x => sum_nonneg fun S _ => mul_nonneg (mask_pos hg hg' S) (hp S x)
  · unfold mix
    rw [show ∀ (p : Finset (Site L) → ℝ) (f : Finset (Site L) → (Site L → Bool) → ℝ),
        (∑ x, push p f x) = ∑ S, p S * ∑ x, f S x from by
          intro p f
          unfold push
          rw [sum_comm]
          simp_rw [mul_sum]]
    simp_rw [ht, mul_one, mask_sum]

theorem ideal_prob (hg : 0 ≤ g) (hg' : g ≤ 1) (hK : ∀ S, Stochastic (K S))
    (U : Gates L d) :
    (∀ x, 0 ≤ ideal g K U x) ∧ ∑ x, ideal g K U x = 1 :=
  normalized hg hg' hK (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U))
    (sampler_marginalDist_sum_one (circuitBorn_sum L d U))

theorem draws_prob (hg : 0 ≤ g) (hg' : g ≤ 1) (hK : ∀ S, Stochastic (K S))
    (w b : ℕ) (U : Gates L d) :
    (∀ x, 0 ≤ draws g K w b U x) ∧ ∑ x, draws g K w b U x = 1 := by
  unfold draws
  exact normalized hg hg' hK
    (fun T z => by rw [seedLaw_eq]; exact WindowRule.law_nonneg _ _ _ _)
    (fun T => by rw [seedLaw_eq]; exact WindowRule.law_sum_one _ _ _)

theorem measurable_ideal (g : ℝ) (K : Post L) (x : Site L → Bool) :
    Measurable (fun U : Gates L d => ideal g K U x) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Finset.measurable_sum _ fun _ _ => Measurable.mul
      (Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable)
      measurable_const)

theorem measurable_draws (g : ℝ) (K : Post L) (w b : ℕ) (x : Site L → Bool) :
    Measurable (fun U : Gates L d => draws g K w b U x) := by
  unfold draws mix push
  simp_rw [seedLaw_eq]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Finset.measurable_sum _ fun z _ => (measurable_rule _ _ _ _ z).mul measurable_const)

/-- TV cost of rounding a shared mask and one final binary output per site.
Both postprocessing kernels receive exactly the same retained record. -/
theorem rounding (hg : 0 ≤ g) (hg' : g ≤ 1) (hK : ∀ S, Stochastic (K S))
    (w b : ℕ) (U : Gates L d)
    (he : ∀ S z, tv (K S z) (J S z) ≤ (Fintype.card (Site L):ℝ) * (1 / 2^b)) :
    tv (draws g K w b U) (draws (down b g) J w b U) ≤
      (↑(L*L):ℝ) * (1/2^b + 1/2^b) := by
  let law := seedLaw U w (L * L + b) b
  have hn (T : Finset (Site L)) (z : ↥T → Bool) : 0 ≤ law T z := by
    unfold law
    rw [seedLaw_eq]
    exact WindowRule.law_nonneg _ _ _ _
  have hs (T : Finset (Site L)) : ∑ z, law T z = 1 := by
    unfold law
    rw [seedLaw_eq]
    exact WindowRule.law_sum_one _ _ _
  have hfill (S : Finset (Site L)) :
      tv (push (law (univ \ S)) (K S)) (push (law (univ \ S)) (J S)) ≤
        Fintype.card (Site L) * (1/2^b : ℝ) := by
    refine (tv_mix (hn _) (K S) (J S)).trans
      ((sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (he S z) (hn _ z)).trans ?_)
    rw [← sum_mul, hs, one_mul]
  obtain ⟨ha,ha',hae⟩ := down_bounds b hg
  have hgn := fun S : Finset (Site L) => mask_pos ha (ha'.trans hg') S
  refine (tv_triangle _ (draws (down b g) K w b U) _).trans ?_
  rw [← show Fintype.card (Site L) = L * L by simp [Site], mul_add]
  refine add_le_add ((tv_push _ _ (conditional hK hn hs)).trans
    ((Readout.mask_tv ha ha' hg').trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hae) (Nat.cast_nonneg _)))) ?_
  refine (tv_mix hgn (fun S => push (law (univ \ S)) (K S))
    (fun S => push (law (univ \ S)) (J S))).trans ?_
  refine (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hfill S) (hgn S)).trans ?_
  rw [← sum_mul, mask_sum, one_mul]

theorem bound (hg : 0 ≤ g) (hg' : g ≤ 1) (hK : ∀ S, Stochastic (K S))
    (w b : ℕ) (U : Gates L d)
    (he : ∀ S z, tv (K S z) (J S z) ≤ (Fintype.card (Site L):ℝ) * (1 / 2^b)) :
    tv (ideal g K U) (draws (down b g) J w b U) ≤
      roundedTV L d w b g U + (↑(L*L):ℝ) * (1/2^b + 1/2^b) := by
  refine (tv_triangle _ (draws g K w b U) _).trans
    (add_le_add ?_ (rounding hg hg' hK w b U he))
  have h := tv_readout (mask_pos (L:=L) hg hg')
    (fun S => marginalDist (circuitBorn L d U) (univ \ S))
    (fun S => seedLaw U w (L*L+b) b (univ \ S)) K hK
  simp_rw [seedLaw_eq] at h
  unfold draws mix
  simp_rw [seedLaw_eq]
  exact h

end
end Paper.Seeded.ProductLaw
