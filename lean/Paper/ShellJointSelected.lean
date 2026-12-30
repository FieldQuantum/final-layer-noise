import Paper.ShellJointHits

/-!
# Selecting a separated parity class for the shell test

The signed exponent is averaged over all four classes before dropping the
other hits. This remains valid when a center contributes a positive cost.
-/
set_option autoImplicit false
namespace Paper.ShellJoint

open Finset Real MeasureTheory FinalLayer
open scoped Classical
noncomputable section

def parity (v : Point) : Fin 2 × Fin 2 :=
  (⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨v.2 % 2, Nat.mod_lt _ (by decide)⟩)

theorem parity_separates {v w : Point} (hne : v ≠ w)
    (he : parity v = parity w) : ¬touch v w := by
  have hr : v.1 % 2 = w.1 % 2 := congrArg Fin.val (congrArg Prod.fst he)
  have hc : v.2 % 2 = w.2 % 2 := congrArg Fin.val (congrArg Prod.snd he)
  intro ht
  unfold touch at ht
  exact hne (Prod.ext (by omega) (by omega))

theorem choose_class (x : ℝ) (U : Finset Point) (A : Point → Finset ℕ) :
    ∃ V ⊆ U, (∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w) ∧
      (∑ v ∈ V, weight x A v) ≤
        x/16 * (4400*(U.card:ℝ) - 15*((hits U A).card:ℝ)) := by
  let V (c : Fin 2 × Fin 2) := U.filter fun v => parity v = c
  let F (c : Fin 2 × Fin 2) := ∑ v ∈ V c, weight x A v
  obtain ⟨c, _, hmin⟩ := exists_min_image univ F univ_nonempty
  refine ⟨V c, filter_subset _ _, ?_, ?_⟩
  · intro v hv w hw hne
    exact parity_separates hne ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  · have hall : (∑ _ : Fin 2 × Fin 2, F c) ≤ ∑ v ∈ U, weight x A v :=
      (sum_le_sum hmin).trans_eq (sum_fiberwise U parity (weight x A))
    have hs : (∑ v ∈ U, weight x A v) =
        x/4 * (4400*(U.card:ℝ) - 15*((hits U A).card:ℝ)) := by
      simp only [weight, hits, card_sigma, Nat.cast_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    rw [hs, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at hall
    change F c ≤ _
    push_cast at hall
    linarith

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}
  {N : ℕ} {Q : Point → ℕ → Finset I} {x : ℝ} {V U : Finset Point}
  {A : Point → Finset ℕ} {Z : Point → Finset I} {D : Finset I}

/-- A miss at every selected center is implied by the common miss set D.
The remaining averages contract even if they overlap. -/
theorem selected_norm (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (hV : V ⊆ grid N) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (hZ : ∀ v ∈ V, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a)
    (hD : ∀ v ∈ V, Z v ⊆ D) :
    avgNorm ν (pick m (fun S => test Q (hits V A) S ∧ Disjoint D S)) ≤
      exp (∑ v ∈ V, oneWeight x A v) := by
  let P := fun S : Finset I =>
    ∀ v ∈ V, (∀ a ∈ A v, ¬Disjoint (Q v a) S) ∧ Disjoint (Z v) S
  have he (S : Finset I) :
      (test Q (hits V A) S ∧ Disjoint D S) ↔ P S ∧ Disjoint D S := by
    rw [test_iff]
    exact ⟨fun ⟨h,h'⟩ => ⟨fun v hv => ⟨h v hv, h'.mono_left (hD v hv)⟩, h'⟩,
      fun ⟨h,h'⟩ => ⟨fun v hv => (h v hv).1, h'⟩⟩
  rw [exp_sum]
  refine (pick_contract hf D he).trans ?_
  convert hc V hV hsep A hA Z hZ using 2
  funext u S
  by_cases h : P S <;> simp only [pick, scaleCoeff, P] at * <;> simp [h]

theorem selected_assignment (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x) (i j : I)
    (hV : V ⊆ grid N) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (hZ : ∀ v ∈ V, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a)
    (hD : ∀ v ∈ V, Z v ⊆ D) (f : Hit → Bool) :
    charge ν m i j (fun p => Disjoint D (occupied p) ∧
      ∀ e ∈ hits V A, assigned Q e (f e) p) ≤
      8 * exp (∑ v ∈ V, weight x A v) := by
  have he' := funext fun p => propext (assignment_factor Q V A f D p)
  rw [he', ← assignment_weight x V A f]
  refine charge_tensor
    (P := fun S => test Q (hits V (leftHits A f)) S ∧ Disjoint (D ∪ leftMiss Q V A f) S)
    (Q := fun S => test Q (hits V (rightHits A f)) S ∧ Disjoint D S)
    (a := ∑ v ∈ V, oneWeight x (leftHits A f) v)
    (b := ∑ v ∈ V, oneWeight x (rightHits A f) v)
    hf i j ?_ ?_
  · exact selected_norm (A := leftHits A f) (D := D ∪ leftMiss Q V A f) hf hc hV hsep
      (fun v hv => (filter_subset _ _).trans (hA v hv)) hZ
      (fun v hv => (hD v hv).trans subset_union_left)
  · exact selected_norm (A := rightHits A f) hf hc hV hsep
      (fun v hv => (filter_subset _ _).trans (hA v hv)) hZ hD

theorem selected_cost (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x) (i j : I)
    (hV : V ⊆ grid N) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (hZ : ∀ v ∈ V, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a)
    (hD : ∀ v ∈ V, Z v ⊆ D) :
    charge ν m i j (fun p => test Q (hits V A) (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^(hits V A).card * (8 * exp (∑ v ∈ V, weight x A v)) := by
  have he : (fun p => test Q (hits V A) (occupied p) ∧ Disjoint D (occupied p)) =
      (fun p => Disjoint D (occupied p) ∧
        ∀ e ∈ hits V A, ∃ b ∈ (univ : Finset Bool), assigned Q e b p) := by
    funext p
    simp only [test, assignment_iff, and_comm]
  rw [he, show (2:ℝ) = ((univ : Finset Bool).card:ℝ) by simp]
  apply (charge_signed hf i j).assign (hits V A) univ _ (assigned Q)
    (fun e _ a _ b _ p => assignment_unique Q e p)
  intro f _
  exact selected_assignment hf hc i j hV hsep hA hZ hD f

/-- Both assignments and the direct signed expansion cost two per hit.
Here all counts are the actual counts for this single choice of first misses. -/
theorem all_hits (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x) (i j : I)
    (hU : U ⊆ grid N)
    (hA : ∀ v ∈ U, A v ⊆ Icc 1 6000)
    (hZ : ∀ v ∈ U, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a)
    (hD : ∀ v ∈ U, Z v ⊆ D) :
    charge ν m i j (fun p => test Q (hits U A) (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^(hits U A).card * (8 * exp
        (x/16 * (4400*(U.card:ℝ) - 15*((hits U A).card:ℝ)))) := by
  obtain ⟨V,hV,hsep,hweight⟩ := choose_class x U A
  let F := hits V A
  let E := hits U A
  have hFE : F ⊆ E := sigma_mono hV (fun _ => Subset.rfl)
  let G := fun p : SupportPair I => test Q F (occupied p)
  have he (p : SupportPair I) :
      (test Q E (occupied p) ∧ Disjoint D (occupied p)) ↔
      G p ∧ Disjoint D (occupied p) ∧ test Q (E \ F) (occupied p) := by
    constructor
    · rintro ⟨ht, hd⟩
      exact ⟨fun e he => ht e (hFE he), hd, fun e he => ht e (mem_sdiff.mp he).1⟩
    · rintro ⟨hp,hd,ht⟩
      refine ⟨?_,hd⟩
      intro e he
      by_cases h : e ∈ F
      · exact hp e h
      · exact ht e (mem_sdiff.mpr ⟨he,h⟩)
  have hbound (D' : Finset I) (hd : D ⊆ D') :
      charge ν m i j (fun p => G p ∧ Disjoint D' (occupied p)) ≤
        2^F.card * (8 * exp (∑ v ∈ V, weight x A v)) :=
    selected_cost hf hc i j (hV.trans hU) hsep (fun v hv => hA v (hV hv))
      (fun v hv => hZ v (hV hv)) (fun v hv => (hD v (hV hv)).trans hd)
  rw [show (fun p => test Q (hits U A) (occupied p) ∧ Disjoint D (occupied p)) =
    (fun p => G p ∧ Disjoint D (occupied p) ∧ test Q (E \ F) (occupied p))
    from funext fun p => propext (he p)]
  refine (extra_hits (charge_signed hf i j) Q (E \ F) G D hbound).trans ?_
  rw [← mul_assoc, ← pow_add, card_sdiff_add_card_eq_card hFE]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hweight)
    (by norm_num)) (by positivity)

end
end Paper.ShellJoint
