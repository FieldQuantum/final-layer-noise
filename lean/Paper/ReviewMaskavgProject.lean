import Paper.ReviewMaskavgAxes

/-!
# S4. Outcome sums for an arbitrary subset of ignored axes
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {m : ℕ} {A : AxisLaw μ} {g h : Cube m α → ℝ}

def fiber (R : Finset (Fin m)) (s : Bits m) : Finset (Bits m) :=
  univ.filter fun t => ∀ i ∉ R, t i = s i

theorem mem_fiber {R : Finset (Fin m)} {s t : Bits m} :
    t ∈ fiber R s ↔ ∀ i ∉ R, t i = s i := by simp [fiber]

theorem fiber_insert (s : Bits m) {R : Finset (Fin m)} {i : Fin m} (hi : i ∉ R) :
    Disjoint (fiber R s) (fiber R (toggle i s)) ∧
      fiber (insert i R) s = fiber R s ∪ fiber R (toggle i s) := by
  constructor
  · refine disjoint_left.mpr fun t ht ht' => ?_
    have he := (mem_fiber.mp ht i hi).symm.trans (mem_fiber.mp ht' i hi)
    cases hs : s i <;> simp [toggle,hs] at he
  ext t
  rw [mem_union,mem_fiber,mem_fiber,mem_fiber]
  constructor
  · intro ht
    by_cases h : t i = s i
    · left
      intro j hj
      by_cases he : j = i
      · exact he ▸ h
      exact ht j (by simp [he,hj])
    · right
      intro j hj
      by_cases he : j = i
      · subst j; cases h₁ : t i <;> cases h₂ : s i <;> simp_all [toggle]
      simp only [toggle,Function.update_of_ne he]
      exact ht j (by simp [he,hj])
  · intro ht j hj
    simp only [mem_insert,not_or] at hj
    rcases ht with ht | ht
    · exact ht j hj.2
    · simpa [toggle,hj.1] using ht j hj.2

theorem signs_two (hg : AffineAxes A g) (x : Cube m α) (s : Bits m) (i : Fin m) :
    g (orient A s x) + g (orient A (toggle i s) x) =
      2 * midpoint A g i (orient A s x) := by
  have h := toggle_score hg x s i
  unfold score at h
  field_simp at h
  apply mul_right_cancel₀ (show (2:ℝ)^m ≠ 0 by positivity)
  exact h.trans (by ring)

variable [IsProbabilityMeasure μ]

theorem signs_sum (hg : AffineAxes A g) (R : Finset (Fin m)) (x : Cube m α)
    (s : Bits m) : (∑ t ∈ fiber R s, g (orient A t x)) =
      2 ^ R.card * project A g R (orient A s x) := by
  induction R using Finset.induction generalizing s with
  | empty =>
    have hf : fiber ∅ s = {s} := by ext t; simp [mem_fiber,funext_iff]
    simp [hf,project_empty]
  | @insert i R hi ih =>
    obtain ⟨hd,he⟩ := fiber_insert s hi
    rw [he,sum_union hd,ih,ih,← mul_add,signs_two (affine_project hg R),project_insert hi,
      card_insert_of_not_mem hi,pow_succ,mul_assoc]

theorem project_independent (hg : AffineAxes A g) (R : Finset (Fin m)) (x : Cube m α)
    {s t : Bits m} (hst : ∀ i ∉ R, s i = t i) :
    project A g R (orient A s x) = project A g R (orient A t x) := by
  have hf : fiber R s = fiber R t := by
    ext u
    simp only [mem_fiber]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [hst i hi]
  apply mul_left_cancel₀ (show (2:ℝ)^R.card ≠ 0 by positivity)
  rw [← signs_sum hg,← signs_sum hg,hf]

abbrev Kept (R : Finset (Fin m)) := ↥((univ : Finset (Fin m)) \ R) → Bool

def extend (R : Finset (Fin m)) (z : Kept R) : Bits m :=
  fun i => if h : i ∉ R then z ⟨i,mem_sdiff.mpr ⟨mem_univ i,h⟩⟩ else false

theorem kept_card (R : Finset (Fin m)) :
    Fintype.card (Kept R) = 2 ^ (m-R.card) := by
  simp [Kept,Fintype.card_fun,card_sdiff (subset_univ R)]

theorem sign_integral (hg : AffineAxes A g) (R : Finset (Fin m)) (s : Bits m) :
    Integrable (fun x => |∑ t ∈ fiber R s, g (orient A t x)|) (axes μ m) ∧
    (∫ x, |∑ t ∈ fiber R s, g (orient A t x)| ∂axes μ m) =
      2 ^ R.card * normMean μ (project A g R) := by
  have hR := affine_project hg R
  have hi := (affine_integrable hR).abs
  have hx := ((orientation_law A s).integrable_comp hi.aestronglyMeasurable).mpr hi
  simp_rw [signs_sum hg,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2^R.card by positivity)]
  refine ⟨hx.const_mul _,?_⟩
  rw [integral_const_mul,map_mean (orientation_law A s) (meas_abs hR.meas)]
  rfl

/-- For any subset of the outcomes the product of the two multiplicities
is independent of the erased set. -/
theorem loss_integral (hg : AffineAxes A g) (R : Finset (Fin m)) :
    (∫ x, ∑ z : Kept R, |∑ t ∈ fiber R (extend R z), g (orient A t x)| ∂axes μ m) =
      2^m * normMean μ (project A g R) := by
  rw [integral_finset_sum _ (fun z _ => (sign_integral hg R (extend R z)).1)]
  simp_rw [fun s => (sign_integral hg R s).2]
  rw [sum_const,card_univ,kept_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel (by simpa using card_le_univ R)]

theorem project_all (hg : AffineAxes A g) (x : Cube m α) :
    project A g univ x = ∫ y, g y ∂axes μ m := by
  have he := signs_sum hg univ x (fun _ => false)
  have hs : orient A (fun _ => false) x = x := by ext; simp [orient]
  have hf : fiber univ (fun _ : Fin m => false) = univ := by ext; simp [mem_fiber]
  rw [hs,hf,card_univ,Fintype.card_fin] at he
  rw [← orbit_mean A hg.meas (affine_integrable hg)]
  simp_rw [fun y => sum_constant hg y x]
  rw [integral_const,show (axes μ m).real Set.univ = 1 by simp,one_smul]
  unfold score
  rw [← sum_div,he,mul_div_cancel_left₀ _ (by positivity)]

end
end Paper.ReviewMaskavg
