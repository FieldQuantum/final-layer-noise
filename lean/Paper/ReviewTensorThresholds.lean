import Paper.ReviewTensorCoupling

/-!
# Ordered thresholds for any finite number of labels

There are m thresholds and m+1 labels. The count of thresholds at or below
the draw is the zero-based label. Ties, repeated thresholds, endpoints and
the degenerate one-label case are allowed.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

variable {m : ℕ}

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

def repair (R : Fin m → ℝ) (j : Fin m) : ℝ :=
  (Iic j).sup' nonempty_Iic (fun i => clip (R i))

theorem repair_mono (R : Fin m → ℝ) : Monotone (repair R) := by
  intro i j hij
  exact sup'_mono _ (Iic_subset_Iic.mpr hij) _

theorem repair_mem (R : Fin m → ℝ) (j : Fin m) :
    repair R j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (nonempty_Iic (a := j)) (fun i => clip (R i))
  rw [repair, hi]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_error {x y δ : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : |x-y| ≤ δ) :
    |x - clip y| ≤ δ := by
  have hd := (abs_nonneg _).trans h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hu : clip y ≤ δ + x := max_le (add_nonneg hd hx.1)
    ((min_le_right _ _).trans (by linarith))
  have hl : x - δ ≤ clip y := le_max_of_le_right
    (le_min (by linarith [hx.2]) (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Running maxima cannot overshoot the current true threshold by more
than the original tolerance. The current entry gives the lower bound. -/
theorem repair_error {F R : Fin m → ℝ} {δ : ℝ} (hF : Monotone F)
    (hm : ∀ j, F j ∈ Set.Icc (0 : ℝ) 1) (he : ∀ j, |F j - R j| ≤ δ) (j : Fin m) :
    |F j - repair R j| ≤ δ := by
  have hu : repair R j ≤ δ + F j := by
    refine sup'_le _ _ ?_
    intro i hi
    linarith [(abs_le.mp (clip_error (hm i) (he i))).1, hF (mem_Iic.mp hi)]
  have hl : clip (R j) ≤ repair R j :=
    le_sup' (fun i => clip (R i)) (mem_Iic.mpr le_rfl)
  exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp (clip_error (hm j) (he j))).2]⟩

/-- Even signed approximations outside the unit interval become legal
tickets on exactly the same dyadic grid. -/
theorem repair_grid (b : ℕ) (R : Fin m → ℝ)
    (hR : ∀ i, ∃ a : ℤ, R i = (a : ℝ)/2^b) (j : Fin m) :
    ∃ a : ℕ, a ≤ 2^b ∧ repair R j = (a : ℝ)/2^b := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (nonempty_Iic (a := j)) (fun i => clip (R i))
  rw [repair, hi, clip]
  rcases le_total (R i) 0 with h | h
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [max_eq_left ((min_le_right _ _).trans h), Nat.cast_zero, zero_div]
  rcases le_total 1 (R i) with h' | h'
  · refine ⟨2^b, le_rfl, ?_⟩
    rw [min_eq_left h', max_eq_right zero_le_one, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity)]
  rw [min_eq_right h', max_eq_right h]
  obtain ⟨a, ha⟩ := hR i
  have h0 : (0 : ℝ) < 2^b := by positivity
  rw [ha, le_div_iff₀ h0, zero_mul] at h
  rw [ha, div_le_iff₀ h0, one_mul] at h'
  have hn : 0 ≤ a := by exact_mod_cast h
  have he : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg hn
  refine ⟨a.toNat, ?_, by rw [he, ha]⟩
  rw [← he] at h'
  exact_mod_cast h'

section Choice
variable {α : Type} [LinearOrder α]

def pick (F : Fin m → α) (u : α) : Fin (m+1) :=
  ⟨(univ.filter fun i => F i ≤ u).card, Nat.lt_succ_of_le
    ((card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _)))⟩

theorem pick_le {F : Fin m → α} (hF : Monotone F) (u : α) (j : Fin m) :
    (pick F u).val ≤ j.val ↔ u < F j := by
  constructor
  · intro h
    by_contra! hn
    have hs : Iic j ⊆ univ.filter fun i => F i ≤ u := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (hF (mem_Iic.mp hi)).trans hn⟩
    have hh : j.val + 1 ≤ (pick F u).val := by
      rw [← Fin.card_Iic]
      exact card_le_card hs
    omega
  · intro hu
    rw [← Fin.card_Iio j]
    change (univ.filter fun i => F i ≤ u).card ≤ _
    refine card_le_card ?_
    intro i hi
    exact mem_Iio.mpr (lt_of_not_ge fun h =>
      (not_le_of_gt hu) ((hF h).trans (mem_filter.mp hi).2))

theorem pick_eq {F : Fin m → α} (hF : Monotone F) (u : α) (j : Fin (m+1)) :
    pick F u = j ↔ ∀ i : Fin m, (u < F i ↔ j.val ≤ i.val) := by
  simp_rw [← pick_le hF]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply Fin.ext
    rcases lt_trichotomy (pick F u).val j.val with p | p | p
    · have := (h ⟨(pick F u).val, by omega⟩).mp le_rfl
      exact (not_le_of_gt p this).elim
    · exact p
    · have := (h ⟨j.val, by omega⟩).mpr le_rfl
      exact (not_le_of_gt p this).elim

end Choice

theorem pick_fibers {F : Fin m → ℝ} (hF : Monotone F) : Fibers (pick F) := by
  intro j
  have he : {u | pick F u = j} = ⋂ i : Fin m, {u | u < F i ↔ j.val ≤ i.val} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iInter, pick_eq hF]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases h : j.val ≤ i.val
  · simp only [h, iff_true]
    exact measurableSet_Iio
  · simp only [h, iff_false]
    exact measurableSet_Iio.compl

/-- Thus the input thresholds really are the cumulative probabilities. -/
theorem pick_cumulative {F : Fin m → ℝ} (hF : Monotone F)
    (hm : ∀ j, F j ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) :
    unitDraw.real {u | (pick F u).val ≤ j.val} = F j := by
  simp_rw [pick_le hF]
  exact below (hm j)

end
end Paper.ReviewTensor
