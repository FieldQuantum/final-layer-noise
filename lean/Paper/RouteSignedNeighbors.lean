import Paper.ShellJointWalsh

/-!
# Simultaneous failed-neighbor expansion in SM S11

A tuple chooses a nonempty subset of the actual side neighbors at every
prescribed center. Multiplicities determine its sign. The inactive tests
are idempotent, so their product depends only on the union of the choices.
Tuples with the same union can then be grouped by adding their signs.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset FinalLayer Paper.DepthProof Paper.ShellJoint Paper.ShellJoint.Walsh
open scoped Classical
noncomputable section

variable {N : ℕ} {W M : Finset Point}

/-- A tuple has no coordinates outside the finite domain. -/
def atPoint {α : Type*} [Inhabited α] {V : Finset Point}
    (f : ∀ v ∈ V, α) (v : Point) : α :=
  if hv : v ∈ V then f v hv else default

theorem atPoint_mem {α : Type*} [Inhabited α] {V : Finset Point} {R : Point → Finset α}
    {f : ∀ v ∈ V, α} (hf : f ∈ V.pi R) (v : Point) (hv : v ∈ V) : atPoint f v ∈ R v := by
  rw [atPoint, dif_pos hv]
  exact mem_pi.mp hf _ hv

theorem prod_choices {α : Type*} [Inhabited α] (V : Finset Point)
    (R : Point → Finset α) (g : Point → α → ℝ) :
    (∏ v ∈ V, ∑ t ∈ R v, g v t) =
      ∑ f ∈ V.pi R, ∏ v ∈ V, g v (atPoint f v) := by
  rw [prod_sum V R g]
  refine sum_congr rfl fun f _ => ?_
  rw [← prod_attach V (fun v => g v (atPoint f v))]
  exact prod_congr rfl fun v _ => by rw [atPoint, dif_pos v.property]

/-- All nonempty subsets, including multiple witnesses for the same center. -/
def localChoices (N : ℕ) (v : Point) : Finset (Finset Point) :=
  (neighbors N v).powerset.erase ∅

theorem mem_localChoices {v : Point} {T : Finset Point} :
    T ∈ localChoices N v ↔ T.Nonempty ∧ T ⊆ neighbors N v := by
  rw [localChoices, mem_erase, mem_powerset, nonempty_iff_ne_empty]

theorem local_card (N : ℕ) (v : Point) :
    (localChoices N v).card = 2^(neighbors N v).card - 1 := by
  rw [localChoices, card_erase_of_mem (empty_mem_powerset _), card_powerset]

theorem local_le (N : ℕ) (v : Point) : (localChoices N v).card ≤ 15 := by
  rw [local_card]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (neighbors_card N v)
  omega

abbrev Selection (W : Finset Point) := ∀ v ∈ W, Finset Point

def selections (N : ℕ) (W : Finset Point) : Finset (Selection W) :=
  W.pi (localChoices N)

def merged (f : Selection W) : Finset Point := W.biUnion (atPoint f)

def branchSign (f : Selection W) : ℝ :=
  ∏ v ∈ W, (-1:ℝ)^((atPoint f v).card + 1)

/-- Each incidence contributes to the exponent, even if two centers
designate the same neighbor. -/
theorem sign_formula (f : Selection W) :
    branchSign f = (-1:ℝ)^((∑ v ∈ W, (atPoint f v).card) + W.card) := by
  rw [branchSign, prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one]

theorem sign_abs (f : Selection W) : |branchSign f| = 1 := by
  rw [sign_formula, abs_pow, abs_neg, abs_one, one_pow]

theorem selections_card (N : ℕ) (W : Finset Point) :
    (selections N W).card = ∏ v ∈ W, (2^(neighbors N v).card - 1) := by
  simp only [selections, card_pi, local_card]

theorem selections_le (N : ℕ) (W : Finset Point) : (selections N W).card ≤ 15^W.card := by
  rw [selections, card_pi]
  exact (prod_le_prod' (fun v (_ : v ∈ W) => local_le N v)).trans_eq (prod_const _)

variable {f : Selection W}

theorem selection_at (hf : f ∈ selections N W) (v : Point) (hv : v ∈ W) :
    (atPoint f v).Nonempty ∧ atPoint f v ⊆ neighbors N v :=
  mem_localChoices.mp (atPoint_mem hf v hv)

theorem merged_subset (hf : f ∈ selections N W) : merged f ⊆ grid N := by
  intro w hw
  obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
  exact (mem_neighbors.mp ((selection_at hf v hv).2 hw)).1

theorem merged_le (hf : f ∈ selections N W) : (merged f).card ≤ 4 * W.card := by
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 4) ?_).trans_eq ?_)
  · exact fun v hv => (card_le_card (selection_at hf v hv).2).trans (neighbors_card N v)
  · rw [sum_const, smul_eq_mul, mul_comm]

/-- An active center can use a neighbor in its own prescribed subset. -/
theorem designated (hf : f ∈ selections N W) (v : Point) (hv : v ∈ W) :
    ∃ w ∈ atPoint f v, w ∈ merged f ∧ w ≠ v ∧ side v w := by
  obtain ⟨⟨w,hw⟩,hsub⟩ := selection_at hf v hv
  exact ⟨w,hw,mem_biUnion.mpr ⟨v,hv,hw⟩,(mem_neighbors.mp (hsub hw)).2⟩

/-- The polynomial identity for one center holds before imposing any
idempotence on the variables. -/
theorem failed_factor (N : ℕ) (v : Point) (c : Point → ℝ) :
    1 - (∏ w ∈ neighbors N v, c w) =
      ∑ T ∈ localChoices N v, (-1:ℝ)^(T.card + 1) * ∏ w ∈ T, (1 - c w) := by
  have hp := prod_sub (fun _ : Point => (1:ℝ)) (fun w => 1 - c w) (neighbors N v)
  simp only [sub_sub_cancel, prod_const_one, mul_one] at hp
  rw [← add_sum_erase _ _ (empty_mem_powerset _)] at hp
  simp only [card_empty, pow_zero, prod_empty, mul_one] at hp
  rw [hp, sub_add_cancel_left, ← sum_neg_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [pow_succ, mul_neg_one, neg_mul]

variable {I : Type*} [DecidableEq I] {Q : Point → ℕ → Finset I}

theorem inactive_product (hM : M ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    (∏ w ∈ M, (1 - C Q w p)) = flag (∀ w ∈ M, w ∉ active N Q (occupied p)) := by
  rw [flag_all]
  refine prod_congr rfl fun w hw => ?_
  rw [center (hM hw)]
  by_cases h : w ∈ active N Q (occupied p) <;> simp [flag,h]

/-- Repeated inactive multipliers are removed exactly on each Walsh pair. -/
theorem merge_product (hf : f ∈ selections N W) (Q : Point → ℕ → Finset I)
    (p : SupportPair I) :
    (∏ v ∈ W, ∏ w ∈ atPoint f v, (1 - C Q w p)) =
      ∏ w ∈ merged f, (1 - C Q w p) := by
  have hs (v : Point) (hv : v ∈ W) : atPoint f v ⊆ grid N :=
    fun _ hw => (mem_neighbors.mp ((selection_at hf v hv).2 hw)).1
  rw [prod_congr rfl (fun v hv => inactive_product (hs v hv) Q p),
    ← flag_all, inactive_product (merged_subset hf) Q p]
  congr 1
  apply propext
  constructor
  · intro h w hw
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
    exact h v hv w hw
  · exact fun h v hv w hw => h w (mem_biUnion.mpr ⟨v,hv,hw⟩)

/-- Literal expansion of all the failed-neighbor factors at once. -/
theorem failed_product (N : ℕ) (W : Finset Point) (Q : Point → ℕ → Finset I)
    (p : SupportPair I) :
    (∏ v ∈ W, (1 - ∏ w ∈ neighbors N v, C Q w p)) =
      ∑ f ∈ selections N W, branchSign f * ∏ w ∈ merged f, (1 - C Q w p) := by
  simp_rw [failed_factor N _ (fun w => C Q w p)]
  rw [prod_choices W (localChoices N)
    (fun _ T => (-1:ℝ)^(T.card + 1) * ∏ w ∈ T, (1 - C Q w p))]
  refine sum_congr rfl fun f hf => ?_
  rw [prod_mul_distrib, merge_product hf]
  rfl

def prescribed (Q : Point → ℕ → Finset I) (W M : Finset Point) (p : SupportPair I) : ℝ :=
  (∏ v ∈ W, C Q v p) * ∏ w ∈ M, (1 - C Q w p)

theorem active_product (hW : W ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    (∏ v ∈ W, C Q v p) = flag (W ⊆ active N Q (occupied p)) := by
  rw [prod_congr rfl (fun _ hv => center (Q := Q) (hW hv) p), ← flag_all]
  rfl

theorem prescribed_eq (hW : W ⊆ grid N) (hM : M ⊆ grid N) (Q : Point → ℕ → Finset I)
    (p : SupportPair I) :
    prescribed Q W M p =
      flag (W ⊆ active N Q (occupied p) ∧ ∀ w ∈ M, w ∉ active N Q (occupied p)) := by
  rw [prescribed, active_product hW, inactive_product hM]
  by_cases h : W ⊆ active N Q (occupied p) <;> simp [flag,h]

theorem conflict_zero (hW : W ⊆ grid N) (hM : M ⊆ grid N) (hd : ¬Disjoint W M)
    (Q : Point → ℕ → Finset I) (p : SupportPair I) : prescribed Q W M p = 0 := by
  rw [prescribed_eq hW hM]
  exact if_neg fun h => hd (disjoint_left.mpr fun w hw hw' => h.2 w hw' (h.1 hw))

def surviving (N : ℕ) (W : Finset Point) : Finset (Selection W) :=
  (selections N W).filter fun f => Disjoint W (merged f)

theorem surviving_le (N : ℕ) (W : Finset Point) : (surviving N W).card ≤ 15^W.card :=
  (card_filter_le _ _).trans (selections_le N W)

/-- The signed defect product after removing only identically zero conflicts. -/
theorem defect_expansion (hW : W ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    (∏ v ∈ W, defect N Q v p) =
      ∑ f ∈ surviving N W, branchSign f * prescribed Q W (merged f) p := by
  simp only [defect]
  rw [prod_mul_distrib, failed_product, mul_sum]
  have hs : surviving N W ⊆ selections N W := filter_subset _ _
  rw [← sum_subset hs (by
    intro f hf hn
    have hd := fun h => hn (mem_filter.mpr ⟨hf,h⟩)
    rw [← mul_assoc, mul_comm _ (branchSign f), mul_assoc,
      ← prescribed, conflict_zero hW (merged_subset hf) hd, mul_zero])]
  exact sum_congr rfl fun f _ => mul_left_comm _ _ _

/-- Different tuples can have the same union. Their coefficients are
added with signs before taking any absolute value. -/
def families (N : ℕ) (W : Finset Point) := (surviving N W).image merged

def fiber (N : ℕ) (W M : Finset Point) :=
  (surviving N W).filter fun f => merged f = M

def coefficient (N : ℕ) (W M : Finset Point) : ℝ :=
  ∑ f ∈ fiber N W M, branchSign f

/-- Counting positive and negative tuples gives the coefficient after
cancellation, including the case of a zero coefficient. -/
theorem coefficient_counts (N : ℕ) (W M : Finset Point) :
    coefficient N W M =
      (((fiber N W M).filter fun f => branchSign f = 1).card : ℝ) -
      (((fiber N W M).filter fun f => branchSign f = -1).card : ℝ) := by
  rw [coefficient, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  rcases le_total 0 (branchSign f) with h | h
  · have he := (abs_of_nonneg h).symm.trans (sign_abs f)
    norm_num [he]
  · have he : branchSign f = -1 := neg_eq_iff_eq_neg.mp ((abs_of_nonpos h).symm.trans (sign_abs f))
    norm_num [he]

theorem grouped_expansion (hW : W ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    (∏ v ∈ W, defect N Q v p) =
      ∑ M ∈ families N W, coefficient N W M * prescribed Q W M p := by
  have hm : ∀ f ∈ surviving N W, merged f ∈ families N W := fun _ hf => mem_image_of_mem _ hf
  rw [defect_expansion hW, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun M _ => ?_
  rw [coefficient, fiber, sum_mul]
  refine sum_congr rfl fun f hf => ?_
  rw [(mem_filter.mp hf).2]

theorem coefficient_mass (N : ℕ) (W : Finset Point) :
    ∑ M ∈ families N W, |coefficient N W M| ≤ (15:ℝ)^W.card := by
  have hm : ∀ f ∈ surviving N W, merged f ∈ families N W := fun _ hf => mem_image_of_mem _ hf
  refine (sum_le_sum (fun M (_ : M ∈ families N W) =>
    abs_sum_le_sum_abs branchSign ((surviving N W).filter fun f => merged f = M))).trans ?_
  rw [sum_fiberwise_of_maps_to hm]
  simp only [sign_abs, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast surviving_le N W

end
end Paper.RouteSigned
