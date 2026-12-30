import Paper.ReviewTensorLabels

/-!
# One common binary word per site

The shared real-uniform coupling yields exactly the finite word law for
dyadic thresholds. The whole comparison can therefore use independent
fixed-length words even when several labels have zero probability.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

variable {b m : ℕ}

def cell (r : Fin (2^b)) : Set ℝ :=
  Set.Ico (r.val / (2 : ℝ)^b) (((r.val : ℝ) + 1) / 2^b)

theorem cell_bounds (r : Fin (2^b)) : cell r ⊆ Set.Ico 0 1 := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  have hr : (r.val : ℝ) + 1 ≤ 2^b := by exact_mod_cast r.isLt
  exact fun u hu => ⟨le_trans (by positivity) hu.1,
    lt_of_lt_of_le hu.2 ((div_le_one hp).mpr hr)⟩

theorem cell_floor {u : ℝ} {r : Fin (2^b)} (hu : u ∈ cell r) :
    ⌊u * 2^b⌋₊ = r.val := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  have hl : (r.val : ℝ) ≤ u * 2^b := (div_le_iff₀ hp).mp hu.1
  have hr : u * 2^b < (r.val : ℝ) + 1 := (lt_div_iff₀ hp).mp hu.2
  exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hl) |>.mpr ⟨hl, hr⟩

theorem cell_cover (b : ℕ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ r : Fin (2^b), u ∈ cell r := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  have hl := Nat.floor_le (mul_nonneg hu.1 hp.le)
  have hr : (⌊u * 2^b⌋₊ : ℝ) < 2^b :=
    hl.trans_lt (mul_lt_of_lt_one_left hp hu.2)
  refine ⟨⟨⌊u * 2^b⌋₊, by exact_mod_cast hr⟩, (div_le_iff₀ hp).mpr hl, ?_⟩
  exact (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)

theorem cell_volume (r : Fin (2^b)) : volume.real (cell r) = 1 / (2 : ℝ)^b := by
  rw [cell, Real.volume_real_Ico_of_le
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))]
  ring

def fractions (b : ℕ) (a : Fin m → ℕ) (j : Fin m) : ℝ := (a j : ℝ) / 2^b

theorem pick_cell (a : Fin m → ℕ) {u : ℝ} {r : Fin (2^b)} (hu : u ∈ cell r) :
    pick (fractions b a) u = pick a r.val := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  apply Fin.ext
  unfold pick
  simp only
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  rw [fractions, div_le_iff₀ hp, ← cell_floor hu]
  exact ⟨Nat.le_floor, fun h => (Nat.cast_le.mpr h).trans
    (Nat.floor_le (mul_nonneg (cell_bounds r hu).1 hp.le))⟩

theorem word_law (a : Fin m → ℕ) (j : Fin (m+1)) :
    law unitDraw (pick (fractions b a)) j =
      ((univ.filter fun r : Fin (2^b) => pick a r.val = j).card : ℝ) / 2^b := by
  let W := univ.filter fun r : Fin (2^b) => pick a r.val = j
  have he : {u | pick (fractions b a) u = j} ∩ Set.Ico 0 1 = ⋃ r ∈ W, cell r := by
    ext u
    constructor
    · rintro ⟨hu, h⟩
      obtain ⟨r, hr⟩ := cell_cover b h
      have hw : r ∈ W := mem_filter.mpr ⟨mem_univ _, (pick_cell a hr).symm.trans hu⟩
      exact Set.mem_iUnion₂.mpr ⟨r, hw, hr⟩
    · intro h
      obtain ⟨r, hw, hr⟩ := Set.mem_iUnion₂.mp h
      exact ⟨(pick_cell a hr).trans (mem_filter.mp hw).2, cell_bounds r hr⟩
  have hd : (W : Set (Fin (2^b))).PairwiseDisjoint cell := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro i _ k _ ⟨u, hi, hk⟩
    exact Fin.ext ((cell_floor hi).symm.trans (cell_floor hk))
  have hf (r : Fin (2^b)) (_ : r ∈ W) : volume (cell r) ≠ ⊤ := by
    rw [cell, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [law, unitDraw, measureReal_restrict_apply' measurableSet_Ico, he,
    measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico) hf]
  simp only [cell_volume, sum_const, nsmul_eq_mul, W, ← mul_div_assoc, mul_one]

variable {V : Type} [Fintype V] [DecidableEq V]

def readWord (a : V → Fin m → ℕ) (u : V → Fin (2^b)) : V → Fin (m+1) :=
  fun i => pick (a i) (u i).val

/-- The probability of any full string of labels, using m comparisons on
one common b-bit word at each site. -/
theorem word_choices (a : V → Fin m → ℕ) (j : V → Fin (m+1)) :
    law (independent V) (choices (fun i => fractions b (a i))) j =
      ((univ.filter fun u : V → Fin (2^b) => readWord a u = j).card : ℝ) /
        Fintype.card (V → Fin (2^b)) := by
  let P := fun i (r : Fin (2^b)) => pick (a i) r.val = j i
  have he : (univ.filter fun u : V → Fin (2^b) => readWord a u = j) =
      (univ.filter fun u => ∀ i, P i (u i)) := by
    ext u
    simp only [mem_filter, readWord, funext_iff, P]
  have hc : (univ.filter fun u : V → Fin (2^b) => ∀ i, P i (u i)).card =
      ∏ i, (univ.filter (P i)).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)),
      Fintype.card_pi]
    exact prod_congr rfl (fun i _ => Fintype.card_subtype (P i))
  rw [choices_law, he, hc, Nat.cast_prod, Fintype.card_pi, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  simp only [P, word_law, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end
end Paper.ReviewTensor
