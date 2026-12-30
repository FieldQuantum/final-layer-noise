import Paper.RouteSignedHits

/-!
# The parity class of largest total suppression

The class is chosen after fixing the failed neighbors and first misses,
and before assigning individual hits. It maximizes the signed suppression
even when some centers have a negative contribution.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset Real MeasureTheory FinalLayer Paper.ShellJoint Paper.ShellJoint.Walsh
open scoped Classical
noncomputable section

abbrev Color := Fin 2 × Fin 2

def colorClass (U : Finset Point) (c : Color) := U.filter fun v => parity v = c

def suppression (x : ℝ) (A : Point → Finset ℕ) (v : Point) :=
  x * (15*((A v).card:ℝ)/4 - 2200/2)

theorem color_separation (U : Finset Point) (c : Color) :
    ∀ v ∈ colorClass U c, ∀ w ∈ colorClass U c, v ≠ w → ¬touch v w := by
  intro v hv w hw hne
  exact parity_separates hne ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)

theorem suppression_eq (x : ℝ) (A : Point → Finset ℕ) (V : Finset Point) :
    (∑ v ∈ V, weight x A v) = -(∑ v ∈ V, suppression x A v) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold weight suppression
  ring

/-- The optimizer is an actual color, including when all four classes
have zero total weight. -/
theorem best_color (x : ℝ) (U : Finset Point) (A : Point → Finset ℕ) :
    ∃ c : Color, (∀ d : Color,
        (∑ v ∈ colorClass U d, suppression x A v) ≤ ∑ v ∈ colorClass U c, suppression x A v) ∧
      x * (15/16*((hits U A).card:ℝ) - 2200/8*(U.card:ℝ)) ≤
        ∑ v ∈ colorClass U c, suppression x A v := by
  let price (d : Color) := ∑ v ∈ colorClass U d, suppression x A v
  obtain ⟨c,_,hc⟩ := exists_max_image univ price univ_nonempty
  refine ⟨c,fun d => hc d (mem_univ _),?_⟩
  have hsum : (∑ v ∈ U, suppression x A v) ≤ ∑ _ : Color, price c :=
    (sum_fiberwise U parity (suppression x A)).symm.le.trans (sum_le_sum hc)
  have he : (∑ v ∈ U, suppression x A v) =
      4 * (x * (15/16*((hits U A).card:ℝ) - 2200/8*(U.card:ℝ))) := by
    simp only [suppression, hits, card_sigma, Nat.cast_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_div]
    ring
  rw [he, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  change _ ≤ price c
  linarith only [hsum]

variable {I Ω : Type*} [DecidableEq I] [Fintype I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}
  {N : ℕ} {Q : Point → ℕ → Finset I} {x : ℝ}
  {U W : Finset Point} {A : Point → Finset ℕ} {Z : Point → Finset I} {D₀ : Finset I}

/-- Exact binary branching followed by the established one-copy estimates.
Each negative direct term enlarges the common miss mask. -/
theorem color_cost (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x) (i j : I)
    (hU : U ⊆ grid N) (hA : ∀ v ∈ U, A v ⊆ Icc 1 6000)
    (hZ : ∀ v ∈ U, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a)
    (hD : ∀ v ∈ U, Z v ⊆ D₀) (c : Color) :
    charge ν m i j (fun p => test Q (hits U A) (occupied p) ∧ Disjoint D₀ (occupied p)) ≤
      2^(hits U A).card * (8 * exp (-(∑ v ∈ colorClass U c, suppression x A v))) := by
  let V := colorClass U c
  have hV : V ⊆ U := filter_subset _ _
  have hF : hits V A ⊆ hits U A := sigma_mono hV (fun _ => Subset.rfl)
  rw [← suppression_eq]
  refine (signed_charge hf i j (splits (hits U A) (hits V A)) (fun t => (-1:ℝ)^t.1.card)
    _ (splitTest Q D₀) (split_expansion Q D₀ hF) ?_).trans ?_
  · exact fun _ _ => by rw [abs_pow,abs_neg,abs_one,one_pow]
  refine (sum_le_sum (g := fun _ => 8 * exp (∑ v ∈ V, weight x A v)) ?_).trans_eq ?_
  · intro t _
    exact selected_assignment hf hc i j (hV.trans hU) (color_separation U c)
      (fun v hv => hA v (hV hv)) (fun v hv => hZ v (hV hv))
      (fun v hv => (hD v (hV hv)).trans subset_union_left) (owner t.2)
  · rw [sum_const, nsmul_eq_mul, splits_card hF, Nat.cast_pow, Nat.cast_ofNat]

/-- The unrounded S11 bound for this particular branch, before replacing
the hit and inactive counts by uniform bounds. -/
theorem branch_exact_cost (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x) (i j : I)
    (hW : W ⊆ grid N) (b : Branch W) (hb : b ∈ branches N W) :
    let Htot := (hits (W ∪ merged b.1) (required W (atPoint b.2))).card
    charge ν m i j (passes N Q b) ≤
      2^Htot * (8 * exp (-x * (15/16*(Htot:ℝ) -
        2200/8*((W.card:ℝ) + (merged b.1).card)))) := by
  obtain ⟨hsel,hd,ha⟩ := branch_data hb
  obtain ⟨z,hside,hself,hindex,hmask⟩ := designated_misses hb Q
  let M := merged b.1
  let U := W ∪ M
  let A := required W (atPoint b.2)
  let Z (v : Point) := Q (z v) (atPoint b.2 (z v))
  have hZ : ∀ v ∈ U, ∃ w ∈ grid N, (w = v ∨ side v w) ∧
      ∃ a ∈ Icc 1 6000, Z v = Q w a := by
    intro v hv
    refine ⟨z v,(hindex v hv).1,?_,_,(hindex v hv).2,rfl⟩
    rcases mem_union.mp hv with hv | hv
    · exact Or.inr (hside v hv).2.2
    · exact Or.inl (hself v hv)
  have hD : ∀ v ∈ U, Z v ⊆ misses Q M (atPoint b.2) := by
    intro v hv
    rw [← hmask]
    exact fun _ hi => mem_biUnion.mpr ⟨v,hv,hi⟩
  obtain ⟨c,_,hmax⟩ := best_color x U A
  have he := funext fun p => propext (passes_iff hW hb Q p)
  rw [he]
  refine (color_cost hf hc i j (union_subset hW (merged_subset hsel)) (required_subset ha)
    hZ hD c).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by norm_num)) (by positivity)
  have hu : (U.card:ℝ) = (W.card:ℝ) + (M.card:ℝ) := by
    rw [show U = W ∪ M from rfl, card_union_of_disjoint hd, Nat.cast_add]
  rw [hu] at hmax
  rw [neg_mul]
  exact neg_le_neg hmax

end
end Paper.RouteSigned
