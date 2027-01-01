import Paper.RouteTableauSampler
import Paper.EmpiricalReplay

/-!
# Exp 4A and 5A. One row-gap histogram for all widths

For a discarded stamp d at row r, count this site at every width strictly
less than r - d. Both the full-string bound and the last-row mean are
suffix sums of this histogram. The latter divides by the full side length,
even if the mask removed some or all targets in that row.
-/

set_option autoImplicit false

namespace Paper.RouteTableau

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
open Paper.Empirical.Binary Paper.Empirical.Suffix

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] {L d : ℕ}

/-- The width-free state is the basis of the retained prefix alone.
A fresh pivot and a same-row dependency both contribute at no width. -/
def gap (M : I → Site L → F) (T : Finset (Site L)) (i : Site L) : ℕ :=
  match (insertRow (tag M i) (sweep M T 0 ((rowMajor L).symm i).val).1).2 with
  | none => 0
  | some k => i.1.val - k

theorem gap_lt (M : I → Site L → F) (T : Finset (Site L)) (i : Site L) :
    gap M T i < L := by
  have := i.1.isLt
  unfold gap
  split <;> omega

/-- The histogram comparison holds even for width zero and for widths
covering every row. -/
theorem gap_iff (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    w < gap M T i ↔ dependency M T L i ≠ none ∧ dependency M T w i = none := by
  rw [gap,← scan_projection M T _ 0,← history,show tag M i = (single M i).row from rfl,
    ← put_projection]
  unfold dependency
  cases (put (single M i) (history M T i)).2 with
  | none => simp
  | some r =>
    have h : i.1.val - L = 0 := Nat.sub_eq_zero_of_le i.1.isLt.le
    by_cases hw : i.1.val - w ≤ r.row.stamp <;> simp [h,hw] <;> omega

/-- Summing the positive gap bins from w+1 through L-1 is the suffix
lookup used for every width in the replay. -/
def count (M : I → Site L → F) (T : Finset (Site L)) (row : J → Site L) (w : ℕ) : ℕ :=
  ∑ k ∈ Ico (w+1) L, (univ.filter (fun j => row j ∈ T ∧ gap M T (row j) = k)).card

theorem count_eq (M : I → Site L → F) (T : Finset (Site L)) (row : J → Site L) (w : ℕ) :
    count M T row w = (univ.filter (fun j => row j ∈ T ∧ w < gap M T (row j))).card := by
  let R := univ.filter (fun j => row j ∈ T ∧ w < gap M T (row j))
  have h : R.toSet.MapsTo (fun j => gap M T (row j)) (Ico (w+1) L) := by
    intro j hj
    exact mem_Ico.mpr ⟨(mem_filter.mp hj).2.2,gap_lt _ _ _⟩
  rw [count,card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun k hk => congrArg Finset.card ?_
  have hk' := (mem_Ico.mp hk).1
  ext j
  simp only [R,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨ht,he⟩ => ⟨⟨ht,he.symm ▸ hk'⟩,he⟩,fun ⟨⟨ht,_⟩,he⟩ => ⟨ht,he⟩⟩

noncomputable section

variable {p : (Site L → Bool) → ℝ}

/-- Per-site formula on the actual retained marginal. -/
theorem gap_error (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hd : DiscreteSpectrum p)
    (M : I → Site L → F) (hm : directions p = Submodule.span F (Set.range M))
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    bitError p T w i = if i ∈ T ∧ w < gap M T i then 1 / 2 else 0 := by
  by_cases hi : i ∈ T
  · have hsub : retainedWindow T w i ⊆ T ∩ pastOf i :=
      inter_subset_inter Subset.rfl (windowOf_subset_pastOf w i)
    have he : bitError p T w i =
        rankError (directions p) (T ∩ pastOf i) (retainedWindow T w i) i := by
      rw [bit_error_eq,deltaSite,if_pos hi,← rank_error hp sp hd hsub]
      simp only [abs_bit_spin,← mul_div_assoc,← sum_div]
    rw [he,hm,rankError]
    simp only [hi,true_and,gap_iff,Ne,missing_iff,full_window,not_not]
  · simp [bitError,hi]

theorem count_error (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hd : DiscreteSpectrum p)
    (M : I → Site L → F) (hm : directions p = Submodule.span F (Set.range M))
    (T : Finset (Site L)) (row : J → Site L) (w : ℕ) :
    (∑ j, bitError p T w (row j)) = (count M T row w : ℝ) / 2 := by
  simp only [gap_error hp sp hd M hm,count_eq,← sum_filter,sum_const,nsmul_eq_mul]
  ring

/-- The original X columns produced by the row-major binary gate program
can be used directly. The statement holds simultaneously at every width
for any fixed four-matching circuit and any readout mask. -/
theorem connected (hL : 0 < L) (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) {C : Replay.Decoder} (hC : Replay.Correct C)
    (S : Finset (Site L)) :
    let p := circuitBorn L d U
    let T := univ \ S
    let M := Replay.measured (Replay.execute ((clean U hu).map (Replay.encode C)))
    let last := fun j : Fin L => ((⟨L-1,by omega⟩,j) : Site L)
    ∀ w, (∑ i ∈ T, bitError p T w i) = (count M T id w : ℝ) / 2 ∧
      lastRow last p T w = (count M T last w : ℝ) / (2 * L) := by
  intro p T M last w
  have he : (run (clean U hu)).law = p := clean_law U hu
  have hm : directions p = Submodule.span F (Set.range M) := by
    obtain ⟨N,hN,hg⟩ := Replay.execute_spec hC (clean U hu)
    unfold M
    rw [← he,hg,← Replay.measured_span hN]
  have hd : DiscreteSpectrum p := he ▸ run_spectrum (clean U hu)
  have hs {A : Type} [Fintype A] (row : A → Site L) :=
    count_error (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) hd M hm T row
  constructor
  · exact (sum_subset (subset_univ T) (fun i _ hi => by simp [bitError,hi])).trans (hs id w)
  · rw [lastRow,hs last w,div_div]

end
end Paper.RouteTableau
