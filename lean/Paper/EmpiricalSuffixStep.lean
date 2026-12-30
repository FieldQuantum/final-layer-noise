import Paper.EmpiricalSuffixSpace

/-!
# The discarded row criterion for a single retained site

The all-history cutoff is zero. The window cutoff is the target row
minus the window width, truncated at zero. A discarded stamp strictly
before the second cutoff contributes precisely one half.
-/

set_option autoImplicit false
namespace Paper.Empirical.Suffix

open Finset Paper.Circuit Paper.Sampler Paper.Empirical.Binary

variable {I : Type} {L w : ℕ} {M : I → Site L → F}
  {T S : Finset (Site L)} {B : List (Tagged I)} {i : Site L}

def tag (M : I → Site L → F) (i : Site L) : Tagged I :=
  ⟨i.1.val,coordRow M i⟩

def within (c : ℕ) (S : Finset (Site L)) := S.filter fun j => c ≤ j.1.val

theorem within_zero (S : Finset (Site L)) : within 0 S = S := by
  ext j
  simp [within]

theorem within_past (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    within (i.1.val-w) (T ∩ pastOf i) = retainedWindow T w i := by
  ext j
  simp only [within,retainedWindow,windowOf,mem_filter,mem_inter,Nat.sub_le_iff_le_add]
  tauto

theorem within_insert {c : ℕ} (hc : c ≤ i.1.val) (S : Finset (Site L)) :
    within c (insert i S) = insert i (within c S) := by
  simp [within,filter_insert,hc]

theorem within_insert_early {c : ℕ} (hc : ¬c ≤ i.1.val) (S : Finset (Site L)) :
    within c (insert i S) = within c S := by
  simp [within,filter_insert,hc]

def increment (c : ℕ) : Option ℕ → ℕ
  | none => 0
  | some d => if d < c then 1 else 0

variable [Fintype I] [LinearOrder I]

structure Valid (M : I → Site L → F) (S : Finset (Site L)) (B : List (Tagged I)) : Prop where
  sorted : Sorted B
  span_eq : ∀ c, space c B = rowSpan M (within c S)

theorem valid_empty (M : I → Site L → F) : Valid M ∅ [] := by
  exact ⟨True.intro,fun c => by simp [space,rowSpan,within]⟩

theorem Valid.add (hb : Valid M S B) (i : Site L) :
    Valid M (insert i S) (insertRow (tag M i) B).1 := by
  refine ⟨hb.sorted.insert _,fun c => ?_⟩
  rw [insert_space,space,hb.span_eq]
  by_cases hc : c ≤ i.1.val
  · rw [within_insert hc,if_pos (show c ≤ (tag M i).stamp from hc)]
    simp only [tag,rowSpan,coe_insert,Set.image_insert_eq]
    rw [Set.insert_eq,Submodule.span_union,sup_comm]
  · rw [within_insert_early hc,if_neg (show ¬c ≤ (tag M i).stamp from hc)]

theorem Valid.rank (hb : Valid M S B) (c : ℕ) :
    observedRank (Submodule.span F (Set.range M)) (within c S) = amount c B := by
  rw [observed_rows,←hb.span_eq,hb.sorted.dimension]

theorem Valid.rank_unchanged (hb : Valid M S B) {c : ℕ} (hc : c ≤ i.1.val) :
    observedRank (Submodule.span F (Set.range M)) (insert i (within c S)) =
      observedRank (Submodule.span F (Set.range M)) (within c S) ↔
    dropped c (insertRow (tag M i) B).2 = 1 := by
  rw [← within_insert hc,(hb.add i).rank,hb.rank]
  have h := insert_amount c (tag M i) B
  rw [mark,if_pos (show c ≤ (tag M i).stamp from hc)] at h
  omega

theorem Valid.step (hb : Valid M (T ∩ pastOf i) B) (w : ℕ) :
    rankSite (Submodule.span F (Set.range M)) T w i =
      (increment (i.1.val-w) (insertRow (tag M i) B).2 : ℝ) / 2 := by
  have ha := hb.rank_unchanged (i:=i) (Nat.zero_le _)
  have hw := hb.rank_unchanged (i:=i) (Nat.sub_le i.1.val w)
  rw [within_zero] at ha
  rw [within_past] at hw
  simp only [rankSite,rankError,Ne,ha,hw]
  cases (insertRow (tag M i) B).2 with
  | none => norm_num [increment,dropped]
  | some d =>
    by_cases hd : d < i.1.val-w
    · norm_num [increment,dropped,mark,hd,not_le_of_gt hd]
    · norm_num [increment,dropped,mark,hd,le_of_not_gt hd]

end Paper.Empirical.Suffix
