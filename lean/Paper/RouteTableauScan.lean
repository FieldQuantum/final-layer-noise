import Paper.RouteTableauTrace

/-!
# Obtaining the signed parity's support for every window

Running the traced elimination through the retained prefix produces
one candidate dependency at the next site. Its timestamp decides for
every width whether this constraint is available to the predictor.
-/

set_option autoImplicit false
namespace Paper.RouteTableau

open Finset Paper.Circuit Paper.Sampler Paper.Empirical.Binary Paper.Empirical.Suffix

variable {I : Type} [Fintype I] [LinearOrder I] {L : ℕ}

/-- State just after the first n row-major positions, skipping losses. -/
def scan (M : I → Site L → F) (T : Finset (Site L)) : ℕ → List (Traced I L)
  | 0 => []
  | n+1 =>
    let B := scan M T n
    if hn : n < L*L then
      let i := rowMajor L ⟨n,hn⟩
      if i ∈ T then (put (single M i) B).1 else B
    else B

theorem scan_projection (M : I → Site L → F) (T : Finset (Site L)) (n w : ℕ) :
    (scan M T n).map Traced.row = (sweep M T w n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < L*L
    · simp only [scan,sweep,dif_pos hn,Paper.Empirical.Suffix.step,← ih]
      split
      · exact congrArg Prod.fst (put_projection _ _)
      · exact ih
    · simp only [scan,sweep,dif_neg hn,ih]

theorem scan_sound (M : I → Site L → F) (T : Finset (Site L)) (n : ℕ) (hn : n ≤ L*L) :
    ∀ a ∈ scan M T n, Sound M (T ∩ prefixSites L n) a := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have ht : n < L*L := hn
    have hb : ∀ a ∈ scan M T n, Sound M (T ∩ prefixSites L (n+1)) a := by
      intro a ha
      refine (ih ht.le a ha).mono (inter_subset_inter Subset.rfl ?_)
      rw [prefixSites_succ ht]
      exact subset_insert _ _
    simp only [scan,dif_pos ht]
    split
    · rename_i hi
      apply (put_sound (single_sound M _) hb).1
      rw [prefixSites_succ ht]
      exact mem_inter.mpr ⟨hi,mem_insert_self _ _⟩
    · exact hb

def history (M : I → Site L → F) (T : Finset (Site L)) (i : Site L) :=
  scan M T ((rowMajor L).symm i).val

private theorem history_cut (i : Site L) :
    prefixSites L ((rowMajor L).symm i).val = pastOf i := by
  simpa using (pastOf_eq_prefixSites ((rowMajor L).symm i).isLt).symm

/-- A discarded vector furnishes its sites only if the stamp lies inside
the requested window. An independent row never furnishes a dependency. -/
def dependency (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Option (Finset (Site L)) :=
  match (put (single M i) (history M T i)).2 with
  | none => none
  | some r => if i.1.val - w ≤ r.row.stamp then some r.sites else none

theorem missing_iff (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    dependency M T w i = none ↔
      observedRank (Submodule.span F (Set.range M)) (insert i (retainedWindow T w i)) ≠
        observedRank (Submodule.span F (Set.range M)) (retainedWindow T w i) := by
  have hb : Valid M (T ∩ pastOf i) ((history M T i).map Traced.row) := by
    rw [history,scan_projection M T _ 0,← history_cut]
    exact (sweep_spec M T 0 _ (Fin.isLt _).le).1
  have hr := hb.rank_unchanged (i := i) (Nat.sub_le i.1.val w)
  have he := put_projection (single M i) (history M T i)
  rw [within_past] at hr
  rw [Ne,hr,show tag M i = (single M i).row from rfl,← he]
  unfold dependency
  cases (put (single M i) (history M T i)).2 with
  | none => simp [dropped]
  | some r =>
    by_cases h : i.1.val - w ≤ r.row.stamp <;> simp [h,dropped,mark]

/-- Each returned set is a check containing the target and otherwise only
retained predecessors inside the window. -/
theorem dependency_spec (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    {S : Finset (Site L)} (h : dependency M T w i = some S) :
    i ∈ S ∧ S.erase i ⊆ retainedWindow T w i ∧ (∑ j ∈ S, coordRow M j) = 0 := by
  have hb : ∀ a ∈ history M T i, Sound M (T ∩ pastOf i) a := by
    rw [history,← history_cut]
    exact scan_sound M T _ (Fin.isLt _).le
  have hn : ∀ a ∈ history M T i, i ∉ a.sites := by
    intro a ha hi
    have h₁ := (mem_filter.mp ((hb a ha).1 hi)).1
    exact not_mem_pastOf i (mem_inter.mp h₁).2
  unfold dependency at h
  cases he : (put (single M i) (history M T i)).2 with
  | none => simp [he] at h
  | some r =>
    have hi := put_includes (x := single M i) (mem_singleton_self i) hn he
    let U := insert i (T ∩ pastOf i)
    have hu : ∀ a ∈ history M T i, Sound M U a :=
      fun a ha => (hb a ha).mono (subset_insert _ _)
    obtain ⟨hr,hz⟩ := (put_sound (single_sound M (mem_insert_self _ _)) hu).2 _ he
    by_cases ht : i.1.val - w ≤ r.row.stamp
    · simp only [he,if_pos ht,Option.some.injEq] at h
      subst S
      refine ⟨hi,?_,hr.2.trans hz⟩
      rw [← within_past]
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      obtain ⟨hu',hj'⟩ := mem_filter.mp (hr.1 hj)
      exact mem_filter.mpr ⟨(mem_insert.mp hu').resolve_left hne,ht.trans hj'⟩
    · simp [he,ht] at h

end Paper.RouteTableau
