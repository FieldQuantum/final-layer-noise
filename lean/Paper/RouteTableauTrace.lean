import Paper.EmpiricalSuffix
import Mathlib.Data.Finset.SymmDiff

/-!
# Keeping parity witnesses in the stamped binary elimination

The X rows alone suffice to count the errors. To recover actual bits
we carry a set of sites alongside each row, taking symmetric difference
at every XOR. Forgetting these sets gives precisely the original stamped
algorithm, including the timestamp of a discarded dependency.
-/

set_option autoImplicit false

namespace Paper.RouteTableau

open Finset Paper.Circuit Paper.Sampler Paper.Empirical.Binary Paper.Empirical.Suffix
open scoped symmDiff

structure Traced (I : Type) (L : ℕ) where
  row : Tagged I
  sites : Finset (Site L)

variable {I : Type} {L : ℕ}

def single (M : I → Site L → F) (i : Site L) : Traced I L := ⟨tag M i,{i}⟩

def keep (x y : Traced I L) : Traced I L :=
  if x.row.stamp ≤ y.row.stamp then y else x

def combine (x y : Traced I L) : Traced I L :=
  ⟨earlier x.row y.row,x.sites ∆ y.sites⟩

private def prepend (x : Traced I L) (z : List (Traced I L) × Option (Traced I L)) :=
  (x :: z.1,z.2)

variable [Fintype I] [LinearOrder I]

def put (x : Traced I L) : List (Traced I L) → List (Traced I L) × Option (Traced I L)
  | [] => if pivot x.row = ⊤ then ([],some x) else ([x],none)
  | y :: t =>
    if pivot x.row < pivot y.row then (x::y::t,none)
    else if pivot y.row < pivot x.row then prepend y (put x t)
    else prepend (keep x y) (put (combine x y) t)

/-- The original sweep receives exactly the same pivots and discarded stamp. -/
theorem put_projection (x : Traced I L) (B : List (Traced I L)) :
    ((put x B).1.map Traced.row,(put x B).2.map (fun y => y.row.stamp)) =
      insertRow x.row (B.map Traced.row) := by
  induction B generalizing x with
  | nil =>
    rw [put,List.map_nil,insertRow]
    split <;> rfl
  | cons y t ih =>
    rw [put,List.map_cons,insertRow]
    split
    · rfl
    · split
      · rw [← ih x]
        rfl
      · rw [show earlier x.row y.row = (combine x y).row from rfl,← ih (combine x y)]
        have he : (keep x y).row = later x.row y.row := by
          unfold keep later
          split <;> rfl
        simp only [prepend,List.map_cons,he,Paper.Empirical.Suffix.attach]

variable {M : I → Site L → F} {T U : Finset (Site L)} {x y : Traced I L}

/-- The timestamp is a lower bound on every contributing site row. -/
def Sound (M : I → Site L → F) (T : Finset (Site L)) (x : Traced I L) : Prop :=
  x.sites ⊆ within x.row.stamp T ∧
    (∑ j ∈ x.sites, coordRow M j) = x.row.vec

omit [Fintype I] [LinearOrder I] in
theorem Sound.mono (hx : Sound M T x) (htu : T ⊆ U) : Sound M U x := by
  refine ⟨fun i hi => ?_,hx.2⟩
  obtain ⟨h,h'⟩ := mem_filter.mp (hx.1 hi)
  exact mem_filter.mpr ⟨htu h,h'⟩

omit [Fintype I] [LinearOrder I] in
theorem single_sound (M : I → Site L → F) {i : Site L} (hi : i ∈ T) :
    Sound M T (single M i) := by
  simp [Sound,single,tag,within,hi]

omit [Fintype I] [LinearOrder I] in
private theorem xor_sum (a b : Finset (Site L)) (f : Site L → I → F) :
    (∑ i ∈ a ∆ b, f i) = (∑ i ∈ a, f i) + ∑ i ∈ b, f i := by
  have he (s : Finset (Site L)) :
      (∑ i ∈ s, f i) = ∑ i, if i ∈ s then f i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have hz (v : I → F) : v + v = 0 := by
    funext j
    rcases binary (v j) with h | h <;>
      simp [h,show (1:F) + 1 = 0 by decide +kernel]
  rw [he,he a,he b,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [mem_symmDiff,ha,hb,hz]

omit [Fintype I] [LinearOrder I] in
theorem Sound.combine (hx : Sound M T x) (hy : Sound M T y) :
    Sound M T (RouteTableau.combine x y) := by
  constructor
  · intro i hi
    rcases mem_symmDiff.mp hi with ⟨hi,_⟩ | ⟨hi,_⟩
    · obtain ⟨h,t⟩ := mem_filter.mp (hx.1 hi)
      exact mem_filter.mpr ⟨h,(min_le_left _ _).trans t⟩
    · obtain ⟨h,t⟩ := mem_filter.mp (hy.1 hi)
      exact mem_filter.mpr ⟨h,(min_le_right _ _).trans t⟩
  · simp only [RouteTableau.combine,earlier,xor_sum,hx.2,hy.2]

/-- A discarded row certifies a zero sum of actual measurement rows. -/
theorem put_sound (hx : Sound M T x) {B : List (Traced I L)}
    (hb : ∀ a ∈ B, Sound M T a) :
    (∀ a ∈ (put x B).1, Sound M T a) ∧
      ∀ r, (put x B).2 = some r → Sound M T r ∧ r.row.vec = 0 := by
  induction B generalizing x with
  | nil =>
    rw [put]
    split
    · rename_i h
      simp [hx,pivot_top.mp h]
    · simp [hx]
  | cons y t ih =>
    obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp hb
    rw [put]
    split
    · simp [hx,hy]
      exact ht
    · split
      · obtain ⟨h₁,h₂⟩ := ih hx ht
        exact ⟨List.forall_mem_cons.mpr ⟨hy,h₁⟩,h₂⟩
      · obtain ⟨h₁,h₂⟩ := ih (hx.combine hy) ht
        have hkeep : Sound M T (keep x y) := by
          unfold keep
          split <;> assumption
        exact ⟨List.forall_mem_cons.mpr ⟨hkeep,h₁⟩,h₂⟩

/-- The incoming site occurs exactly once in any returned dependency.
All previously stored witnesses use only past sites. -/
theorem put_includes {i : Site L} (hx : i ∈ x.sites) {B : List (Traced I L)}
    (hb : ∀ a ∈ B, i ∉ a.sites) (h : (put x B).2 = some y) : i ∈ y.sites := by
  induction B generalizing x with
  | nil =>
    rw [put] at h
    split at h
    · exact (Option.some.inj h) ▸ hx
    · contradiction
  | cons z t ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp hb
    rw [put] at h
    split at h
    · contradiction
    · split at h
      · exact ih hx ht h
      · exact ih (x := combine x z) (mem_symmDiff.mpr (Or.inl ⟨hx,hz⟩)) ht h

end Paper.RouteTableau
