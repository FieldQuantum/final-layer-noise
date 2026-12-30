import Paper.EmpiricalSuffixRank
import Mathlib.Data.Finset.Max

/-!
# Binary elimination with a row stamp

Each incoming binary vector comes with its lattice row number. Keep a
single echelon list, ordered by pivot. At a collision the newer vector
stays at the pivot and its sum with the older one continues down the list,
with the older stamp. A zero at the end reports the discarded stamp.
-/

set_option autoImplicit false

namespace Paper.Empirical.Suffix
open Finset Paper.Empirical.Binary

structure Tagged (I : Type) where
  stamp : ℕ
  vec : I → F

variable {I : Type} [Fintype I] [LinearOrder I] {x y : Tagged I} {B : List (Tagged I)}

def pivot (x : Tagged I) : WithTop I :=
  (univ.filter fun i => x.vec i ≠ 0).min

theorem pivot_le {i : I} (hi : x.vec i ≠ 0) : pivot x ≤ i :=
  Finset.min_le (mem_filter.mpr ⟨mem_univ _,hi⟩)

theorem pivot_ne {i : I} (hi : pivot x = i) : x.vec i ≠ 0 :=
  (mem_filter.mp (mem_of_min hi)).2

theorem pivot_top : pivot x = ⊤ ↔ x.vec = 0 := by
  constructor
  · intro h
    funext i
    by_contra hn
    exact not_le_of_gt (WithTop.coe_lt_top i) (h ▸ pivot_le (x:=x) hn)
  · intro h
    simp [pivot,h]

def earlier (x y : Tagged I) : Tagged I :=
  ⟨min x.stamp y.stamp,x.vec + y.vec⟩

def later (x y : Tagged I) := if x.stamp ≤ y.stamp then y else x

theorem later_pivot (h : pivot x = pivot y) : pivot (later x y) = pivot x := by
  unfold later
  split <;> simp only [h]

theorem earlier_pivot (h : pivot x = pivot y) (hy : y.vec ≠ 0) :
    pivot x < pivot (earlier x y) := by
  by_contra! hn
  have ht := mt pivot_top.mp hy
  have hp : pivot (earlier x y) ≠ ⊤ := (hn.trans_lt
    (h.trans_lt (lt_top_iff_ne_top.mpr ht))).ne
  obtain ⟨i,hi⟩ := WithTop.ne_top_iff_exists.mp hp
  have hc := pivot_ne hi.symm
  rw [←hi] at hn
  rcases hn.eq_or_lt with he | he
  · have h₁ := (binary _).resolve_left (pivot_ne he.symm)
    have h₂ := (binary _).resolve_left (pivot_ne (he.trans h).symm)
    apply hc
    simp only [earlier,Pi.add_apply,h₁,h₂]
    decide
  · have h₁ : x.vec i = 0 := by_contra fun h' => not_le_of_gt he (pivot_le h')
    have h₂ : y.vec i = 0 := by_contra fun h' => not_le_of_gt (he.trans_eq h) (pivot_le h')
    exact hc (by simp [earlier,h₁,h₂])

def Sorted : List (Tagged I) → Prop
  | [] => True
  | h :: t => h.vec ≠ 0 ∧ (∀ x ∈ t, pivot h < pivot x) ∧ Sorted t

def attach (x : Tagged I) (s : List (Tagged I) × Option ℕ) :=
  (x :: s.1,s.2)

def insertRow (x : Tagged I) : List (Tagged I) → List (Tagged I) × Option ℕ
  | [] => if pivot x = ⊤ then ([],some x.stamp) else ([x],none)
  | h :: t =>
    if pivot x < pivot h then (x::h::t,none)
    else if pivot h < pivot x then attach h (insertRow x t)
    else attach (later x h) (insertRow (earlier x h) t)

theorem Sorted.lower (hb : Sorted B) {p : WithTop I}
    (h : ∀ b ∈ B, p < pivot b) (hx : p < pivot x) :
    ∀ b ∈ (insertRow x B).1, p < pivot b := by
  induction B generalizing x with
  | nil =>
    rw [insertRow]
    split <;> simp [hx]
  | cons y t ih =>
    obtain ⟨hy,_,ht⟩ := hb
    have hy' := h y (by simp)
    have ht' (z) (hz : z ∈ t) := h z (List.mem_cons_of_mem _ hz)
    rw [insertRow]
    split
    · simpa only [List.forall_mem_cons] using And.intro hx h
    · split
      · exact List.forall_mem_cons.mpr ⟨hy',ih ht ht' hx⟩
      · have he : pivot x = pivot y := le_antisymm (le_of_not_gt ‹_›) (le_of_not_gt ‹_›)
        exact List.forall_mem_cons.mpr ⟨by rw [later_pivot he]; exact hx,
          ih ht ht' (hx.trans (earlier_pivot he hy))⟩

theorem Sorted.insert (hb : Sorted B) (x : Tagged I) : Sorted (insertRow x B).1 := by
  induction B generalizing x with
  | nil =>
    rw [insertRow]
    split
    · exact True.intro
    · exact ⟨mt pivot_top.mpr ‹_›, by simp, True.intro⟩
  | cons y t ih =>
    obtain ⟨hy,hp,ht⟩ := hb
    rw [insertRow]
    split
    · rename_i hl
      have hn := mt pivot_top.mpr (hl.trans_le le_top).ne
      exact ⟨hn,List.forall_mem_cons.mpr ⟨hl,fun z hz => hl.trans (hp z hz)⟩,hy,hp,ht⟩
    · split
      · exact ⟨hy,ht.lower hp ‹_›,ih ht x⟩
      · have he : pivot x = pivot y := le_antisymm (le_of_not_gt ‹_›) (le_of_not_gt ‹_›)
        have hn : (later x y).vec ≠ 0 := by
          apply mt pivot_top.mpr
          rw [later_pivot he,he]
          exact mt pivot_top.mp hy
        refine ⟨hn,?_,ih ht (earlier x y)⟩
        rw [later_pivot he,he]
        exact ht.lower hp (he.symm.trans_lt (earlier_pivot he hy))

end Paper.Empirical.Suffix
