import Paper.EmpiricalSuffixBasis

/-!
# Elimination preserves every suffix span

A stamp is the index of the lattice row of an observation. For every
cutoff `c`, retaining only stamps at least `c` leaves a basis for that
suffix. We also count the surviving stamps, including the one dropped
when a vector reduces to zero.
-/

set_option autoImplicit false

namespace Paper.Empirical.Suffix
open Submodule Paper.Empirical.Binary

variable {I : Type} {x y : Tagged I} {B : List (Tagged I)}

noncomputable def space (c : ℕ) : List (Tagged I) → Submodule F (I → F)
  | [] => ⊥
  | x :: t => if c ≤ x.stamp then space c t ⊔ span F {x.vec} else space c t

def mark (c k : ℕ) := if c ≤ k then 1 else 0

def dropped (c : ℕ) : Option ℕ → ℕ
  | none => 0
  | some k => mark c k

def amount (c : ℕ) : List (Tagged I) → ℕ
  | [] => 0
  | x :: t => amount c t + mark c x.stamp

theorem space_cons_le (c : ℕ) (x : Tagged I) (t : List (Tagged I))
    (U : Submodule F (I → F)) :
    space c (x::t) ≤ U ↔ space c t ≤ U ∧ (c ≤ x.stamp → x.vec ∈ U) := by
  by_cases h : c ≤ x.stamp <;> simp [space,h,sup_le_iff,span_singleton_le_iff_mem]

theorem space_le (c : ℕ) (t : List (Tagged I)) (U : Submodule F (I → F)) :
    space c t ≤ U ↔ ∀ x ∈ t, c ≤ x.stamp → x.vec ∈ U := by
  induction t with
  | nil => simp [space]
  | cons x t ih => rw [space_cons_le,ih,List.forall_mem_cons,and_comm]

theorem space_swap (c : ℕ) (x y : Tagged I) (t : List (Tagged I)) :
    space c (x::y::t) = space c (y::x::t) := by
  suffices h : ∀ U, space c (x::y::t) ≤ U ↔ space c (y::x::t) ≤ U from
    le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro U
  simp only [space_cons_le]
  tauto

theorem space_collision (c : ℕ) (x y : Tagged I) (t : List (Tagged I)) :
    space c (later x y::earlier x y::t) = space c (x::y::t) := by
  suffices h : ∀ U, space c (later x y::earlier x y::t) ≤ U ↔ space c (x::y::t) ≤ U from
    le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro U
  simp only [space_cons_le,earlier,min_def,later]
  split
  · rename_i hs
    constructor
    · rintro ⟨⟨ht,hxy⟩,hy⟩
      exact ⟨⟨ht,hy⟩,fun h => by simpa using U.sub_mem (hxy h) (hy (h.trans hs))⟩
    · rintro ⟨⟨ht,hy⟩,hx⟩
      exact ⟨⟨ht,fun h => U.add_mem (hx h) (hy (h.trans hs))⟩,hy⟩
  · rename_i hs
    constructor
    · rintro ⟨⟨ht,hxy⟩,hx⟩
      exact ⟨⟨ht,fun h => by simpa using U.sub_mem (hxy h) (hx (by omega))⟩,hx⟩
    · rintro ⟨⟨ht,hy⟩,hx⟩
      exact ⟨⟨ht,fun h => U.add_mem (hx (by omega)) (hy h)⟩,hx⟩

theorem amount_collision (c : ℕ) (x y : Tagged I) :
    mark c (earlier x y).stamp + mark c (later x y).stamp =
      mark c x.stamp + mark c y.stamp := by
  simp only [earlier,later,min_def]
  split <;> first | rfl | exact add_comm _ _

variable [Fintype I] [LinearOrder I]

theorem insert_space (c : ℕ) (x : Tagged I) (B : List (Tagged I)) :
    space c (insertRow x B).1 = space c (x::B) := by
  induction B generalizing x with
  | nil =>
    rw [insertRow]
    split
    · rename_i he
      simp [space,pivot_top.mp he]
    · rfl
  | cons y t ih =>
    rw [insertRow]
    split
    · rfl
    · split
      · rw [space_swap c x y t]
        simp only [attach,space,ih]
      · rw [← space_collision c x y t]
        simp only [attach,space,ih]

theorem insert_amount (c : ℕ) (x : Tagged I) (B : List (Tagged I)) :
    amount c (insertRow x B).1 + dropped c (insertRow x B).2 =
      amount c B + mark c x.stamp := by
  induction B generalizing x with
  | nil =>
    rw [insertRow]
    split <;> simp [amount,dropped]
  | cons y t ih =>
    rw [insertRow]
    split
    · simp [amount,dropped]
    · split
      · have := ih x
        simp only [attach,amount]
        omega
      · have := ih (earlier x y)
        have := amount_collision c x y
        simp only [attach,amount]
        omega

theorem absent (c : ℕ) (hx : x.vec ≠ 0) (hB : ∀ y ∈ B, pivot x < pivot y) :
    x.vec ∉ space c B := by
  obtain ⟨i,hi⟩ := WithTop.ne_top_iff_exists.mp (mt pivot_top.mp hx)
  let e : (I → F) →ₗ[F] F := ⟨⟨fun v => v i,by intros; rfl⟩,by intros; rfl⟩
  have hk : space c B ≤ LinearMap.ker e := by
    rw [space_le]
    intro y hy _
    change y.vec i = 0
    by_contra hn
    exact not_le_of_gt (hi.trans_lt (hB y hy)) (pivot_le hn)
  exact fun hm => pivot_ne hi.symm (LinearMap.mem_ker.mp (hk hm))

theorem Sorted.dimension (hb : Sorted B) (c : ℕ) :
    Module.finrank F (space c B) = amount c B := by
  induction B with
  | nil => simp [space,amount]
  | cons x t ih =>
    obtain ⟨hx,hp,ht⟩ := hb
    rw [space,amount,mark]
    by_cases hc : c ≤ x.stamp
    · have hd := disjoint_span_singleton_of_not_mem (absent c hx hp)
      have he := (space c t).finrank_sup_add_finrank_inf_eq (span F {x.vec})
      rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx,ih ht] at he
      rw [if_pos hc,if_pos hc]
      exact he
    · rw [if_neg hc,if_neg hc,add_zero,ih ht]

end Paper.Empirical.Suffix
