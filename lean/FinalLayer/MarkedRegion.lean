import FinalLayer.Factoring

/-! Restrict initial Pauli supports and recover the required terminal
swap labels. Both selectors are defined from the same marked subsets.
A serialized edge never transfers a label to a different rectangle. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}

def wordSupport (p : Word V) := univ.filter fun x => p x ≠ 0

def hitsAll (marks : Fin r → Set (Set V)) (S : Finset V) :=
  ∀ i, ∀ A ∈ marks i, ∃ x ∈ A, x ∈ S

def selected (U : Finset V) (marks : Fin r → Set (Set V)) (family : Finset (Finset V))
    (p : Word V) : ℝ := by
  classical
  exact if wordSupport p ∈ family ∧ hitsAll marks (wordSupport p) then relaxed U p else 0

theorem selected_bound (U : Finset V) (marks : Fin r → Set (Set V))
    (family : Finset (Finset V)) (p : Word V) :
    0 ≤ selected U marks family p ∧ selected U marks family p ≤ relaxed U p := by
  have h : 0 ≤ relaxed U p := by
    apply prod_nonneg
    intro x _
    unfold relaxedSite
    split_ifs <;> norm_num
  unfold selected
  split
  · exact ⟨h,le_rfl⟩
  exact ⟨le_rfl,h⟩

theorem selected_hits (U : Finset V) (marks : Fin r → Set (Set V))
    (family : Finset (Finset V)) (p : Word V) (h : 0 < selected U marks family p) :
    ∀ i, ∀ A ∈ marks i, ∃ x ∈ A, p x ≠ 0 := by
  unfold selected at h
  split at h
  · rename_i hs
    intro i A hA
    obtain ⟨x,hx,hx'⟩ := hs.2 i A hA
    exact ⟨x,hx,(mem_filter.mp hx').2⟩
  exact (lt_irrefl _ h).elim

variable (tag : V → Fin r) (E : ℕ → Matching V)

def permitted (t : ℕ) (marks : Fin r → Set (Set V)) (i : Fin r) : Finset (Piece tag i) := by
  classical
  exact univ.filter fun S => ∀ A ∈ marks i, ∃ x ∈ cone E A t, x ∈ S.val

omit [Fintype V] [DecidableEq V] in
theorem cone_tag (t : ℕ) (inside : ∀ j < t, ∀ e ∈ E j, tag e.1 = tag e.2)
    (i : Fin r) (A : Set V) (ha : ∀ x ∈ A, tag x = i) :
    ∀ x ∈ cone E A t, tag x = i := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    rintro x ⟨y,hy,hx⟩
    have ht := ih (fun j hj => inside j (by omega)) y hy
    rcases hx with rfl|he|he
    · exact ht
    · exact (inside t (by omega) (y,x) he).symm.trans ht
    exact (inside t (by omega) (x,y) he).trans ht

theorem permitted_of_hits (t : ℕ) (inside : ∀ j < t, ∀ e ∈ E j, tag e.1 = tag e.2)
    (marks : Fin r → Set (Set V)) (hm : ∀ i, ∀ A ∈ marks i, ∀ x ∈ A, tag x = i)
    (h : ∀ i, Piece tag i) (i : Fin r)
    (hits : ∀ A ∈ marks i, ∃ x ∈ cone E A t, x ∈ assemble tag h) :
    h i ∈ permitted tag E t marks i := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro A hA
  obtain ⟨x,hx,ha⟩ := hits A hA
  refine ⟨x,hx,?_⟩
  have ht := cone_tag tag E t inside i A (hm i A hA) x hx
  have hs : x ∈ (sectionOf tag (assemble tag h) i).val := mem_filter.mpr ⟨ha,ht⟩
  rwa [section_assemble] at hs

end
end FinalLayer
