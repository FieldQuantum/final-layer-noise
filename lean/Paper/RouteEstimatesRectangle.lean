import Paper.EmpiricalPatchWindow
import Paper.ReviewIterateRow

/-!
# SM S10. The last row of a rectangular lattice

Row and column coordinates have independent bounds. The prefix of the
current row and the preceding rows are tested in the actual rectangular
row-major order. Restriction to retained sites happens before splitting
these earlier observations into the recent and old sets.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.Circuit Paper.Sampler
noncomputable section

abbrev Cell (r c : ℕ) := Fin r × Fin c

variable {r c : ℕ}

def embed : Cell r c ↪ Site (max r c) where
  toFun i := (Fin.castLE (le_max_left _ _) i.1,Fin.castLE (le_max_right _ _) i.2)
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    exact Prod.ext (Fin.ext (congrArg (fun a => a.1.val) h))
      (Fin.ext (congrArg (fun a => a.2.val) h))

def retained (S : Finset (Cell r c)) := univ \ S

def index (i : Cell r c) := i.1.val*c + i.2.val

def before (S : Finset (Cell r c)) (i : Cell r c) :=
  (retained S).filter fun j => index j < index i

def recent (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :=
  (before S i).filter fun j => i.1.val ≤ j.1.val + w

def old (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :=
  (before S i).filter fun j => j.1.val + w < i.1.val

theorem index_lt (i j : Cell r c) :
    index j < index i ↔ j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2 := by
  unfold index
  rcases lt_trichotomy j.1 i.1 with h|h|h
  · have ht := Nat.mul_le_mul_right c (show j.1.val+1 ≤ i.1.val from h)
    rw [Nat.succ_mul] at ht
    omega
  · rw [h]
    omega
  · have ht := Nat.mul_le_mul_right c (show i.1.val+1 ≤ j.1.val from h)
    rw [Nat.succ_mul] at ht
    omega

theorem recent_iff (S : Finset (Cell r c)) (w : ℕ) (i j : Cell r c) :
    j ∈ recent S w i ↔ j ∉ S ∧
      ((j.1 = i.1 ∧ j.2 < i.2) ∨ (j.1 < i.1 ∧ i.1.val ≤ j.1.val+w)) := by
  simp only [recent,before,retained,mem_sdiff,mem_univ,true_and,mem_filter,index_lt]
  constructor
  · rintro ⟨⟨hs,h|h⟩,hw⟩
    · exact ⟨hs,Or.inr ⟨h,hw⟩⟩
    · exact ⟨hs,Or.inl h⟩
  · rintro ⟨hs,h|⟨h,hw⟩⟩
    · exact ⟨⟨hs,Or.inr h⟩,by omega⟩
    · exact ⟨⟨hs,Or.inl h⟩,hw⟩

theorem old_iff (S : Finset (Cell r c)) (w : ℕ) (i j : Cell r c) :
    j ∈ old S w i ↔ j ∉ S ∧ j.1.val + w < i.1.val := by
  simp only [old,before,retained,mem_sdiff,mem_univ,true_and,mem_filter,index_lt]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Or.inl (by omega)⟩,h.2⟩⟩

theorem history (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    recent S w i ∪ old S w i = before S i := by
  ext j
  simp only [mem_union,old,recent,mem_filter]
  by_cases h : i.1.val ≤ j.1.val+w
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem disjoint (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    Disjoint (recent S w i) (old S w i) :=
  disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr (mem_filter.mp h₁).2) (mem_filter.mp h₂).2

theorem past_iff (i j : Cell r c) : embed j ∈ pastOf (embed i) ↔ index j < index i := by
  rw [index_lt]
  simp only [embed,Function.Embedding.coeFn_mk,Paper.ReviewIterate.Row.past_iff,
    Fin.ext_iff,Fin.lt_def]
  rfl

theorem before_map (S : Finset (Cell r c)) (i : Cell r c) :
    (before S i).map embed = (retained S).map embed ∩ pastOf (embed i) := by
  ext j
  simp only [before,mem_map,mem_filter,mem_inter]
  constructor
  · rintro ⟨a,⟨ha,he⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,(past_iff i a).mpr he⟩
  · rintro ⟨⟨a,ha,rfl⟩,he⟩
    exact ⟨a,⟨ha,(past_iff i a).mp he⟩,rfl⟩

theorem recent_map (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    (recent S w i).map embed = retainedWindow ((retained S).map embed) w (embed i) := by
  ext j
  simp only [recent,before,mem_map,mem_filter,retainedWindow,windowOf,mem_inter]
  constructor
  · rintro ⟨a,⟨⟨ha,he⟩,hw⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,(past_iff i a).mpr he,hw⟩
  · rintro ⟨⟨a,ha,rfl⟩,he,hw⟩
    exact ⟨a,⟨⟨ha,(past_iff i a).mp he⟩,hw⟩,rfl⟩

def last (hr : 0 < r) : Fin c ↪ Cell r c where
  toFun j := (⟨r-1,by omega⟩,j)
  inj' _ _ h := congrArg Prod.snd h

def bottom (r c : ℕ) := univ.filter fun i : Cell r c => i.1.val+1 = r

theorem bottom_map (hr : 0 < r) : bottom r c = univ.map (last hr) := by
  ext i
  simp only [bottom,mem_filter,mem_univ,true_and,mem_map]
  constructor
  · intro h
    exact ⟨i.2,Prod.ext (Fin.ext (by change r-1 = i.1.val; omega)) rfl⟩
  · rintro ⟨j,rfl⟩
    change r-1+1 = r
    omega

theorem bottom_card (hr : 0 < r) : (bottom r c).card = c := by
  rw [bottom_map hr,card_map,card_univ,Fintype.card_fin]

end
end Paper.RouteEstimates.Rectangle
