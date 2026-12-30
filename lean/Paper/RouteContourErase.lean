import Paper.RouteContour
import Paper.RouteContourShort
import Paper.ContourSplitFlip

/-!
# S11. Erase exactly the prescribed short contours

The site set of a simultaneous flip is defined by the parity of the
number of enclosing deleted contours. The criterion uses the original
temperature. A contour with a different cheap flip certificate is kept
unless it also passes the stated length, geometry and area tests.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourSplit.Winding ContourShape
open FinalLayer (Point)
open DepthGeometry (Box Incidence active disagreements Aligned)
open scoped Classical

noncomputable section

variable {W S : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ : ℕ} {l : List Vertex} {C : Finset Edge} {θ : ℝ} {m : Fin 4}
  {D : Finset (Finset Edge)}

def Erase (W : Finset Point) (θ : ℝ) (C : Finset Edge) : Prop :=
  ∃ l, Eligible W C l ∧ |(area l : ℝ)| * Real.log 2 ≤ θ * C.card

def inside (W : Finset Point) (C : Finset Edge) : Finset Point :=
  if h : ∃ l, Eligible W C l then enclosed W h.choose else ∅

theorem inside_subset (W : Finset Point) (C : Finset Edge) : inside W C ⊆ W := by
  unfold inside
  split
  · exact level_subset _ _ _
  · exact empty_subset _

theorem inside_eq (h : Slice ℓ V I a) (he : Eligible (active V I a) C l) :
    inside (active V I a) C = enclosed (active V I a) l := by
  have hex : ∃ r, Eligible (active V I a) C r := ⟨l,he⟩
  rw [inside,dif_pos hex]
  exact hex.choose_spec.enclosed_eq he h

theorem erase_iff (h : Slice ℓ V I a)
    (hl : Loop (active V I a) C l ∨ Arc (active V I a) C l) :
    Erase (active V I a) θ C ↔ Eligible (active V I a) C l ∧
      ((enclosed (active V I a) l).card : ℝ) * Real.log 2 ≤ θ * C.card := by
  constructor
  · rintro ⟨r,hr,he⟩
    have ht := hr.change_trace hl
    exact ⟨ht,by rw [ht.physical_area h,ht.area_eq hr h]; exact he⟩
  · rintro ⟨he,hc⟩
    exact ⟨l,he,by rw [← he.physical_area h]; exact hc⟩

theorem Erase.spec (he : Erase (active V I a) θ C) (h : Slice ℓ V I a) :
    walls (active V I a) (inside (active V I a) C) = C ∧
    ((inside (active V I a) C).card : ℝ) * Real.log 2 ≤ θ * C.card := by
  obtain ⟨l,hl,hc⟩ := he
  rw [inside_eq h hl,hl.physical_area h]
  exact ⟨hl.walls_eq h,hc⟩

/-- Pointwise parity includes nested contours without a disjointness
assumption on the enclosed sites. -/
def flips (W : Finset Point) (D : Finset (Finset Edge)) :=
  W.filter fun u => (D.filter (fun C => u ∈ inside W C)).card % 2 = 1

theorem flips_insert (W : Finset Point) (hn : C ∉ D) :
    flips W (insert C D) = flipSet (inside W C) (flips W D) := by
  ext u
  rw [mem_flipSet,flips,flips,mem_filter,mem_filter,filter_insert]
  by_cases hm : u ∈ inside W C
  · have hw := inside_subset W C hm
    rw [if_pos hm,card_insert_of_not_mem (fun h => hn (mem_filter.mp h).1)]
    simp only [hw,hm,true_and,true_iff]
    omega
  · simp [hm]

theorem flips_effect (h : Slice ℓ V I a)
    (hc : ∀ C ∈ D, Erase (active V I a) θ C)
    (hd : (D : Set (Finset Edge)).PairwiseDisjoint id) :
    walls (active V I a) (flips (active V I a) D) = D.biUnion id ∧
    ((flips (active V I a) D).card : ℝ) * Real.log 2 ≤ θ * (∑ C ∈ D, C.card : ℕ) := by
  induction D using Finset.induction_on with
  | empty =>
    simp [flips,walls,FinalLayer.badEdges]
  | @insert C D hn ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_not_mem (by exact hn)] at hd
    obtain ⟨hw,hs⟩ := (hc C (mem_insert_self ..)).spec h
    obtain ⟨hi,hb⟩ := ih (fun _ hm => hc _ (mem_insert_of_mem hm)) hd.1
    rw [flips_insert _ hn,walls_flip,hw,hi,sum_insert hn,Nat.cast_add,mul_add]
    constructor
    · rw [biUnion_insert,flipSet_disjoint]
      · rfl
      · refine disjoint_left.mpr ?_
        intro e he hf
        obtain ⟨E,hm,hf⟩ := mem_biUnion.mp hf
        exact disjoint_left.mp (hd.2 E hm) he hf
    · refine le_trans ?_ (add_le_add hs hb)
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      exact_mod_cast flipSet_card _ _

/-- Fix the pairing and split order independently of the temperature. -/
def family (W S : Finset Point) := (decompose_walls W S).choose

theorem family_runs (W S : Finset Point) :
    Runs W (fixed W (walls W S)) (walls W S) (family W S) :=
  (decompose_walls W S).choose_spec.1

def keep (W : Finset Point) (θ : ℝ) (S : Finset Point) :=
  (family W S).filter fun C => ¬Erase W θ C

def remove (W : Finset Point) (θ : ℝ) (S : Finset Point) :=
  family W S \ keep W θ S

def deleted (W : Finset Point) (θ : ℝ) (S : Finset Point) :=
  ∑ C ∈ remove W θ S, C.card

def clean (W : Finset Point) (θ : ℝ) (S : Finset Point) :=
  flipSet S (flips W (remove W θ S))

theorem mem_remove : C ∈ remove W θ S ↔ C ∈ family W S ∧ Erase W θ C := by
  simp only [remove,keep,mem_sdiff,mem_filter]
  tauto

/-- Membership in the deleted family is exactly the printed rule, evaluated
using any simple trace of that physical contour. -/
theorem removed_exact (h : Slice ℓ V I a)
    (hl : Loop (active V I a) C l ∨ Arc (active V I a) C l) :
    C ∈ remove (active V I a) θ S ↔ C ∈ family (active V I a) S ∧
      Eligible (active V I a) C l ∧
      ((enclosed (active V I a) l).card : ℝ) * Real.log 2 ≤ θ * C.card := by
  rw [mem_remove,erase_iff h hl]

theorem clean_mem (hs : S ⊆ W) (θ : ℝ) : clean W θ S ⊆ W :=
  flipSet_subset hs (filter_subset _ _)

theorem clean_parity (W S : Finset Point) (θ : ℝ) (u : Point) :
    u ∈ flipSet S (clean W θ S) ↔
      ((remove W θ S).filter (fun C => u ∈ inside W C)).card % 2 = 1 := by
  rw [clean,flipSet_cancel,flips,mem_filter]
  exact and_iff_right_of_imp fun hw => by
    by_contra hn
    have he : ((remove W θ S).filter (fun C => u ∈ inside W C)) = ∅ :=
      filter_eq_empty_iff.mpr fun C _ hC => hn (inside_subset W C hC)
    simp [he] at hw

theorem cleaned (h : Slice ℓ V I a) (θ : ℝ) (S : Finset Point) :
    let W := active V I a
    walls W (clean W θ S) = (keep W θ S).biUnion id ∧
    deleted W θ S + (∑ C ∈ keep W θ S, C.card) = disagreements W S ∧
    ((flipSet S (clean W θ S)).card : ℝ) * Real.log 2 ≤ θ * deleted W θ S := by
  intro W
  have hf := (family_runs W S).decomposition
  have hk : keep W θ S ⊆ family W S := filter_subset _ _
  have hd := hf.disjoint.subset (show (↑(remove W θ S) : Set (Finset Edge)) ⊆ ↑(family W S)
    from sdiff_subset)
  have he : ∀ C ∈ remove W θ S, Erase W θ C := fun _ hm => (mem_remove.mp hm).2
  obtain ⟨hw,hb⟩ := flips_effect h he hd
  refine ⟨?_,?_,?_⟩
  · rw [clean,walls_flip,hw,← hf.cover]
    exact residual_walls hf.disjoint hk
  · rw [deleted,remove,sum_sdiff hk,hf.length,card_walls]
  · rw [clean,flipSet_cancel]
    exact hb

end
end Paper.RouteContour
