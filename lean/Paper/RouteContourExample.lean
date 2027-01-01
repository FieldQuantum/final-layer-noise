import Paper.RouteContourCorner

/-!
# A coincident-end arc in an aligned slice

Remove the last row on the right side of a rectangle, and mark the
two horizontal neighbours just below the resulting concave corner.
Their boundary meets the outside at precisely that corner. The proof
only tests cell membership, without enumerating the entire rectangle.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape ContourShape.Corners
open FinalLayer (Point coord)
open DepthGeometry (Box Incidence active Aligned inc fixedAxis)

noncomputable section

namespace Example

def box : Box := ⟨fun _ => 0,fun b => if b then 2639 else 1319⟩
def omissions : Finset Incidence := {⟨⟨false,true⟩,1320,2639⟩}
def layer : Bool → ℕ := fun _ => 1
def W := active box omissions layer
def S : Finset Point := {(1317,1318),(1318,1318)}
def path : List Vertex :=
  [(1319,1319),(1319,1318),(1318,1318),(1317,1318),
    (1317,1319),(1318,1319),(1319,1319)]
def edges : Finset Edge :=
  {vertical 1319 1318, horizontal 1318 1318, horizontal 1317 1318,
   vertical 1317 1318, horizontal 1317 1319, horizontal 1318 1319}

theorem slice : Slice 1320 box omissions layer := by
  constructor <;> norm_num [box,omissions,layer,Box.card_axis,Bool.forall_bool]

theorem site (x y : ℕ) :
    (x,y) ∈ W ↔ x ≤ 2639 ∧ y ≤ 1319 ∧ (x < 1319 ∨ y < 1319) := by
  simp [W,DepthGeometry.mem_active,box,Box.mem_sites,Bool.forall_bool,omissions,
    Incidence.omits,DepthGeometry.Face.depth,Incidence.contains,coord,layer]
  omega

theorem cell_W (x y : ℤ) :
    cell W (x,y) ↔ 0 ≤ x ∧ 0 ≤ y ∧ x ≤ 2639 ∧ y ≤ 1319 ∧ (x < 1319 ∨ y < 1319) := by
  simp only [cell,site]
  omega

theorem cell_S (x y : ℤ) :
    cell S (x,y) ↔ (x = 1317 ∨ x = 1318) ∧ y = 1318 := by
  simp only [cell,S,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem subset : S ⊆ W := by
  rw [S,insert_subset_iff,singleton_subset_iff]
  norm_num [site]

theorem aligned : Aligned W S 3 := by
  rintro ⟨x,y⟩ _ _ hp
  change x % 2 = 1 at hp
  change (x,y) ∈ S ↔ (x+1,y) ∈ S
  simp only [S,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem shared : edges ⊆ internal W := by
  norm_num [edges,insert_subset_iff,singleton_subset_iff,mem_vertical,mem_horizontal,cell_W]

private theorem actual_aux (U : Finset Point) (hu : edges ⊆ internal U) : walls U S = edges := by
  ext e
  by_cases he : e ∈ internal U
  · obtain ⟨x,y,rfl|rfl⟩ := internal_cases he
    · rw [mem_horizontal_walls he]
      simp only [cell_S,edges,mem_insert,mem_singleton,horizontal_ne_vertical,horizontal_inj,
        false_or,or_false]
      omega
    · rw [mem_vertical_walls he]
      simp only [cell_S,edges,mem_insert,mem_singleton,vertical_ne_horizontal,vertical_inj,
        false_or,or_false]
      omega
  · exact iff_of_false (fun h => he (walls_subset U S h)) (fun h => he (hu h))

theorem actual : walls W S = edges := actual_aux W shared

theorem arc : Arc W (walls W S) path := by
  have he : (edgeList path).toFinset = edges := by decide +kernel
  rw [actual]
  refine ⟨⟨by decide,chain_of_internal (he.symm ▸ shared),by decide,by decide,
    by decide +kernel,he⟩,?_,?_,?_,shared⟩
  · change ¬ContourSplit.interior W (1319,1319)
    norm_num [ContourSplit.interior,cell_W]
  · change ¬ContourSplit.interior W (1319,1319)
    norm_num [ContourSplit.interior,cell_W]
  · norm_num [path,ContourSplit.interior,cell_W]

end Example

/-- A concrete aligned slice realizes the exceptional case. Whichever
pairing is used, all six edges form a single arc retained at every
temperature. -/
theorem coincident_example :
    ∃ (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (S : Finset Point) (l : List Vertex),
      let W := active V I a
      let C := walls W S
      Slice 1320 V I a ∧ S ⊆ W ∧ Aligned W S 3 ∧ C.card = 6 ∧ Arc W C l ∧
      start l = finish l ∧ start l ∈ concave V W ∧ (∀ p, Paired W p C → Runs W p C {C}) ∧
      ∀ θ : ℝ, keep W θ S = {C} := by
  have ha := Example.arc
  have hc : start Example.path = finish Example.path := rfl
  have ho : (walls Example.W Example.S).card = 6 :=
    (congrArg Finset.card Example.actual).trans (by decide +kernel)
  exact ⟨Example.box,Example.omissions,Example.layer,Example.S,Example.path,Example.slice,
    Example.subset,Example.aligned,ho,ha,hc,
    coincident_singleton (V := Example.box) (I := Example.omissions) (a := Example.layer)
      (S := Example.S) (l := Example.path) ha hc⟩

end
end Paper.RouteContour
