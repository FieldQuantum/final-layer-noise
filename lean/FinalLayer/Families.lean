import FinalLayer.Activities

/-! Relaxing the unique family of components to all unordered subfamilies
gives a product bound. Empty supports are counted explicitly. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

open scoped Classical in
def animals (D : Finset Point) (P : Finset Point → Prop) :=
  D.powerset.filter fun C => island touch C ∧ P C

theorem animals_mem {D C : Finset Point} {P : Finset Point → Prop} :
    C ∈ animals D P ↔ C ⊆ D ∧ island touch C ∧ P C := by
  classical
  simp only [animals,mem_filter,mem_powerset]

theorem family_mass (D : Finset Point) (P : Finset Point → Prop)
    (mono : ∀ V W : Finset Point, V ⊆ W → P V → P W)
    (F : Finset (Finset Point)) (hf : ∀ W ∈ F, W ⊆ D ∧ blanket touch W P)
    {z : ℝ} (hz : 0 ≤ z) :
    (∑ W ∈ F, z^W.card) ≤ exp (∑ C ∈ animals D P, z^C.card) := by
  classical
  let L := animals D P
  have ex : ∀ W ∈ F, ∃ A ∈ L.powerset,
      A.biUnion id = W ∧ (∑ C ∈ A, C.card) = W.card := by
    intro W hw
    obtain ⟨A,ha,he,hc⟩ := component_family mono (hf W hw).2
    refine ⟨A,mem_powerset.mpr ?_,he,hc⟩
    intro C hC
    apply animals_mem.mpr
    refine ⟨?_,ha C hC⟩
    intro x hx
    apply (hf W hw).1
    rw [← he]
    exact mem_biUnion.mpr ⟨C,hC,hx⟩
  choose! a ha hu hc using ex
  have hin : Set.InjOn a (↑F : Set (Finset Point)) := by
    intro A hA B hB he
    rw [← hu A hA,← hu B hB,he]
  have he : (∑ W ∈ F, z^W.card) = ∑ A ∈ F.image a, ∏ C ∈ A, z^C.card := by
    rw [sum_image hin]
    apply sum_congr rfl
    intro W hw
    rw [prod_pow_eq_pow_sum,hc W hw]
  have hs : F.image a ⊆ L.powerset := by
    intro A hA
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hA
    exact ha W hw
  rw [he]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg (fun _ _ => by positivity))).trans
  rw [← prod_one_add,exp_sum]
  exact prod_le_prod (fun _ _ => by positivity) (fun C _ => by
    rw [add_comm]; exact add_one_le_exp _)

theorem bound_large (n R : ℕ) :
    partitionZ (grid n) (truth (largeEvent R)) (activity^2) ≤
      exp (2*((n:ℝ)^2 * exp (-(1:ℝ)*R))) - 1 := by
  let F := family (grid n) (truth (largeEvent R))
  let Q := fun C : Finset Point => R ≤ C.card
  have hn : ∅ ∉ F := fun h => by simpa using (large_support h).1
  have hh := family_mass (grid n) Q (fun _ _ h h' => le_trans h' (card_le_card h))
    (insert ∅ F) (by
      intro W hw
      rcases mem_insert.mp hw with rfl | h
      · simp [blanket]
      · exact ⟨mem_powerset.mp (mem_filter.mp h).1,(large_support h).2⟩)
    (sq_nonneg activity)
  rw [sum_insert hn,card_empty,pow_zero,add_comm] at hh
  have hr := large_mass (grid n) R (animals (grid n) Q) (fun _ h => animals_mem.mp h)
  rw [show (grid n).card = n^2 by simp [grid,sq],Nat.cast_pow] at hr
  rw [le_sub_iff_add_le,neg_mul,one_mul]
  apply hh.trans
  apply exp_le_exp.mpr
  apply hr.trans
  linarith [show 0 ≤ (n:ℝ)^2*exp (-(R:ℝ)) by positivity]

theorem bound_holes (D P : Finset Point) (hP : Set.InjOn Prod.fst (↑P : Set Point)) :
    partitionZ D (truth (holesEvent P)) (activity^2) ≤ exp (-(1:ℝ)*P.card) := by
  classical
  let F := family D (truth (holesEvent P))
  let Q := fun C : Finset Point => ∃ p ∈ P, meets p C
  let L := animals D Q
  have hm : ∀ A B : Finset Point, A ⊆ B → Q A → Q B := by
    rintro A B h ⟨p,hp,ha,hb⟩
    exact ⟨p,hp,image_mono Prod.fst h ha,image_mono Prod.snd h hb⟩
  have hu := family_mass D Q hm F (fun _ h =>
    ⟨mem_powerset.mp (mem_filter.mp h).1,(holes_support h hP).2⟩) activity_pos.le
  have hv : (∑ C ∈ L, activity^C.card) ≤ (P.card:ℝ) := by
    have he := sum_cover L P (fun C => activity^C.card) (fun C p => meets p C)
      (fun _ _ => pow_nonneg activity_pos.le _) (fun _ h => (animals_mem.mp h).2.2)
    apply he.trans
    have h₁ (p : Point) : (∑ C ∈ L with meets p C, activity^C.card) ≤ 1 := by
      apply anchor_mass D p
      intro C hc
      obtain ⟨h,hc'⟩ := mem_filter.mp hc
      exact ⟨(animals_mem.mp h).1,(animals_mem.mp h).2.1,hc'⟩
    exact (sum_le_sum (fun p _ => h₁ p)).trans (by simp)
  have hx := hu.trans (exp_le_exp.mpr hv)
  have hz : exp (-(1:ℝ)*P.card) = exp (-2*P.card)*exp (P.card:ℝ) := by
    rw [← exp_add]; congr 1; ring
  rw [hz]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro W hw
  rw [sq,mul_pow]
  exact mul_le_mul_of_nonneg_right (activity_tail (holes_support hw hP).1)
    (pow_nonneg activity_pos.le _)

end
end FinalLayer
