import Paper.RouteSwapTensorIdle
import Paper.RouteSwapTensorCoefficients

/-!
# Restricting the actual output supports by rectangle

Each local support test sees exactly its own active support and its own
idle selection. In particular, the independent factors used in the tensor
comparison are derived from the physical joint record.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.ShellCut
open Paper.DepthGeometry Paper.ReviewSlide.Words
open scoped Classical
noncomputable section

variable {L d ℓ r : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop) (a : (F.cut σ hw).Pattern M)

def idleSupport (i : Fin r) : Labels :=
  (sectionOf (idleTag F σ hw M) a i).val.image fun v => siteToPoint v.1

theorem idle_subset_box (i : Fin r) : idleSupport F σ hw M a i ⊆ F.J σ i := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  rw [← (mem_filter.mp hv).2]
  exact idle_mem F σ hw M v

def valid (i : Fin r) (S : Finset (F.cut σ hw).Wire) : Prop :=
  (∀ v ∈ S, v.1 ∈ (F.cut σ hw).allowed ∩ M) ∧
    allow i (S.image (F.cut σ hw).point ∪ idleSupport F σ hw M a i)

theorem split_output (S : Finset (F.cut σ hw).Wire)
    (hs : ∀ v ∈ S, v.1 ∈ (F.cut σ hw).allowed ∩ M) (i : Fin r) :
    (((F.cut σ hw).combine M S a).image fun v => siteToPoint v.1) ∩ (F.V i).sites =
      (sectionOf (F.tag σ hw) S i).val.image (F.cut σ hw).point ∪ idleSupport F σ hw M a i := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hb⟩ := mem_inter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rcases (mem_filter.mp hx).2 with ⟨v,hv,he⟩ | ⟨v,hv,he⟩
    · rw [← he] at hb ⊢
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨hv,(F.tag_eq σ hw v i).mpr hb⟩))
    · rw [← he] at hb ⊢
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨hv,(idleTag_eq F σ hw M v i).mpr hb⟩))
  intro hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨mem_image.mpr ⟨⟨v.1,hs v hv⟩,mem_filter.mpr
      ⟨mem_univ _,Or.inl ⟨v,hv,rfl⟩⟩,rfl⟩,(F.tag_eq σ hw v i).mp ht⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨mem_image.mpr ⟨⟨v.1,v.2.1⟩,mem_filter.mpr
      ⟨mem_univ _,Or.inr ⟨v,hv,rfl⟩⟩,rfl⟩,(idleTag_eq F σ hw M v i).mp ht⟩

theorem family_iff (S : Finset (F.cut σ hw).Wire) :
    S ∈ (F.cut σ hw).family M (F.Accept allow) a ↔
      ∀ i, valid F σ hw M allow a i (sectionOf (F.tag σ hw) S i).val := by
  constructor
  · intro h
    obtain ⟨hs,hkeep⟩ := mem_filter.mp h
    have hx (v) (hv : v ∈ S) := (mem_filter.mp (mem_powerset.mp hs hv)).2
    intro i
    refine ⟨fun v hv => hx v (mem_filter.mp hv).1,?_⟩
    rw [← split_output F σ hw M a S hx i]
    exact hkeep i
  intro h
  have hs (v) (hv : v ∈ S) : v.1 ∈ (F.cut σ hw).allowed ∩ M :=
    (h (F.tag σ hw v)).1 v (mem_filter.mpr ⟨hv,rfl⟩)
  refine mem_filter.mpr ⟨mem_powerset.mpr (fun v hv => mem_filter.mpr ⟨mem_univ _,hs v hv⟩),?_⟩
  intro i
  rw [split_output F σ hw M a S hs i]
  exact (h i).2

def boxSeed (i : Fin r) (p : Part (F.tag σ hw) i) : ℝ :=
  if valid F σ hw M allow a i (wordSupport p.val) then
    free (F.tag σ hw) (F.cut σ hw).relaxedSites i p else 0

theorem boxSeed_bounds (i : Fin r) (p : Part (F.tag σ hw) i) :
    0 ≤ boxSeed F σ hw M allow a i p ∧
      boxSeed F σ hw M allow a i p ≤ free (F.tag σ hw) (F.cut σ hw).relaxedSites i p := by
  have hn : 0 ≤ free (F.tag σ hw) (F.cut σ hw).relaxedSites i p := by
    have h := selected_bound (F.cut σ hw).relaxedSites (fun _ : Fin 0 => ∅) ∅ p.val
    exact h.1.trans h.2
  unfold boxSeed
  split
  · exact ⟨hn,le_rfl⟩
  exact ⟨le_rfl,hn⟩

theorem selected_product (p : Word (F.cut σ hw).Wire) :
    selected (F.cut σ hw).relaxedSites (fun _ : Fin 0 => ∅)
      ((F.cut σ hw).family M (F.Accept allow) a) p =
    ∏ i, boxSeed F σ hw M allow a i (splitWord (F.tag σ hw) p i) := by
  have he : wordSupport p ∈ (F.cut σ hw).family M (F.Accept allow) a ∧
      hitsAll (fun _ : Fin 0 => ∅) (wordSupport p) ↔ ∀ i, valid F σ hw M allow a i
        (wordSupport (splitWord (F.tag σ hw) p i).val) := by
    simp only [Paper.ReviewSlide.Words.support]
    exact ⟨fun h => (family_iff F σ hw M allow a _).mp h.1,
      fun h => ⟨(family_iff F σ hw M allow a _).mpr h,by simp [hitsAll]⟩⟩
  unfold selected boxSeed
  rw [Fintype.prod_ite_zero]
  by_cases ht : ∀ i, valid F σ hw M allow a i (wordSupport (splitWord (F.tag σ hw) p i).val)
  · rw [if_pos (he.mpr ht),if_pos ht]
    exact allowed (F.tag σ hw) (F.cut σ hw).relaxedSites p
  rw [if_neg (mt he.mp ht),if_neg ht]

variable (h : Nonempty (F.cut σ hw).Wire)

def boxCoeff := coeff (F.tag σ hw) (boxSeed F σ hw M allow a) ((F.cut σ hw).edge h)
  (F.cut σ hw).activeList.length

/-- Product of the restricted input-side coefficients in the paper's cut. -/
theorem input_product (q : ∀ i, Part (F.tag σ hw) i) :
    (F.cut σ hw).inputCoeff M (F.Accept allow) h a (joinWord (F.tag σ hw) q) =
      ∏ i, boxCoeff F σ hw M allow a h i (q i) := by
  unfold Cut.inputCoeff
  rw [split_evolve (F.tag σ hw) _ _ (selected_product F σ hw M allow a)
    _ _ (F.edge_inside σ hw h),split_join]
  rfl

theorem same_idle_coeff (a' : (F.cut σ hw).Pattern M) (i : Fin r)
    (ha : sectionOf (idleTag F σ hw M) a i = sectionOf (idleTag F σ hw M) a' i) :
    boxCoeff F σ hw M allow a h i = boxCoeff F σ hw M allow a' h i := by
  unfold boxCoeff
  have he : idleSupport F σ hw M a i = idleSupport F σ hw M a' i := by
    unfold idleSupport
    rw [ha]
  generalize (F.cut σ hw).activeList.length = t
  induction t with
  | zero =>
    funext p
    simp only [coeff,boxSeed,valid,he]
    split_ifs <;> rfl
  | succ t ih => simp only [coeff,ih]

end
end Paper.RouteSwapTensor
