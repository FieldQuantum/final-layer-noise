import Paper.ArxivBoxRate
import Paper.ReviewSlideLocal

/-!
# SM S3, selecting a V2 box from the two local masks

The occupied set is restricted to the selected copy **inside** the rectangle.
The copy, rectangle and set all precede quantification over extensions.
The mass bound for the actual Haar circuit is in `Paper.ArxivBoxPhysical`.
-/

set_option autoImplicit false
namespace Paper.ArxivBox
open Finset Real FinalLayer Paper.CoarseGrid
open Paper.CycleCircuit.Local (threshold)
open Paper.ReviewSlide (Box boxCost)

variable {L d K : ℕ} {S₁ S₂ : Labels} {v : Point}

private theorem side_eq (M : ℕ) (S V : Labels) :
    (S ∩ V) ∩ artificialCells M V = S ∩ artificialCells M V := by
  classical
  have hs : artificialCells M V ⊆ V := filter_subset _ _
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hs]

/-- Agreement on the neighborhood determines the occupied subset of the box. -/
theorem restrict_eq {S T U V : Labels} (h : S ∩ U = T ∩ U) (hv : V ⊆ U) :
    S ∩ V = T ∩ V := by
  exact ArxivRectangle.restrict_inter h hv

theorem cost_le (hd : threshold ≤ d) (hm : d ≤ K^4) (B : Box L d K)
    (hr : ArxivRectangle.Regime K B.k B.b) :
    boxCost B ≤ exp (-(1/46080:ℝ)*d*B.k) :=
  exp_le_exp.mpr (absorb hd hm B.positive hr).2

theorem cost_le_depth (B : Box L d K) :
    exp (-(1/46080:ℝ)*d*B.k) ≤ exp (-(1/46080:ℝ)*d) := by
  have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ B.k by exact_mod_cast
    (show 1 ≤ B.k from B.positive)) (Nat.cast_nonneg (α := ℝ) d)
  exact exp_le_exp.mpr (by linarith only [h])

/-- A single V2 box works simultaneously for all mask extensions. Its
fields record the side lengths, the empty-cell count, k ≥ 1 and 2b ≤ k. -/
theorem select_local (hd : threshold ≤ d) (hm : d ≤ K^4)
    (hv : v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K S₁ S₂) :
    ∃ (copy : Bool) (B : Box L d K),
      B.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
      ArxivRectangle.Branch (ReviewSlide.count L d K) K S₁ S₂ v copy B.cells B.k B.b ∧
      boxCost B ≤ exp (-(1/46080:ℝ)*d*B.k) ∧
      ∀ T₁ T₂ : Labels,
        T₁ ∩ nhbdCells (ReviewSlide.count L d K) K v =
          S₁ ∩ nhbdCells (ReviewSlide.count L d K) K v →
        T₂ ∩ nhbdCells (ReviewSlide.count L d K) K v =
          S₂ ∩ nhbdCells (ReviewSlide.count L d K) K v →
        B.occupied = (if copy then T₂ else T₁) ∩ B.cells ∧
        ArxivRectangle.Branch (ReviewSlide.count L d K) K T₁ T₂ v copy B.cells B.k B.b := by
  have hK : 8 ≤ K := le_trans (by decide) (width_large hd hm).1
  obtain ⟨a,b,c,e,copy,ha,hc,hb,he,hheight,hwidth,hV,hl⟩ :=
    ArxivRectangle.select_local hK hv
  let V := Icc a b ×ˢ Icc c e
  let S := if copy then S₂ else S₁
  let M := ReviewSlide.count L d K * K
  obtain ⟨hk,hem,hr⟩ := hl S₁ S₂ rfl rfl
  have hbranch : ArxivRectangle.Branch (ReviewSlide.count L d K) K S₁ S₂ v copy V
      (S ∩ V).card ((S ∩ V) ∩ artificialCells M V).card := by
    rw [side_eq]
    exact hr
  have hreg := hbranch.regime
  let B : Box L d K := ⟨a,b,c,e,S ∩ V,ha,hc,hb,he,hwidth,hheight,
    inter_subset_right,hk,hem,(absorb hd hm hk hreg).1⟩
  refine ⟨copy,B,hV,hbranch,cost_le hd hm B hreg,?_⟩
  intro T₁ T₂ h₁ h₂
  refine ⟨?_,hbranch.extend hK (ArxivBoundaryMark.defects_sub _ _ _ _ hv) h₁ h₂⟩
  change (if copy then S₂ else S₁) ∩ V = (if copy then T₂ else T₁) ∩ V
  split
  · exact (restrict_eq h₂ hV).symm
  · exact (restrict_eq h₁ hV).symm

/-- The form used in the separated-family product over green centers. -/
theorem select (hd : threshold ≤ d) (hm : d ≤ K^4)
    (hv : v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K S₁ S₂) :
    ∃ (copy : Bool) (B : Box L d K),
      B.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
      B.occupied = (if copy then S₂ else S₁) ∩ B.cells ∧
      boxCost B ≤ exp (-(1/46080:ℝ)*d) := by
  obtain ⟨copy,B,hV,_,hc,hl⟩ := select_local hd hm hv
  exact ⟨copy,B,hV,(hl S₁ S₂ rfl rfl).1,hc.trans (cost_le_depth B)⟩

end Paper.ArxivBox
