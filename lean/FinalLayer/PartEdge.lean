import FinalLayer.Partition

/-! When an edge stays in one region, the transition kernel factors
as its local update times an identity kernel in each other region. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}
    (tag : V → Fin r) (e : V × V)

theorem section_clear (S : Finset V) (he : tag e.1 = tag e.2) (i : Fin r) :
    (sectionOf tag (clearEdge e S) i).val =
      if i = tag e.1 then clearEdge e (sectionOf tag S i).val else (sectionOf tag S i).val := by
  ext x
  by_cases h : i = tag e.1
  · simp only [if_pos h,clearEdge,sectionOf,mem_filter,mem_erase]
    tauto
  simp only [if_neg h,clearEdge,sectionOf,mem_filter,mem_erase]
  have hx (ht : tag x = i) : x ≠ e.1 ∧ x ≠ e.2 :=
    ⟨fun h₁ => h (ht.symm.trans (congrArg tag h₁)),
      fun h₂ => h ((ht.symm.trans (congrArg tag h₂)).trans he.symm)⟩
  tauto

theorem section_fill (S : Finset V) (he : tag e.1 = tag e.2) (i : Fin r) :
    (sectionOf tag (fillEdge e S) i).val =
      if i = tag e.1 then fillEdge e (sectionOf tag S i).val else (sectionOf tag S i).val := by
  ext x
  by_cases hx : x = e.1
  · subst x
    by_cases h : i = tag e.1 <;> simp [h,Ne.symm,sectionOf,fillEdge]
  by_cases hy : x = e.2
  · subst x
    by_cases h : i = tag e.1 <;> simp [← he,h,sectionOf,fillEdge]
    tauto
  by_cases h : i = tag e.1 <;> simp [sectionOf,fillEdge,h,hx,hy]

def partKernel (i : Fin r) (S T : Piece tag i) :=
  if i = tag e.1 then labelWeight e S.val T.val else if S = T then 1 else 0

def restDelta (S T : Finset V) :=
  ∏ i ∈ univ.erase (tag e.1),
    if (sectionOf tag S i).val = (sectionOf tag T i).val then (1:ℝ) else 0

theorem split_delta (S T : Finset V) :
    (if S = T then (1:ℝ) else 0) =
      (if (sectionOf tag S (tag e.1)).val = (sectionOf tag T (tag e.1)).val then 1 else 0) *
      restDelta tag e S T := by
  rw [label_delta tag S T,← mul_prod_erase _ _ (mem_univ (tag e.1))]
  rfl

theorem split_kernel (S T : Finset V) (he : tag e.1 = tag e.2) :
    labelWeight e S T =
      ∏ i, partKernel tag e i (sectionOf tag S i) (sectionOf tag T i) := by
  have hr : restDelta tag e (clearEdge e S) T = restDelta tag e S T := by
    apply prod_congr rfl
    intro i hi
    rw [section_clear tag e S he i,if_neg (mem_erase.mp hi).1]
  have hb : restDelta tag e (fillEdge e S) T = restDelta tag e S T := by
    apply prod_congr rfl
    intro i hi
    rw [section_fill tag e S he i,if_neg (mem_erase.mp hi).1]
  have h₀ : (∏ i ∈ univ.erase (tag e.1),
      partKernel tag e i (sectionOf tag S i) (sectionOf tag T i)) = restDelta tag e S T := by
    apply prod_congr rfl
    intro i hi
    simp only [partKernel,if_neg (mem_erase.mp hi).1,Subtype.val_inj]
  rw [← mul_prod_erase _ _ (mem_univ (tag e.1)),h₀,partKernel,if_pos rfl]
  have hl (x : V) (hx : tag x = tag e.1) :
      x ∈ (sectionOf tag S (tag e.1)).val ↔ x ∈ S := by simp [sectionOf,hx]
  simp only [labelWeight,moveSwap,hl e.1 rfl,hl e.2 he.symm]
  by_cases hs : e.1 ∈ S ↔ e.2 ∈ S
  · simp only [if_pos hs]
    exact split_delta tag e S T
  simp only [if_neg hs]
  rw [split_delta tag e (clearEdge e S) T,split_delta tag e (fillEdge e S) T,
    hr,hb,section_fill tag e S he,section_clear tag e S he,if_pos rfl,if_pos rfl]
  ring

end
end FinalLayer
