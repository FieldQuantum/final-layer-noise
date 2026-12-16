import FinalLayer.SwapFlow

/-! Split a complete swap configuration along an arbitrary partition
of the wire set. No rectangular shape or independence of the input
state is needed here. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}

def region (tag : V → Fin r) (i : Fin r) := univ.filter fun x => tag x = i
abbrev Piece (tag : V → Fin r) (i : Fin r) := ↥(region tag i).powerset

def sectionOf (tag : V → Fin r) (S : Finset V) (i : Fin r) : Piece tag i :=
  ⟨S.filter (fun x => tag x = i), mem_powerset.mpr (filter_subset_filter _ (subset_univ S))⟩

def assemble (tag : V → Fin r) (s : ∀ i, Piece tag i) : Finset V :=
  univ.biUnion fun i => (s i).val

theorem assemble_sections (tag : V → Fin r) (S : Finset V) :
    assemble tag (sectionOf tag S) = S := by
  ext x
  simp [assemble,sectionOf]

theorem section_assemble (tag : V → Fin r) (s : ∀ i, Piece tag i) :
    sectionOf tag (assemble tag s) = s := by
  funext i
  apply Subtype.ext
  ext x
  simp only [sectionOf,assemble,mem_filter,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,hj⟩,hi⟩
    have hx : tag x = j := (mem_filter.mp (mem_powerset.mp (s j).property hj)).2
    rwa [hx.symm.trans hi] at hj
  intro hx
  exact ⟨⟨i,hx⟩,(mem_filter.mp (mem_powerset.mp (s i).property hx)).2⟩

def splitEquiv (tag : V → Fin r) : Finset V ≃ (∀ i, Piece tag i) :=
  ⟨sectionOf tag,assemble tag,assemble_sections tag,section_assemble tag⟩

def partSeed (tag : V → Fin r) (U : Finset V) (i : Fin r) (A : Piece tag i) :=
  ∏ x ∈ region tag i, factorSeed (color U x) (color A.val x)

theorem split_seed (tag : V → Fin r) (U S : Finset V) :
    seed U S = ∏ i, partSeed tag U i (sectionOf tag S i) := by
  rw [seed,← Finset.prod_fiberwise _ tag]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro x hx
  simp [color,sectionOf,(mem_filter.mp hx).2]

theorem label_delta (tag : V → Fin r) (S T : Finset V) :
    (if S = T then (1:ℝ) else 0) =
      ∏ i, if (sectionOf tag S i).val = (sectionOf tag T i).val then (1:ℝ) else 0 := by
  rw [Finset.prod_boole]
  have he : S = T ↔ ∀ i ∈ (univ : Finset (Fin r)),
      (sectionOf tag S i).val = (sectionOf tag T i).val := by
    refine ⟨fun h i _ => by rw [h],fun h => ?_⟩
    exact (splitEquiv tag).injective (funext fun i => Subtype.ext (h i (mem_univ i)))
  split_ifs <;> tauto

end
end FinalLayer
