import FinalLayer.BasisChange

/-! Relax every subset of the permitted output sites. An occupied Pauli
has coefficient 1/3 after the one-site rotation. The swap representation
assigns (2/3)^|U| to every subset of U. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


def factorSeed (allow selected : Bool) : ℝ :=
  if allow then 2/3 else if selected then 0 else 1

def relaxedSite (allow : Bool) (a : PLabel) : ℝ :=
  if a = 0 then 1 else if allow then 1/3 else 0

theorem initial_identity (allow : Bool) (a : PLabel) :
    relaxedSite allow a =
    factorSeed allow true * siteMass true a + factorSeed allow false * siteMass false a := by
  cases allow <;> by_cases ha : a = 0 <;> norm_num [relaxedSite,factorSeed,siteMass,ha]

variable {V : Type} [DecidableEq V] [Fintype V]

def seed (U S : Finset V) : ℝ :=
  ∏ i, factorSeed (color U i) (color S i)

def relaxed (U : Finset V) (p : Word V) : ℝ :=
  ∏ i, relaxedSite (color U i) (p i)

theorem seed_value (U S : Finset V) :
    seed U S = if S ⊆ U then (2/3:ℝ)^U.card else 0 := by
  by_cases hs : S ⊆ U
  · rw [if_pos hs,seed]
    have h (i) : factorSeed (color U i) (color S i) = if i ∈ U then (2/3:ℝ) else 1 := by
      by_cases he : i ∈ U
      · simp [factorSeed,color,he]
      simp [factorSeed,color,he,show i ∉ S from mt (@hs i) he]
    simp_rw [h]
    rw [Finset.prod_ite,filter_mem_eq_inter,univ_inter,prod_const,prod_const_one,mul_one]
  rw [if_neg hs,seed]
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
  exact prod_eq_zero (mem_univ x) (by simp [factorSeed,color,hx,hx'])

theorem relaxed_expansion (U : Finset V) (p : Word V) :
    relaxed U p = ∑ S, seed U S * swapCoeff S p := by
  unfold relaxed
  simp_rw [initial_identity]
  rw [Finset.prod_add]
  change (∑ S : Finset V, _) = _
  apply sum_congr rfl
  intro S _
  rw [seed,swap_mass_prod,← prod_mul_distrib]
  symm
  rw [← Finset.prod_sdiff (subset_univ S),mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [color,hi]
  apply prod_congr rfl
  intro i hi
  simp [color,(mem_sdiff.mp hi).2]

end
end FinalLayer
