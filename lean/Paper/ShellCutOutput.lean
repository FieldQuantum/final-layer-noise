import Paper.ShellCutOperator
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Output and fresh-wire operators in S11

The two-copy register uses a one-element auxiliary factor. All products
are taken in an arbitrary repetition-free order. The site swaps commute,
and the resulting expressions depend only on the underlying set.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset Matrix FinalLayer
open scoped Kronecker symmDiff
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

abbrev Copies (W : Type) := Register W Unit × Register W Unit

def F (H : Finset W) : Mat (Copies W) := jointSwap H (fun _ : Unit => 1)

def O (U : Finset W) : Mat (Copies W) := ∑ H, (seed U H : ℂ) • F H

def omegaSite (x : W) : Mat (Copies W) := (1/6:ℂ) • (1 + F {x})

theorem F_apply (H : Finset W) (u v : Copies W) :
    F H u v = if v = jointExchange H u then 1 else 0 := by
  simp [F,jointSwap]

theorem F_empty : F (∅ : Finset W) = 1 := by
  ext u v
  rw [F_apply,Matrix.one_apply]
  have h : jointExchange (∅ : Finset W) u = u := by
    ext i <;> simp [jointExchange,patched]
  simp only [h,eq_comm]

theorem F_mul (H K : Finset W) : F H * F K = F (H ∆ K) := by
  ext u v
  have h : jointExchange K (jointExchange H u) = jointExchange (H ∆ K) u := by
    ext i <;> by_cases h₁ : i ∈ H <;> by_cases h₂ : i ∈ K <;>
      simp [jointExchange,patched,Finset.mem_symmDiff,h₁,h₂]
  simp only [Matrix.mul_apply,F_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true,h]

theorem F_commute (H K : Finset W) : Commute (F H) (F K) := by
  rw [Commute, SemiconjBy,F_mul,F_mul,symmDiff_comm]

theorem O_powerset (U : Finset W) :
    O U = ((2/3:ℂ)^U.card) • ∑ H ∈ U.powerset, F H := by
  unfold O
  rw [← sum_subset (subset_univ U.powerset) (f := fun H => (seed U H : ℂ) • F H)
    (by
      intro H _ hn
      have h : ¬H ⊆ U := fun hs => hn (mem_powerset.mpr hs)
      simp [seed_value,h]), Finset.smul_sum]
  refine sum_congr rfl fun H hH => ?_
  simp [seed_value,mem_powerset.mp hH]

theorem O_empty : O (∅ : Finset W) = 1 := by
  simp [O_powerset,F_empty]

theorem O_insert {x : W} {U : Finset W} (hx : x ∉ U) :
    O (insert x U) = ((2/3:ℂ) • (1 + F {x})) * O U := by
  have hs : ∑ H ∈ U.powerset, F (insert x H) = F {x} * ∑ H ∈ U.powerset, F H := by
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun H hH => ?_
    have hn : x ∉ H := fun h => hx (mem_powerset.mp hH h)
    have he : ({x} : Finset W) ∆ H = insert x H := by
      ext y
      by_cases hy : y = x
      · simp [hy,Finset.mem_symmDiff,hn]
      simp [Finset.mem_symmDiff,hy]
    rw [F_mul,he]
  rw [O_powerset,O_powerset,sum_powerset_insert hx,hs,card_insert_of_not_mem hx,
    pow_succ',Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.one_mul]

theorem O_eq (l : List W) (hl : l.Nodup) :
    O l.toFinset = (l.map fun x => (2/3:ℂ) • (1 + F {x})).prod := by
  induction l with
  | nil => simp [O_empty]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,O_insert (by simpa using hx),ih hn,List.map_cons,List.prod_cons]

theorem omega_eq (l : List W) (hl : l.Nodup) :
    ((4:ℂ)^l.length)⁻¹ • O l.toFinset = (l.map omegaSite).prod := by
  induction l with
  | nil => simp [O_empty]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,O_insert (by simpa using hx),List.length_cons,List.map_cons,
      List.prod_cons,← ih hn,omegaSite, Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_smul,pow_succ,mul_inv]
    congr 1
    ring

/-- The enlarged output observable, computed in the Pauli basis
before averaging any retained two-qubit gates. -/
theorem O_relaxed (U : Finset W) :
    O U = ∑ p, (relaxed U p : ℂ) •
      (jointPauli p (fun _ : Unit => 1) ⊗ₖ jointPauli p (fun _ : Unit => 1)) := by
  unfold O F
  simp_rw [← jointSwap_expansion, Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [relaxed_expansion,Complex.ofReal_sum, Finset.sum_smul]
  simp only [Complex.ofReal_mul]

theorem omega_single (x : W) :
    omegaSite x = (1/4:ℂ) • O {x} := by
  simpa only [List.map_singleton,List.prod_singleton,List.length_singleton,pow_one,
    one_div,List.toFinset_cons,List.toFinset_nil,insert_empty_eq] using
    (omega_eq [x] (by simp)).symm

end
end Paper.ShellCut
