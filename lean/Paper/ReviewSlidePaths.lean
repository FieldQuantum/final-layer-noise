import Paper.ReviewSlideFamily

/-!
# Exact Pauli path weights for restricted and relaxed input strings
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

namespace Paths

variable {V : Type} [DecidableEq V]

def updates (D : Matching V) (p : Word V) :=
  (D.filter fun e => readPair p e ≠ (0,0)).card

def allowed (D : Matching V) (p q : Word V) :=
  (∀ x, idleWire D x → p x = q x) ∧
    ∀ e ∈ D, (readPair p e = (0,0) ↔ readPair q e = (0,0))

theorem successors (p : PairLabel) :
    (univ.filter fun q => 0 < pairKernel p q).card = if p = (0,0) then 1 else 15 := by
  by_cases hp : p = (0,0)
  · rw [if_pos hp]
    have he : (univ.filter fun q => 0 < pairKernel p q) = {(0,0)} := by
      ext q
      simp only [mem_filter,mem_univ,true_and,mem_singleton,pairKernel,if_pos hp]
      split_ifs <;> simp_all only [lt_self_iff_false,zero_lt_one,not_false_eq_true]
    rw [he,card_singleton]
  rw [if_neg hp]
  have he : (univ.filter fun q => 0 < pairKernel p q) = univ.erase (0,0) := by
    ext q
    simp only [mem_filter,mem_erase,mem_univ,true_and,and_true,pairKernel,if_neg hp]
    split_ifs with hq
    · exact iff_of_false (lt_irrefl _) (not_not.mpr hq)
    · exact iff_of_true (by norm_num) hq
  rw [he,card_erase_of_mem (mem_univ _),card_univ]
  decide

omit [DecidableEq V] in
theorem step (D : Matching V) (p q : Word V) :
    layerKernel D p q = if allowed D p q then (1/15:ℝ)^updates D p else 0 := by
  by_cases h : allowed D p q
  · rw [if_pos h,layerKernel,if_pos h.1]
    unfold updates
    rw [← prod_const,prod_filter]
    apply prod_congr rfl
    intro e he
    by_cases hp : readPair p e = (0,0)
    · simp [pairKernel,hp,(h.2 e he).mp hp]
    · have hq := mt (h.2 e he).mpr hp
      simp only [pairKernel,if_neg hp,if_neg hq,ne_eq,hp,not_false_eq_true,if_true,if_false]
  rw [if_neg h,layerKernel]
  split
  · rename_i hi
    have hn : ¬ ∀ e ∈ D, (readPair p e = (0,0) ↔ readPair q e = (0,0)) :=
      fun he => h ⟨hi,he⟩
    push_neg at hn
    obtain ⟨e,he,hn⟩ := hn
    apply prod_eq_zero he
    unfold pairKernel
    split_ifs <;> tauto
  · rfl

abbrev Route (V : Type) (t : ℕ) := Fin t → Word V

def start : (t : ℕ) → Route V t → Word V → Word V
  | 0,_,q => q
  | t+1,p,_ => start t (fun i => p i.succ) (p 0)

def count (E : ℕ → Matching V) : (t : ℕ) → Route V t → ℕ
  | 0,_ => 0
  | t+1,p => count E t (fun i => p i.succ) + updates (E t) (p 0)

def valid (E : ℕ → Matching V) : (t : ℕ) → Route V t → Word V → Prop
  | 0,_,_ => True
  | t+1,p,q => valid E t (fun i => p i.succ) (p 0) ∧ allowed (E t) (p 0) q

variable [Fintype V]

theorem path_sum (E : ℕ → Matching V) (c : Word V → ℝ) (t : ℕ) (q : Word V) :
    evolve E c t q = ∑ p : Route V t, if valid E t p q then
      c (start t p q) * (1/15:ℝ)^count E t p else 0 := by
  induction t generalizing q with
  | zero => simp [evolve,Route,start,count,valid]
  | succ t ih =>
    rw [evolve,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Word V)),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    rw [ih w,step,sum_mul]
    apply sum_congr rfl
    intro p _
    simp only [Fin.consEquiv_apply,valid,start,count,Fin.cons_zero,Fin.cons_succ,pow_add]
    by_cases hv : valid E t p w <;> by_cases ha : allowed (E t) w q <;> simp [hv,ha,mul_assoc]

def initial (A : Finset (Word V)) (q : Word V) : ℝ := if q ∈ A then 1 else 0

def paths (E : ℕ → Matching V) (A : Finset (Word V)) (t : ℕ) (q : Word V) :=
  univ.filter fun p : Route V t => valid E t p q ∧ start t p q ∈ A

theorem unit_path_sum (E : ℕ → Matching V) (A : Finset (Word V)) (t : ℕ) (q : Word V) :
    evolve E (initial A) t q = ∑ p ∈ paths E A t q, (1/15:ℝ)^count E t p := by
  rw [path_sum,paths,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : valid E t p q <;> simp [h,initial,ite_mul]

theorem compare (E : ℕ → Matching V) {A B : Finset (Word V)} (hs : A ⊆ B)
    (t : ℕ) (q : Word V) :
    paths E A t q ⊆ paths E B t q ∧
    0 ≤ evolve E (initial A) t q ∧ evolve E (initial A) t q ≤ evolve E (initial B) t q := by
  have h : paths E A t q ⊆ paths E B t q := by
    intro p hp
    have ⟨hu,hv,hi⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hu,hv,hs hi⟩
  rw [unit_path_sum,unit_path_sum]
  exact ⟨h,sum_nonneg fun _ _ => by positivity,
    sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity⟩

theorem positive_path (E : ℕ → Matching V) (A : Finset (Word V)) (t : ℕ) (q : Word V) :
    0 < evolve E (initial A) t q ↔ (paths E A t q).Nonempty := by
  rw [unit_path_sum]
  constructor
  · intro h
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    exact lt_irrefl _ h
  · exact fun h => sum_pos (fun _ _ => by positivity) h

def zWords (A : Finset (Finset V)) : Finset (Word V) :=
  univ.filter fun p => wordSupport p ∈ A ∧ ∀ i, p i = 0 ∨ p i = 3

theorem restricted_words {A : Finset (Finset V)} {U : Finset V}
    (h : A ⊆ U.powerset) (E : ℕ → Matching V) (t : ℕ) (q : Word V) :
    paths E (zWords A) t q ⊆ paths E (zWords U.powerset) t q ∧
    0 ≤ evolve E (initial (zWords A)) t q ∧
      evolve E (initial (zWords A)) t q ≤ evolve E (initial (zWords U.powerset)) t q := by
  refine compare _ ?_ _ _
  intro p hp
  have ⟨hm,ha,hz⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,h ha,hz⟩

theorem restricted_paths {L d K r : ℕ} (P : Plan L d K r) (M : Finset (Site L))
    (h : Nonempty P.Wire) (a : P.Pattern M) (q : Word P.Wire) :
    let E : ℕ → Matching P.Wire := fun j => {P.edge h j}
    let c := selected P.relaxedSites P.marks (P.family M a)
    let t := P.activeList.length
    P.restrictedCoeff M h a q = ∑ p : Route P.Wire t, if valid E t p q then
      c (start t p q) * (1/15:ℝ)^count E t p else 0 := by
  exact path_sum _ _ _ _

end Paths

end
end Paper.ReviewSlide
