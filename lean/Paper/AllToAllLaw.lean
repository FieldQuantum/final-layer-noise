import Paper.AllToAllCrossings
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators

/-! Independent all-to-all schedules. The sample space at depth d is the complete
function space from Fin d to the set of perfect matchings. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset
noncomputable section

section Average
variable {I J : Type} [Fintype I] [Fintype J]

/-- Normalized expectation on a finite sample space. Nonemptiness is established
from the parity of the number of qubits before using the probability law. -/
def avg (f : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, f i

theorem avg_const [Nonempty I] (a : ℝ) : avg (fun _ : I => a) = a := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [avg, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ h]

theorem avg_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : avg f = avg g := by
  rw [funext h]

theorem avg_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => h i)

theorem avg_add (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by rw [avg, avg, avg, sum_add_distrib,mul_add]

theorem avg_sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by rw [avg, avg, avg, sum_sub_distrib,mul_sub]

theorem avg_mul (a : ℝ) (f : I → ℝ) : avg (fun i => a * f i) = a * avg f := by
  rw [avg,avg,← mul_sum,mul_left_comm]

theorem avg_mul_right (f : I → ℝ) (a : ℝ) : avg (fun i => f i * a) = avg f * a := by
  rw [avg,avg,← sum_mul,mul_assoc]

theorem avg_sum (f : I → J → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg]
  rw [sum_comm, mul_sum]

theorem avg_equiv (e : I ≃ J) (f : J → ℝ) :
    avg (fun i => f (e i)) = avg f := by
  rw [avg,avg,e.sum_comp,Fintype.card_congr e]

theorem avg_prod (f : I × J → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type, ← mul_sum]
  rw [mul_inv, mul_assoc]

end Average

variable {V : Type} [LinearOrder V] [Fintype V]

/-- All perfect matchings, with each unoriented matching appearing once. -/
abbrev Layer (V : Type) [LinearOrder V] [Fintype V] := ↥(pairings (univ : Finset V))

/-- Independent matching choices, indexed by chronological layer. -/
abbrev Schedule (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) := Fin d → Layer V

variable {d : ℕ}

theorem layer_nonempty (heven : Even (Fintype.card V)) : Nonempty (Layer V) := by
  obtain ⟨M,hM⟩ := pairings_nonempty (W := (univ : Finset V)) (by rwa [card_univ])
  exact ⟨⟨M,hM⟩⟩

theorem layer_perfect (M : Layer V) : Perfect univ M.val := mem_pairings.mp M.property

/-- Flatten matchings in chronological order, with a fixed serialization within
each matching. All gates in one matching act on disjoint pairs. -/
def edges (σ : Schedule V d) : List (V × V) :=
  (List.ofFn (fun i => (σ i).val.toList)).flatten

theorem edges_zero (σ : Schedule V 0) : edges σ = [] := by simp [edges]

theorem edges_succ (σ : Schedule V (d+1)) :
    edges σ = (σ 0).val.toList ++ edges (fun i : Fin d => σ i.succ) := by
  simp only [edges,List.ofFn_succ,List.flatten_cons]

theorem proper_edges (σ : Schedule V d) : ∀ e ∈ edges σ, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨l,hl,he⟩ := List.mem_flatten.mp he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact ((layer_perfect (σ i)).proper e (mem_toList.mp he)).1.ne

theorem edges_last (σ : Schedule V d) (M : Layer V) :
    edges (Fin.snoc (α := fun _ : Fin (d+1) => Layer V) σ M) = edges σ ++ M.val.toList := by
  unfold edges
  rw [List.ofFn_succ']
  simp only [Fin.snoc_last, Fin.snoc_castSucc, List.concat_eq_append, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Fresh matching is independent of the past schedule. -/
theorem avg_edges_succ (d : ℕ) (f : List (V × V) → ℝ) :
    avg (fun σ : Schedule V (d+1) => f (edges σ)) =
      avg (fun σ : Schedule V d => avg (fun M : Layer V => f (edges σ ++ M.val.toList))) := by
  let e : Schedule V d × Layer V ≃ Schedule V (d+1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Layer V))
  rw [← avg_equiv e, avg_prod]
  apply avg_congr
  intro σ
  apply avg_congr
  intro M
  exact congrArg f (edges_last σ M)

theorem layer_multiplier (heven : Even (Fintype.card V)) (H : Finset V) :
    avg (fun M : Layer V => multiplier H M.val) ≤
      (9/10 : ℝ)^((min H.card Hᶜ.card + 1)/2) := by
  have h := crossing_bound (W := univ) (by rwa [card_univ]) H
  have hc : 0 < ((pairings (univ : Finset V)).card : ℝ) := by
    exact_mod_cast card_pos.mpr (pairings_nonempty (by rwa [card_univ]))
  simp only [smaller,univ_inter] at h
  rw [avg,Fintype.card_coe,sum_coe_sort]
  exact (inv_mul_le_iff₀ hc).mpr h

end
end Paper.AllToAll
