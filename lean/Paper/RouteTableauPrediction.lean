import Paper.RouteTableauMarginal
import Paper.RouteTableauScan

/-!
# Evaluating the next bit from one signed dependency

A free row gives a fair bit. Otherwise the predictor queries the sign of
the returned constraint and XORs it with the known bits in that constraint.
It never consults the target, even if the full padded string is forbidden.
-/

set_option autoImplicit false

namespace Paper.RouteTableau

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
open Paper.Empirical.Binary Paper.Empirical.Suffix

variable {I : Type} [Fintype I] [LinearOrder I] {L : ℕ}

def parity {V : Type} (x : V → Bool) (S : Finset V) : Bool :=
  decide ((∑ j ∈ S, if x j then (1 : F) else 0) ≠ 0)

/-- The result is a deterministic bit or an instruction to toss a fair
coin. The inputs are a binary X table and the signed local Pauli tables. -/
def predict (M : I → Site L → F) (prog : List (Instruction (Site L)))
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) : Option Bool :=
  match dependency M T w i with
  | none => none
  | some S => (query prog S).map (fun b => parity x (S.erase i) ^^ b)

theorem predict_reads (M : I → Site L → F) (prog : List (Instruction (Site L)))
    (T : Finset (Site L)) (w : ℕ) (i : Site L) {x y : Site L → Bool}
    (h : agreeOn (retainedWindow T w i) x y) :
    predict M prog T w i x = predict M prog T w i y := by
  unfold predict
  cases he : dependency M T w i with
  | none => rfl
  | some S =>
    have hS := (dependency_spec M T w i he).2.1
    have hp : parity x (S.erase i) = parity y (S.erase i) := by
      unfold parity
      rw [show (∑ j ∈ S.erase i, if x j then (1:F) else 0) =
          ∑ j ∈ S.erase i, if y j then (1:F) else 0 from
        sum_congr rfl fun j hj => by rw [h j (hS hj)]]
    simp only [hp]

noncomputable section

private theorem parity_value {V : Type} [DecidableEq V] (x : V → Bool) (S : Finset V) :
    signBit (parity x S) = character x S := by
  let v : V → F := fun j => if x j then 1 else 0
  have hs : directionSign v S = character x S := by
    refine prod_congr rfl fun j _ => ?_
    cases h : x j <;> simp [v,h,signBit]
  have he := direction_parity v S
  rw [hs] at he
  change signBit (decide ((∑ j ∈ S, v j) ≠ 0)) = character x S
  by_cases h : (∑ j ∈ S, v j) = 0
  · simp [h,he.mpr h,signBit]
  · have hn : character x S ≠ 1 := mt he.mp h
    have hc := character_sq x S
    have h' : character x S = -1 := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show character x S ^ 2 = (1:ℝ)^2 by
        simpa using hc)).resolve_left hn
    simp [h,h',signBit]

/-- A missing constraint is exactly the binary rank increment. The test
does not depend on which earlier measurement results were obtained. -/
theorem fair_iff (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) :
    predict (table gs) (gs.map encode) T w i x = none ↔
      observedRank (directions (run gs).law) (insert i (retainedWindow T w i)) ≠
        observedRank (directions (run gs).law) (retainedWindow T w i) := by
  rw [run_directions,← missing_iff,predict]
  cases he : dependency (table gs) T w i with
  | none => simp
  | some S =>
    have h := (row_test gs S).mpr (dependency_spec _ _ _ _ he).2.2
    rw [← query_walsh] at h
    cases hq : query (gs.map encode) S <;> simp [hq,value] at h ⊢

/-- The conditional mean at each feasible window is obtained by the
binary predictor, including when its padded extension has zero mass. -/
theorem predict_spin (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool)
    (hx : 0 < marginalOn (run gs).law (retainedWindow T w i) x) :
    value (predict (table gs) (gs.map encode) T w i x) =
      condSpinOn (run gs).law (retainedWindow T w i) i x := by
  have hp := (run gs).law_nonneg
  have sp := (run gs).law_sum
  have hd := run_spectrum gs
  obtain ⟨y,hy,hy'⟩ := record_lift hp hx
  rw [condSpinOn_congr hy,bit_spin,conditional_rank hp sp hd _ i hy',run_directions,predict]
  have hm := missing_iff (table gs) T w i
  cases he : dependency (table gs) T w i with
  | none => norm_num [value,hm.mp he]
  | some S =>
    have hr := not_ne_iff.mp (mt hm.mpr (by simp [he]))
    obtain ⟨hi,hS,hz⟩ := dependency_spec _ _ _ _ he
    have hf := parity_fixed hp sp hy' (hd S ((row_test gs S).mpr hz))
    have hc : character y S = character x (S.erase i) * signBit (y i) := by
      unfold character
      rw [← prod_erase_mul S (fun j => signBit (y j)) hi]
      congr 1
      exact prod_congr rfl fun j hj => congrArg signBit (hy j (hS hj))
    simp only [if_pos hr,value_flip,parity_value,query_walsh,← hf,hc,← mul_assoc,← sq,
      character_sq,one_mul]
    cases y i <;> norm_num [oneBit,signBit]

def chance (a : Option Bool) (b : Bool) : ℝ := bit ((1 + value a) / 2) b

theorem chance_none (b : Bool) : chance none b = 1 / 2 := by
  cases b <;> norm_num [chance,bit,value]

theorem chance_some (a b : Bool) : chance (some a) b = if b = a then 1 else 0 := by
  cases a <;> cases b <;> norm_num [chance,bit,value,signBit]

theorem predict_bit (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (b : Bool)
    (hx : 0 < marginalOn (run gs).law (retainedWindow T w i) x) :
    chance (predict (table gs) (gs.map encode) T w i x) b =
      condBitOn (run gs).law (retainedWindow T w i) i x b := by
  rw [chance,predict_spin gs T w i x hx,condSpinOn,condBitOn]
  congr 1
  ring

open Classical in
/-- For arbitrary externally supplied records one can check consistency
first and reproduce the sampler's fair convention on null contexts. -/
theorem conditional (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (b : Bool) :
    condBitOn (run gs).law (retainedWindow T w i) i x b =
      if accepts gs (retainedWindow T w i) x then
        chance (predict (table gs) (gs.map encode) T w i x) b
      else 1 / 2 := by
  split
  · exact (predict_bit gs T w i x b ((accepts_iff _ _ _).mp ‹_›)).symm
  · rename_i h
    rw [accepts_iff] at h
    have hz := le_antisymm (le_of_not_gt h) (marginalOn_nonneg (run gs).law_nonneg _ _)
    cases b <;> norm_num [condBitOn,condFalseOn,hz,bit]

end
end Paper.RouteTableau
