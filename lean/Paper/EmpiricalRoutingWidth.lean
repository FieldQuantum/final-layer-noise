import Paper.EmpiricalRouting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# SM S10. From cursor movement to the printed geometric widths

Only wires in column c+1 can cross cut c. One matching in every horizontal
pair can move such a wire to column c. The other matching cannot create
a new displacement. Counting the return to its home column once, each
active crossing therefore gives exactly four legs.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing

open Finset
open scoped Classical
noncomputable section

variable {L c p r k : ℕ} {A : Active}

theorem opposite (hp : p < 2) (hne : c % 2 ≠ p) :
    destination L p A r (c+1) k = c+1 ∨ destination L p A r (c+1) k = k := by
  have hn : ¬ (0 < c+1 ∧ across L p A r (c+1-1)) := fun h => hne h.2.2.1
  unfold destination
  rw [if_pos hp,if_neg hn]
  split <;> simp

theorem opposite_home (hp : p < 2) (hne : c % 2 ≠ p) :
    destination L p A r (c+1) (c+1) = c+1 :=
  (opposite hp hne).elim id id

theorem exact_move (hc : c+1 < L) (hp : p < 2) (he : c%2 = p) :
    let j := c+1
    let d := destination L p A r j j
    cost c j d + cost c d j = 4 * (if A r c ∨ A r (c+1) then 1 else 0) := by
  have hn : ¬ across L p A r (c+1) := by unfold across; omega
  have h : (0 < c+1 ∧ across L p A r (c+1-1)) ↔ A r c ∨ A r (c+1) := by
    simp [across,hc,he]
  simp only [destination,if_pos hp,if_neg hn,h]
  split <;> unfold cost <;> split_ifs <;> omega

def active (L c r : ℕ) (A : Active) : ℕ :=
  if atCut L c A r c ∨ atCut L c A r (c+1) then 1 else 0

def firstMove (L c r : ℕ) (A : Active) : ℕ :=
  destination L 1 A r (c+1) (c+1)

def secondMove (L c r : ℕ) (A : Active) : ℕ :=
  destination L 0 (horizontal L 1 A) r (c+1) (firstMove L c r A)

theorem horizontal_pair (hc : c+1 < L) :
    cost c (c+1) (firstMove L c r A) +
      cost c (firstMove L c r A) (secondMove L c r A) +
      cost c (secondMove L c r A) (c+1) = 4 * active L c r A := by
  by_cases he : c%2 = 0
  · have hn : c%2 ≠ 1 := by omega
    have h₁ : firstMove L c r A = c+1 := opposite_home (by decide : 1 < 2) hn
    rw [secondMove,h₁,cost_self,zero_add]
    simpa only [active,atCut,if_pos he] using
      exact_move (A := horizontal L 1 A) (r := r) hc (by decide : 0 < 2) he
  · have h₁ : c%2 = 1 := by omega
    have hv : cost c (c+1) (firstMove L c r A) + cost c (firstMove L c r A) (c+1) =
        4 * active L c r A := by
      simpa only [active,firstMove,atCut,if_neg he] using
        exact_move (A := A) (r := r) hc (by decide : 1 < 2) h₁
    have h₂ : secondMove L c r A = c+1 ∨ secondMove L c r A = firstMove L c r A :=
      opposite (by decide : 0 < 2) he
    rcases h₂ with h | h <;> simpa only [h,cost_self,add_zero] using hv

theorem valid_after :
    valid (afterPair L A) r (c+1) (secondMove L c r A) :=
  valid_step 0 (valid_step 1 (home A r (c+1)))

def block (v : Bool) : List ℕ := if v then [3,2,1,0] else [1,0]

def ready (j k : ℕ) : List Bool → Prop
  | [] => True
  | v :: vs => (v = false → k = j) ∧ ∀ u ∈ vs, u = true

def rowCrossings (L c r : ℕ) (A : Active) : List Bool → ℕ
  | [] => 0
  | v :: vs => active L c r (beforePair L v A) +
      rowCrossings L c r (afterPair L (beforePair L v A)) vs

theorem before_trace (hl : 2 ≤ L) (hr : r < L) (hk : valid A r (c+1) k)
    (v : Bool) (h : v = false → k = c+1) (ts : List ℕ) :
    trace L c r (c+1) A k (block v ++ ts) =
      cost c k (c+1) + trace L c r (c+1) (beforePair L v A) (c+1) (1 :: 0 :: ts) := by
  cases v
  · rw [h rfl,cost_self,zero_add]
    rfl
  · exact vertical_pair hl hr hk _

theorem trace_blocks (hl : 2 ≤ L) (hr : r < L) (hc : c+1 < L)
    (vs : List Bool) (hk : valid A r (c+1) k) (hv : ready (c+1) k vs) :
    trace L c r (c+1) A k (vs.flatMap block) =
      cost c k (c+1) + 4 * rowCrossings L c r A vs := by
  induction vs generalizing A k with
  | nil => simp [trace,rowCrossings]
  | cons v vs ih =>
    let B := beforePair L v A
    rw [ready] at hv
    have hv' : ready (c+1) (secondMove L c r B) vs := by
      cases vs with
      | nil => trivial
      | cons u us =>
        exact ⟨fun h => (Bool.false_ne_true (h.symm.trans (hv.2 u (by simp)))).elim,
          fun w hw => hv.2 w (by simp [hw])⟩
    rw [List.flatMap_cons,before_trace hl hr hk v hv.1,trace,trace,rowCrossings]
    change cost c k (c+1) + (cost c (c+1) (firstMove L c r B) +
      (cost c (firstMove L c r B) (secondMove L c r B) +
        trace L c r (c+1) (afterPair L B) (secondMove L c r B) (vs.flatMap block))) =
        cost c k (c+1) + 4 * (active L c r B + rowCrossings L c r (afterPair L B) vs)
    rw [ih valid_after hv']
    have e := horizontal_pair (A := B) (r := r) hc
    omega

theorem rows_sum (L c : ℕ) (vs : List Bool) (A : Active) :
    ∑ r ∈ range L, rowCrossings L c r A vs = crossings L c A vs := by
  induction vs generalizing A with
  | nil => simp [rowCrossings,crossings]
  | cons v vs ih =>
    simp only [rowCrossings,crossings,sum_add_distrib,ih,active,activeRows,
      sum_boole,Nat.cast_id]

def legs (L c : ℕ) (A : Active) (ts : List ℕ) : ℕ :=
  ∑ r ∈ range L, ∑ j ∈ range L, trace L c r j A j ts

theorem legs_eq (hl : 2 ≤ L) (hc : c+1 < L) (s : Setting) (A : Active) :
    legs L c A (reverseLayers s) = 4 * crossings L c A (schedule s) := by
  have hv : ready (c+1) (c+1) (schedule s) := by
    cases s <;> simp [schedule,ready]
  rw [legs,← rows_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_eq_single (c+1)]
  · rw [show reverseLayers s = (schedule s).flatMap block from rfl,
      trace_blocks hl (mem_range.mp hr) hc _ (home A r (c+1)) hv,cost_self,zero_add]
  · exact fun j _ hj => trace_away hj (Or.inl rfl) _
  · exact fun h => (h (mem_range.mpr hc)).elim

def peak (L r w : ℕ) (ts : List ℕ) : ℕ :=
  (range (L-1)).sup fun c => legs L c (query L r w) ts

theorem peak_width (hl : 2 ≤ L) (r : ℕ) (s : Setting) :
    peak L r (window s) (reverseLayers s) = width L r (window s) (schedule s) := by
  unfold peak width
  exact sup_congr rfl fun c hc =>
    legs_eq hl (by have h := mem_range.mp hc; omega) s _

/-- Direct controller in exact reverse circuit order, with an open grid
of either parity and an arbitrary valid queried row. -/
theorem peak_count (hl : 2 ≤ L) (hr : r < L) (s : Setting) :
    peak L r (window s) ((List.range (depth s)).map (fun t => t%4)).reverse =
      count L r s := by
  rw [← schedule_spec,peak_width hl,width_count hl hr]

end
end Paper.Empirical.Cuts.Routing
