import Paper.TensorCostReader

/-!
# Local evaluation with bit arithmetic

The wire tests are Boolean conjunctions. The full-pass prices include
digit reads, membership and incidence scans, and comparison of endpoints.
A doubled matrix factor uses the binary Gaussian multiplier and conjugation.
-/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.TensorChain Paper.IntegerQuery

variable {L d w W : ℕ}

def bitWire (W : ℕ) (ls : Layers L d) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (u : Hist d) : GaussianInt × ℕ :=
  let z := u 0
  let y := u (Fin.last d)
  let ok := (List.finRange d).all fun t =>
    decide (idle (ls t) v → u t.castSucc = u t.succ)
  (if z = 0 ∧ accept A i x s v y ∧ ok then 1 else 0,
    wireCost L d (List.ofFn ls).flatten.length * opCost W)

theorem bitWire_refines (ls : Layers L d) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (u : Hist d) :
    Refines W (bitWire W ls A i x s v u)
      (wire ls A i x s v u, wireCost L d (List.ofFn ls).flatten.length) := by
  refine ⟨?_, le_rfl⟩
  simp only [bitWire, wire, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Fintype.prod_boole]
  by_cases h₀ : u 0 = 0
  · by_cases he : accept A i x s v (u (Fin.last d))
    · simp only [h₀, he, if_true, true_and, one_mul]
      split_ifs <;> rfl
    · simp only [h₀, he, if_true, if_false, true_and, false_and, zero_mul, mul_zero]
  · simp only [h₀, if_false, false_and, zero_mul]

def bitGate (W : ℕ) (t : Fin d) (g : WordGate L) (u v : Hist d) : GaussianInt × ℕ :=
  let p := u t.castSucc
  let q := v t.castSucc
  let r := u t.succ
  let s := v t.succ
  let a := asGI (g.2.2 (r.1,s.1) (p.1,q.1))
  let b := asGI (g.2.2 (r.2,s.2) (p.2,q.2))
  let c := Bit.gstar W b
  let z := Bit.gmul W a c.1
  (z.1, c.2 + z.2 + (8*digitCost L d+62)*opCost W)

theorem bitGate_refines (t : Fin d) (g : WordGate L) (u v : Hist d)
    (h : ∀ a b, mag (asGI (g.2.2 a b)) < 2^W) :
    Refines W (bitGate W t g u v) (gate t g u v, gateCost L d) := by
  let a := asGI (g.2.2 ((u t.succ).1,(v t.succ).1) ((u t.castSucc).1,(v t.castSucc).1))
  let b := asGI (g.2.2 ((u t.succ).2,(v t.succ).2) ((u t.castSucc).2,(v t.castSucc).2))
  have ha : mag a < 2^W := h _ _
  have hb : mag b < 2^W := h _ _
  have hc := Bit.gstar_spec W b
  have hbc : mag (Bit.gstar W b).1 < 2^W := by rw [hc.1, mag_star]; exact hb
  have hz := Bit.gmul_spec ha hbc
  refine ⟨hz.1.trans (congrArg (a * ·) hc.1), ?_⟩
  apply (Nat.add_le_add_right (Nat.add_le_add hc.2 hz.2) ((8*digitCost L d+62)*opCost W)).trans
  change _ ≤ gateCost L d * opCost W
  unfold gateCost
  exact le_of_eq (by ring)

def bitAdjacent (W w d : ℕ) (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) (v : Site L) :
    Hist d := bitHistory W w d i (if v.2.val = j then a else b) v.1

theorem bitAdjacent_eq (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) (v : Site L)
    (hr : ReaderFits w d i W) :
    bitAdjacent W w d i j a b v = adjacent w d i j a b v :=
  bitHistory_eq _ _ _ hr

end Paper.TensorCost
