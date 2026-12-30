import Paper.TensorChainDigits
import Paper.TensorChainEvent

/-!
# Explicit list scans used by the transfer kernels

All scans use the entire list, including the suffix after a failed test.
A gate occurrence is a pair of addresses and a handle to a cached 4 by 4
table. The eight word operations charged per visit cover the address test,
the Boolean update or output handle and loop control.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.ReadoutSeeds Paper.TensorCost

variable {L d : ℕ}

/-- Full conjunction pass through a list. -/
def testPass {α : Type*} (p : α → Bool) : List α → Bool × ℕ
  | [] => (true, 0)
  | x :: l =>
    let z := testPass p l
    (p x && z.1, z.2 + 8)

theorem testPass_spec {α : Type*} (p : α → Bool) (l : List α) :
    testPass p l = (l.all p, 8*l.length) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [testPass, ih, List.all_cons, List.length_cons, Nat.mul_succ]

/-- Filter, paying even on rejected candidates. -/
def filterPass {α : Type*} (p : α → Bool) : List α → List α × ℕ
  | [] => ([], 0)
  | x :: l =>
    let z := filterPass p l
    (if p x then x :: z.1 else z.1, z.2 + 8)

theorem filterPass_spec {α : Type*} (p : α → Bool) (l : List α) :
    filterPass p l = (l.filter p, 8*l.length) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [filterPass, ih, List.filter_cons, List.length_cons, Nat.mul_succ]

/-- The lookup uses one step per list cell up to and including the answer. -/
def getLayer : (tab : Table L) → Fin tab.length → List (WordGate L) × ℕ
  | [], i => Fin.elim0 i
  | l :: tab, i =>
    Fin.cases (l, 1) (fun t =>
      let z := getLayer tab t
      (z.1, z.2+1)) i

theorem getLayer_spec (tab : Table L) (t : Fin tab.length) :
    getLayer tab t = (tab.get t, t.val + 1) := by
  induction tab with
  | nil => exact Fin.elim0 t
  | cons l tab ih =>
    cases t using Fin.cases with
    | zero => rfl
    | succ j => simp [getLayer, ih]

/-- Context membership evaluated on the underlying duplicate-free list. -/
def memPass (A : Finset (Site L)) (v : Site L) : Bool × ℕ :=
  (decide (v ∈ A), 8*A.card)

theorem memPass_spec (A : Finset (Site L)) (v : Site L)
    (l : List (Site L)) (hl : l.Nodup) (ha : l.toFinset = A) :
    let z := testPass (fun k => decide (k ≠ v)) l
    (!z.1, z.2) = memPass A v := by
  subst A
  simp [testPass_spec, memPass, List.toFinset_card_of_nodup hl]
  apply Bool.eq_iff_iff.mpr
  simp
  exact ⟨fun h hv => h _ _ hv rfl, fun h _ _ hv e => h (e ▸ hv)⟩

theorem memPass_cost (A : Finset (Site L)) (v : Site L) :
    (memPass A v).2 ≤ 8*(L*L) :=
  Nat.mul_le_mul_left _ (by simpa [Site] using card_le_univ A)

/-- A per-time read of both copies, with an operation count. -/
abbrev Probe (d : ℕ) := Fin (d+1) → (Qubit × Qubit) × ℕ

def values (p : Probe d) : WireValues d := fun t => (p t).1

def Probe.Bounded (L : ℕ) (p : Probe d) : Prop := ∀ t, (p t).2 ≤ digitCost L d

theorem digitAt_values (w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (r : Fin L) :
    values (digitAt w d i k r) = readWire w d i k r :=
  funext (digitAt_value w d i k r)

theorem digitAt_bounded (w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (r : Fin L) :
    Probe.Bounded L (digitAt w d i k r) := digitAt_cost w d i k r

/-- Scan a layer for incident gates and compare the two time slices. -/
def probeIdle (tab : Table L) (v : Site L) (q : Probe tab.length) (t : Fin tab.length) :
    GaussianInt × ℕ :=
  let l := getLayer tab t
  let z := testPass (fun g => decide (g.1 ≠ v ∧ g.2.1 ≠ v)) l.1
  let a := q t.castSucc
  let b := q t.succ
  (if z.1 → a.1 = b.1 then 1 else 0, l.2 + z.2 + a.2 + b.2 + 8)

theorem probeIdle_value (tab : Table L) (v : Site L) (q : Probe tab.length) (t : Fin tab.length) :
    (probeIdle tab v q t).1 =
      if idle (tab.get t) v → values q t.castSucc = values q t.succ then 1 else 0 := by
  simp only [probeIdle, getLayer_spec, testPass_spec, values, idle]

theorem probeIdle_cost (tab : Table L) (v : Site L) (q : Probe tab.length)
    (hq : Probe.Bounded L q) (t : Fin tab.length) :
    (probeIdle tab v q t).2 ≤
      8*(tab.get t).length + (tab.length+8 + 2*digitCost L tab.length) := by
  simp only [probeIdle, getLayer_spec, testPass_spec]
  have h₁ := hq t.castSucc
  have h₂ := hq t.succ
  omega

theorem getSum (tab : Table L) :
    ∑ t : Fin tab.length, (tab.get t).length = tab.flatten.length := by
  have h := List.map_ofFn tab.get List.length
  rw [List.ofFn_get] at h
  rw [List.length_flatten, h, List.sum_ofFn]
  rfl

/-- Initial and terminal tests and every idle consistency test on one site. -/
def probeWire (tab : Table L) (A : Finset (Site L)) (i : Site L) (x : Site L → Bool)
    (s : Bool) (v : Site L) (q : Probe tab.length) : GaussianInt × ℕ :=
  let a := q 0
  let b := q (Fin.last tab.length)
  let m := memPass A v
  let ok := b.1.1 = b.1.2 ∧ (m.1 → qubitToBool b.1.1 = x v) ∧
    (v = i → qubitToBool b.1.1 = s)
  let u := if a.1 = 0 then (1 : GaussianInt) else 0
  let e := if ok then (1 : GaussianInt) else 0
  let z := chargedProd (List.ofFn (probeIdle tab v q))
  (u * e * z.1, a.2 + b.2 + m.2 + 32 + 2 + z.2)

theorem probeWire_value (tab : Table L) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (q : Probe tab.length) :
    (probeWire tab A i x s v q).1 = wire tab.get A i x s v (values q) := by
  simp only [probeWire, memPass, decide_eq_true_eq, chargedProd_value,
    List.map_ofFn, List.prod_ofFn, Function.comp_def, probeIdle_value, wire, accept, values]

theorem probeWire_cost (tab : Table L) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (q : Probe tab.length)
    (hq : Probe.Bounded L q) :
    (probeWire tab A i x s v q).2 ≤ wireCost L tab.length tab.flatten.length := by
  simp only [probeWire, chargedProd_ofFn]
  have h₁ := hq 0
  have h₂ := hq (Fin.last tab.length)
  have hm := memPass_cost A v
  have hs := sum_le_sum (s := univ) (fun t _ => probeIdle_cost tab v q hq t)
  rw [sum_add_distrib, ← mul_sum, getSum, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hs
  unfold wireCost
  nlinarith

/-- Both copies of a gate using a constant number of time probes. -/
def probeGate (t : Fin d) (g : WordGate L) (u v : Probe d) : GaussianInt × ℕ :=
  let a := u t.castSucc
  let b := v t.castSucc
  let c := u t.succ
  let e := v t.succ
  (asGI (g.2.2 (c.1.1, e.1.1) (a.1.1, b.1.1)) *
    star (asGI (g.2.2 (c.1.2, e.1.2) (a.1.2, b.1.2))),
    a.2 + b.2 + c.2 + e.2 + 64)

theorem probeGate_value (t : Fin d) (g : WordGate L) (u v : Probe d) :
    (probeGate t g u v).1 = gate t g (values u) (values v) := rfl

theorem probeGate_cost (t : Fin d) (g : WordGate L) (u v : Probe d)
    (hu : Probe.Bounded L u) (hv : Probe.Bounded L v) :
    (probeGate t g u v).2 ≤ gateCost L d := by
  unfold gateCost
  simp only [probeGate]
  have ha := hu t.castSucc
  have hb := hv t.castSucc
  have hc := hu t.succ
  have he := hv t.succ
  omega

end Paper.TensorChain
