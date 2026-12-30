import Paper.IntegerQuery
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Local factors of a doubled circuit with signed dyadic entries. The common
denominator can be omitted for the two events in one draw. A history contains
both copies of one qubit, including the input and output time slices. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery

abbrev Hist (d : ℕ) := Fin (d+1) → Qubit × Qubit

variable {L d : ℕ}

/-- Disjointness of the actual occurrences, excluding even a repeated edge. -/
def Apart (g h : WordGate L) : Prop :=
  g.1 ≠ h.1 ∧ g.1 ≠ h.2.1 ∧ g.2.1 ≠ h.1 ∧ g.2.1 ≠ h.2.1

def Matching (l : List (WordGate L)) : Prop :=
  (∀ g ∈ l, g.1 ≠ g.2.1) ∧ l.Pairwise Apart

def idle (l : List (WordGate L)) (v : Site L) : Bool :=
  l.all fun g => decide (g.1 ≠ v ∧ g.2.1 ≠ v)

theorem idle_iff (l : List (WordGate L)) (v : Site L) :
    idle l v = true ↔ ∀ g ∈ l, g.1 ≠ v ∧ g.2.1 ≠ v := by
  simp [idle]

def asGI (a : Pair) : GaussianInt := ⟨a.1, a.2⟩

def gate (t : Fin d) (g : WordGate L) (u v : Hist d) : GaussianInt :=
  asGI (g.2.2 ((u t.succ).1, (v t.succ).1) ((u t.castSucc).1, (v t.castSucc).1)) *
    star (asGI (g.2.2 ((u t.succ).2, (v t.succ).2) ((u t.castSucc).2, (v t.castSucc).2)))

def accept (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (v : Site L) (out : Qubit × Qubit) : Prop :=
  out.1 = out.2 ∧ (v ∈ A → qubitToBool out.1 = x v) ∧ (v = i → qubitToBool out.1 = s)

instance (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (v : Site L) (out : Qubit × Qubit) : Decidable (accept A i x s v out) := by
  unfold accept
  infer_instance

/-- A wire is initialized to zero, is unchanged on idle layers, and ends with
the same value on both copies, restricted by the observed bits when present. -/
def wire (ls : Fin d → List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (u : Hist d) : GaussianInt :=
  (if u 0 = 0 then 1 else 0) *
    (if accept A i x s v (u (Fin.last d)) then 1 else 0) *
    ∏ t : Fin d, if idle (ls t) v → u t.castSucc = u t.succ then 1 else 0

def path (ls : Fin d → List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (h : Site L → Hist d) : GaussianInt :=
  (∏ v, wire ls A i x s v (h v)) *
    ∏ t, ((ls t).map fun g => gate t g (h g.1) (h g.2.1)).prod

theorem wire_idle (ls : Fin d → List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (u : Hist d)
    (h : ∀ t, ∀ g ∈ ls t, g.1 ≠ v ∧ g.2.1 ≠ v) (h0 : u ≠ 0) :
    wire ls A i x s v u = 0 := by
  by_cases hz : u 0 = 0
  · have hn : ¬ ∀ t : Fin d, u t.castSucc = u t.succ := by
      intro hc
      apply h0
      funext t
      induction t using Fin.induction with
      | zero => exact hz
      | succ t ih => exact (hc t).symm.trans ih
    obtain ⟨t, ht⟩ := not_forall.mp hn
    unfold wire
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ t) (if_neg (fun k => ht (k ((idle_iff _ _).mpr (h t)))))
  · simp [wire, hz]

/-- The magnitude of the larger of the two signed integer coordinates. -/
def mag (z : GaussianInt) : ℕ := max z.re.natAbs z.im.natAbs

@[simp] theorem mag_zero : mag 0 = 0 := rfl
@[simp] theorem mag_one : mag 1 = 1 := rfl

theorem mag_add (a b : GaussianInt) : mag (a+b) ≤ mag a + mag b := by
  unfold mag
  apply max_le
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

theorem mag_mul (a b : GaussianInt) : mag (a*b) ≤ 2 * mag a * mag b := by
  rw [mul_assoc, two_mul]
  have har : a.re.natAbs ≤ mag a := le_max_left _ _
  have hai : a.im.natAbs ≤ mag a := le_max_right _ _
  have hbr : b.re.natAbs ≤ mag b := le_max_left _ _
  have hbi : b.im.natAbs ≤ mag b := le_max_right _ _
  unfold mag
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im]
  apply max_le
  · apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_mul, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul har hbr) (Nat.mul_le_mul hai hbi)
  · apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul har hbi) (Nat.mul_le_mul hai hbr)

@[simp] theorem mag_star (a : GaussianInt) : mag (star a) = mag a := by
  change max a.re.natAbs (-a.im).natAbs = _
  rw [Int.natAbs_neg]
  rfl

theorem wire_mag (ls : Fin d → List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (u : Hist d) :
    mag (wire ls A i x s v u) ≤ 1 := by
  let P := fun t : Fin d => idle (ls t) v → u t.castSucc = u t.succ
  by_cases h : ∀ t, P t
  · unfold P at h
    simp only [wire, if_pos (h _), prod_const_one, mul_one]
    split_ifs <;> simp
  · obtain ⟨t, ht⟩ := not_forall.mp h
    unfold wire
    have hz : (∏ j : Fin d, if idle (ls j) v → u j.castSucc = u j.succ
        then (1 : GaussianInt) else 0) = 0 := prod_eq_zero (mem_univ t) (if_neg ht)
    simp [hz]

theorem gate_mag {r : ℕ} (t : Fin d) (g : WordGate L) (u v : Hist d)
    (hg : ∀ a b, max (g.2.2 a b).1.natAbs (g.2.2 a b).2.natAbs ≤ 2^(r+2)) :
    mag (gate t g u v) ≤ 2^(2*(r+2)+1) := by
  unfold gate
  apply (mag_mul _ _).trans
  rw [mag_star, pow_succ, two_mul (r+2), pow_add, Nat.mul_comm _ 2, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hg _ _)) (hg _ _)

end Paper.TensorCost
