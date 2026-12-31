import Paper.Seeded.ColumnDPBase
import Mathlib.Data.List.ProdSigma

/-!
# Three-column transfer over signed Gaussian integers

A state is the label in the preceding column and the current label. The
suffix table is materialized once and reused for all cells of the next
table. No arbitrary function over all column assignments is evaluated.

The execution takes an explicit list of labels. Its counters follow the
same loops as its result. A table access pays for a full linear scan of
the key pairs, even on an early hit. A factor call pays M units externally
and one unit to load its result. Gaussian addition, Gaussian multiplication
and emitting a cell each cost one unit. The peak tracks the l¹ size of
scalars and the bound on individual signed products before cancellation.
The caller bounds work and temporary registers *inside* the local factor.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnDP
open Finset

variable {α : Type}

/-- The counters are instrumentation. They need not be stored in a
production implementation. -/
structure Run (β : Type) where
  val : β
  ops : ℕ
  peak : ℕ

abbrev Scalar := Run GaussianInt
abbrev Table (α : Type) := List ((α × α) × GaussianInt)
abbrev Factor (α : Type) := ℕ → α → α → α → GaussianInt

def load (v : GaussianInt) (c : ℕ) : Scalar := ⟨v, c, size v⟩

def add (x y : Scalar) : Scalar :=
  let z := x.val + y.val
  ⟨z, x.ops + y.ops + 1, max (max x.peak y.peak) (size z)⟩

def mul (x y : Scalar) : Scalar :=
  let z := x.val * y.val
  ⟨z, x.ops + y.ops + 1, max (max x.peak y.peak) (size x.val * size y.val)⟩

def total (g : α → Scalar) : List α → Scalar
  | [] => load 0 0
  | x :: xs => add (g x) (total g xs)

/-- Iterate over the list of pair keys. A cell value is evaluated once. -/
def build (g : α × α → Scalar) : List (α × α) → Run (Table α)
  | [] => ⟨[], 0, 0⟩
  | u :: us =>
    let r := g u
    let t := build g us
    ⟨(u, r.val) :: t.val, r.ops + t.ops + 1, max r.peak t.peak⟩

def lookup [DecidableEq α] (u : α × α) : Table α → GaussianInt
  | [] => 0
  | (v,z) :: xs => if v = u then z else lookup u xs

def readCell [DecidableEq α] (t : Table α) (u : α × α) : Scalar :=
  load (lookup u t) (t.length + 1)

def appendRun {β γ : Type} (x : Run β) (y : Run γ) : Run γ :=
  ⟨y.val, x.ops + y.ops, max x.peak y.peak⟩

section Execution
variable [Inhabited α] [DecidableEq α]

/-- The terminal message imposes a right boundary equal to default. -/
def tables (enum : List α) (f : Factor α) (M : ℕ) : ℕ → ℕ → Run (Table α)
  | _, 0 => build (fun u => load (if u.2 = default then 1 else 0) 1)
      (enum.product enum)
  | k, n+1 =>
    let prev := tables enum f M (k+1) n
    let cell := fun u : α × α =>
      total (fun z => mul (load (f k u.1 u.2 z) (M+1)) (readCell prev.val (u.2,z))) enum
    appendRun prev (build cell (enum.product enum))

/-- Evaluate a length-L chain with default labels at both ends. -/
def execute (enum : List α) (L : ℕ) (f : Factor α) (M : ℕ) : Scalar :=
  let t := tables enum f M 0 L
  appendRun t (total (fun y => readCell t.val (default,y)) enum)

def contract (enum : List α) (L : ℕ) (f : Factor α) : GaussianInt :=
  (execute enum L f 0).val

end Execution

section Semantics

lemma total_val (g : α → Scalar) (xs : List α) :
    (total g xs).val = (xs.map fun x => (g x).val).sum := by
  induction xs <;> simp_all [total, add, load]

lemma build_lookup [DecidableEq α] (g : α × α → Scalar) (us : List (α × α)) (u : α × α) (hu : u ∈ us) :
    lookup u (build g us).val = (g u).val := by
  induction us with
  | nil => simp at hu
  | cons v vs ih =>
    by_cases h : v = u
    · simp [build, lookup, h]
    · simp only [build, lookup, if_neg h]
      exact ih ((List.mem_cons.mp hu).resolve_left (Ne.symm h))

variable {enum : List α}

lemma total_eq [Fintype α] [DecidableEq α] (hen : enum.Nodup) (hall : ∀ x, x ∈ enum) (g : α → Scalar) :
    (total g enum).val = ∑ x, (g x).val := by
  have h : enum.toFinset = univ := by ext x; simp [hall x]
  rw [total_val, ← List.sum_toFinset _ hen, h]

lemma tabulated [DecidableEq α] (hall : ∀ x, x ∈ enum) (g : α × α → Scalar) (x y : α) :
    lookup (x,y) (build g (enum.product enum)).val = (g (x,y)).val :=
  build_lookup _ _ _ (List.mem_product.mpr ⟨hall _, hall _⟩)

def atCol [Inhabited α] {L : ℕ} (a : Fin L → α) (k : ℕ) : α :=
  if h : k < L then a ⟨k,h⟩ else default

def left [Inhabited α] {L : ℕ} (a : Fin L → α) (j : Fin L) : α :=
  if j.val = 0 then default else atCol a (j.val-1)

/-- Boundary condition x is the predecessor of the first label. -/
def weight [Inhabited α] {L : ℕ} (f : Factor α) (k : ℕ) (x : α) (a : Fin L → α) : GaussianInt :=
  ∏ j : Fin L, f (k+j.val) (if j.val = 0 then x else atCol a (j.val-1))
    (a j) (atCol a (j.val+1))

def push {n : ℕ} (y : α) (a : Fin n → α) : Fin (n+1) → α :=
  Fin.cons (α := fun _ => α) y a

@[simp] lemma push_zero {n : ℕ} (y : α) (a : Fin n → α) : push y a 0 = y := by
  simp [push]

@[simp] lemma push_succ {n : ℕ} (y : α) (a : Fin n → α) (j : Fin n) :
    push y a j.succ = a j := by simp [push]

@[simp] lemma atCol_zero [Inhabited α] {n : ℕ} (y : α) (a : Fin n → α) : atCol (push y a) 0 = y := by
  simp [atCol]

@[simp] lemma atCol_succ [Inhabited α] {n : ℕ} (y : α) (a : Fin n → α) (t : ℕ) :
    atCol (push y a) (t+1) = atCol a t := by
  by_cases ht : t < n
  · simpa only [atCol, dif_pos ht, dif_pos (Nat.succ_lt_succ ht)] using
      push_succ y a ⟨t,ht⟩
  · simp [atCol, ht]

lemma weight_push [Inhabited α] {n : ℕ} (f : Factor α) (k : ℕ) (x y : α) (a : Fin n → α) :
    weight f k x (push y a) = f k x y (atCol a 0) * weight f (k+1) y a := by
  unfold weight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.val_zero, if_true, push_zero, atCol_succ, Nat.add_zero]
  · apply prod_congr rfl
    intro j _
    simp only [Fin.val_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, push_succ,
      atCol_succ, show k + (j.val+1) = k+1+j.val by omega]
    cases hj : j.val <;> simp

lemma sum_push [Fintype α] {n : ℕ} (g : (Fin (n+1) → α) → GaussianInt) :
    ∑ a, g a = ∑ y, ∑ a : Fin n → α, g (push y a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)) g,
    Fintype.sum_prod_type]
  rfl

variable [Fintype α] [Inhabited α] [DecidableEq α]

/-- For each pair of labels, the message equals the sum over all suffixes
whose first label agrees with the second member of the pair. -/
theorem message (hen : enum.Nodup) (hall : ∀ x, x ∈ enum) (f : Factor α) (M k n : ℕ)
    (x y : α) :
    lookup (x,y) (tables enum f M k n).val =
      ∑ a : Fin n → α, if atCol a 0 = y then weight f k x a else 0 := by
  induction n generalizing k x y with
  | zero =>
    rw [tables, tabulated hall]
    simp [load, atCol, weight, eq_comm]
  | succ n ih =>
    simp only [tables, appendRun, tabulated hall, total_eq hen hall, mul, load, readCell]
    rw [sum_push]
    simp only [atCol_zero, weight_push, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true]
    simp_rw [ih, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    simp [mul_ite]

theorem execute_eq (enum : List α) (hen : enum.Nodup) (hall : ∀ x, x ∈ enum)
    (L : ℕ) (f : Factor α) (M : ℕ) :
    (execute enum L f M).val =
      ∑ a : Fin L → α, ∏ j : Fin L, f j.val (left a j) (a j) (atCol a (j.val+1)) := by
  simp only [execute, appendRun, total_eq hen hall, readCell, load, message hen hall]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [weight, left]

theorem contract_eq (enum : List α) (hen : enum.Nodup) (hall : ∀ x, x ∈ enum)
    (L : ℕ) (f : Factor α) :
    contract enum L f =
      ∑ a : Fin L → α, ∏ j : Fin L, f j.val (left a j) (a j) (atCol a (j.val+1)) :=
  execute_eq enum hen hall L f 0

end Semantics
end Paper.Seeded.ColumnDP
