import Paper.TensorCostForward

/-!
# Direct indexed column loops

The reference binary dot product restricts both input functions to
successively shorter prefixes. The loop below keeps the original array
and entry function fixed. A natural cursor addresses the next operand
directly. A separate allowance charges address and loop work even if
the arithmetic and entry counters have already covered part of it.
-/

set_option autoImplicit false
namespace Paper.OperationalCost
open Finset Paper.TensorCost

variable {D : ℕ}

def overhead (W : ℕ) := 16 * opCost W

def pay {α : Type} (p : α × ℕ) (n : ℕ) : α × ℕ := (p.1, p.2+n)

/-- Fetch one two-coordinate word, evaluate the matrix entry once,
multiply and update the accumulator. The allowance covers forming the
index, operand reads and writes, and the cursor and loop counter. -/
def step (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ)
    (i : Fin D) (acc : GaussianInt × ℕ) : GaussianInt × ℕ :=
  let k := f i
  let t := Bit.gmul W v[i.val] k.1
  let y := Bit.gadd W acc.1 t.1
  (y.1, acc.2 + k.2 + t.2 + y.2 + u)

def scan (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ) :
    (remaining cursor : ℕ) → cursor + remaining ≤ D → GaussianInt × ℕ → GaussianInt × ℕ
  | 0, _, _, acc => acc
  | k+1, j, hj, acc =>
    scan u W v f k (j+1) (by omega) (step u W v f ⟨j,by omega⟩ acc)

def dot (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ) :=
  scan u W v f D 0 (by omega) (0,0)

private def state (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ)
    (k : ℕ) (hk : k ≤ D) :=
  pay (bitDot W k (fun i => v[(Fin.castLE hk i).val]) (fun i => f (Fin.castLE hk i)))
    (k*u)

private theorem step_count (a b c d j u : ℕ) :
    a + j*u + b + c + d + u = a + b + c + d + (j+1)*u := by ring

private theorem step_state (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ)
    (j : ℕ) (hj : j < D) :
    step u W v f ⟨j,hj⟩ (state u W v f j hj.le) = state u W v f (j+1) hj := by
  unfold step state
  rw [bitDot]
  exact Prod.ext rfl (step_count _ _ _ _ j u)

private theorem scan_state (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ)
    (k j : ℕ) (h : j + k ≤ D) :
    scan u W v f k j h (state u W v f j (by omega)) = state u W v f (j+k) h := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [scan,step_state]
    have ht := ih (j+1) (by omega)
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ht

theorem dot_eq (u W : ℕ) (v : Vector GaussianInt D) (f : Fin D → GaussianInt × ℕ) :
    dot u W v f = pay (bitDot W D (fun i => v[i.val]) f) (D*u) := by
  have hs (i : ℕ) (hi : i ≤ D) (he : i = D) : state u W v f i hi =
      pay (bitDot W D (fun i => v[i.val]) f) (D*u) := by
    subst i
    rfl
  have h := scan_state u W v f D 0 (by omega)
  rw [show state u W v f 0 (Nat.zero_le D) = (0,0) by simp [state,pay,bitDot]] at h
  exact h.trans (hs _ _ (Nat.zero_add D))

/-- The input is a stored vector. A new materialized row of D dot
products is used to populate the next vector. The per-slot allowance
also charges the destination addresses and both vector passes. -/
def advance (u W : ℕ) (m : CostMatrix D) (j : ℕ)
    (v : Vector GaussianInt D × ℕ) : Vector GaussianInt D × ℕ :=
  let row := Vector.ofFn fun y : Fin D => dot u W v.1 (fun i => m j i y)
  (Vector.ofFn (fun y => row[y.val].1), v.2 + (∑ y : Fin D, row[y.val].2) + D*u)

def columns (u W : ℕ) (m : CostMatrix D) :
    ℕ → ℕ → Vector GaussianInt D × ℕ → Vector GaussianInt D × ℕ
  | 0, _, v => v
  | k+1, j, v => columns u W m k (j+1) (advance u W m j v)

def forward (u W : ℕ) (m : CostMatrix D) (L : ℕ) :=
  columns u W m L 0 (Vector.ofFn fun _ => 1, D*u)

def slots (D L : ℕ) := D + L*(D*D + D)

private theorem advance_count (j D a b u : ℕ) :
    a + slots D j * u + (b + D*(D*u)) + D*u = a + b + slots D (j+1)*u := by
  unfold slots
  ring

private theorem advance_eq (u W : ℕ) (m : CostMatrix D) (j : ℕ) :
    advance u W m j (pay (bitForward W m j) (slots D j * u)) =
      pay (bitForward W m (j+1)) (slots D (j+1) * u) := by
  rw [bitForward]
  simp only [advance,dot_eq,pay,Vector.getElem_ofFn,Fin.eta,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Prod.mk.injEq,true_and]
  exact advance_count _ _ _ _ _

private theorem columns_eq (u W : ℕ) (m : CostMatrix D) (k j : ℕ) :
    columns u W m k j (pay (bitForward W m j) (slots D j * u)) =
      pay (bitForward W m (j+k)) (slots D (j+k) * u) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [columns,advance_eq,ih,show j+1+k = j+(k+1) by omega]

theorem forward_eq (u W : ℕ) (m : CostMatrix D) (L : ℕ) :
    forward u W m L = pay (bitForward W m L) (slots D L * u) := by
  simpa only [forward,bitForward,slots,pay,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
    using columns_eq u W m L 0

def transfer (u W : ℕ) (m : CostMatrix D) (L : ℕ) : GaussianInt × ℕ :=
  let p := forward u W m L
  let z := dot u W p.1 (fun k => (rightBoundary k, 0))
  (z.1,p.2+z.2)

private theorem transfer_count (a b c d u : ℕ) :
    a + c*u + (b + d*u) = a + b + (c+d)*u := by ring

/-- D initial writes, L layers of D² indexed products and D output
slots, and a final D-step dot product against the boundary. -/
theorem transfer_eq (u W : ℕ) (m : CostMatrix D) (L : ℕ) :
    transfer u W m L = pay (bitTransfer W m L) ((slots D L + D)*u) := by
  simp only [transfer,forward_eq,dot_eq,pay,bitTransfer,Prod.mk.injEq,true_and]
  exact transfer_count _ _ _ _ _

end Paper.OperationalCost
