import Paper.TensorCostFold

/-! Each output coordinate calls the binary dot evaluator once. Storing a
vector between columns prevents the previous column from being reevaluated
when a coordinate is reused. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.TensorChain Paper.Contraction

variable {D W K L : ℕ}

def bitForward (W : ℕ) (M : CostMatrix D) : ℕ → Vector GaussianInt D × ℕ
  | 0 => (Vector.ofFn fun _ => 1, 0)
  | n+1 =>
    let prev := bitForward W M n
    let row := Vector.ofFn fun y : Fin D =>
      bitDot W D (fun i => prev.1[i.val]) (fun i => M n i y)
    (Vector.ofFn (fun y => row[y.val].1), prev.2 + ∑ y : Fin D, row[y.val].2)

theorem bitForward_refines (m M : CostMatrix D)
    (hm : ∀ j < L, ∀ a b, Refines W (m j a b) (M j a b))
    (hs : TransferFits M L K) (hk : K < W) (n : ℕ) (hn : n ≤ L) :
    Refines W (bitForward W m n) (chargedForward M n) := by
  induction n with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih =>
    have hv := ih (Nat.le_of_succ_le hn)
    let f := fun y : Fin D => bitDot W D (entryAt M n) (fun i => m n i y)
    let F := fun y : Fin D => chargedDot D (entryAt M n) (fun i => M n i y)
    have hr (y : Fin D) : Refines W (f y) (F y) :=
      bitDot_refines _ _ _ (fun a => hm n hn a y) (hs.rows n hn y) hk
    rw [bitForward, chargedForward]
    simp only [Refines, Vector.getElem_ofFn, Fin.eta, hv.1]
    change Vector.ofFn (fun y => (f y).1) = Vector.ofFn (fun y => (F y).1) ∧
      (bitForward W m n).2 + ∑ y, (f y).2 ≤ ((chargedForward M n).2 + ∑ y, (F y).2)*opCost W
    constructor
    · exact congrArg Vector.ofFn (funext fun y => (hr y).1)
    · rw [Nat.add_mul, sum_mul]
      exact Nat.add_le_add hv.2 (sum_le_sum fun y _ => (hr y).2)

def bitTransfer (W : ℕ) (M : CostMatrix D) (L : ℕ) : GaussianInt × ℕ :=
  let p := bitForward W M L
  let z := bitDot W D (fun i => p.1[i.val]) (fun k => (rightBoundary k, 0))
  (z.1, p.2 + z.2)

theorem bitTransfer_refines (m M : CostMatrix D)
    (hm : ∀ j < L, ∀ a b, Refines W (m j a b) (M j a b))
    (hs : TransferFits M L K) (hk : K < W) :
    Refines W (bitTransfer W m L) (chargedTransfer M L) := by
  have hv := bitForward_refines m M hm hs hk L le_rfl
  let b := fun k : Fin D => (rightBoundary k, 0)
  have hb (k) : Refines W (b k) (b k) := ⟨rfl, Nat.zero_le _⟩
  have ht := bitDot_refines (entryAt M L) b b hb hs.terminal hk
  have he : chargedDot D (entryAt M L) b = dot D (entryAt M L) rightBoundary := by
    simp [chargedDot_spec, dot_spec, b]
  rw [he] at ht
  simp only [bitTransfer, chargedTransfer, hv.1, Refines, Nat.add_mul]
  exact ⟨ht.1, Nat.add_le_add hv.2 ht.2⟩

end Paper.TensorCost
