import Paper.OperationalCostDot
import Paper.TensorCostMachine

/-!
# Pricing the indexed loop at the physical event

Every materialized matrix entry already pays a full scan allowance.
There are exactly L D² entries. A charged setup reserves work linear
in D even for the empty transfer. These two lower bounds absorb the
extra cursor, lookup and storage charges with a constant factor.
-/

set_option autoImplicit false
namespace Paper.OperationalCost
open Finset Paper.Circuit Paper.ReadoutSeeds Paper.TensorCost
open Paper.TensorChain (dim scanCost setupCost)

variable {L D W b A : ℕ}

/-- Pointwise equality of outputs and a factor-three bound on the
augmented bit charge. This comparison uses no distribution over inputs. -/
def Simulates {α : Type} (p q : α × ℕ) : Prop := p.1 = q.1 ∧ p.2 ≤ 3*q.2

private theorem dot_lower (v : Fin D → GaussianInt) (f : Fin D → GaussianInt × ℕ)
    (h : ∀ i, A ≤ (f i).2) : D*A ≤ (bitDot W D v f).2 := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul n,bitDot]
    have hp := ih (fun i => v i.castSucc) (fun i => f i.castSucc) (fun i => h i.castSucc)
    exact (Nat.add_le_add hp (h (Fin.last n))).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem transfer_lower (m : CostMatrix D) (L W : ℕ)
    (h : ∀ j i k, A ≤ (m j i k).2) :
    L*(D*(D*A)) ≤ (bitTransfer W m L).2 := by
  apply le_trans _ (Nat.le_add_right (bitForward W m L).2 _)
  induction L with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul j,bitForward]
    apply Nat.add_le_add ih
    simp only [Vector.getElem_ofFn,Fin.eta]
    have hs := sum_le_sum (s := univ) fun k (_ : k ∈ (univ : Finset (Fin D))) =>
      dot_lower (W := W) (fun i => (bitForward W m j).1[i.val])
        (fun i => m j i k) (fun i => h j i k)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hs

private theorem allowance (D L d n W : ℕ) :
    (slots D L + D) * overhead W ≤
      2 * (L*(D*(D*(16 * opCost W))) + setupCost D L d n * opCost W) := by
  have h : slots D L + D ≤ 2*D + 2*L*D*D := by
    have hd : D ≤ D*D := by nlinarith
    unfold slots
    nlinarith [Nat.mul_le_mul_left L hd]
  apply (Nat.mul_le_mul_right (overhead W) h).trans
  have hs : 16*D ≤ setupCost D L d n := Nat.le_add_left _ _
  calc
    _ = 2 * (L*(D*(D*(16 * opCost W))) + (16*D) * opCost W) := by unfold overhead; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)

private def eventLoop (u W : ℕ) (tab : Table L) (B : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  let z := transfer u W (bitKernel tab.get B w i x s W) L
  (z.1.re.natAbs, z.2 + setupCost (dim w tab.length i) L tab.length tab.flatten.length * opCost W)

private theorem eventLoop_eq (u W : ℕ) (tab : Table L) (B : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    let D := dim w tab.length i
    eventLoop u W tab B w i x s = pay (bitSelected W tab B w i x s) ((slots D L + D)*u) := by
  simp only [eventLoop,transfer_eq,pay,bitSelected,Prod.mk.injEq,true_and]
  exact Nat.add_right_comm _ _ _

def event (W : ℕ) (tab : Table L) (B : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  eventLoop (overhead W) W tab B w i x s

theorem event_eq (W : ℕ) (tab : Table L) (B : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    let D := dim w tab.length i
    event W tab B w i x s = pay (bitSelected W tab B w i x s) ((slots D L + D)*overhead W) :=
  eventLoop_eq _ _ _ _ _ _ _ _

theorem event_simulates (W : ℕ) (tab : Table L) (B : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    Simulates (event W tab B w i x s) (bitSelected W tab B w i x s) := by
  let D := dim w tab.length i
  let m := bitKernel tab.get B w i x s W
  have hk (j : ℕ) (a c : Fin D) : 16 * opCost W ≤ (m j a c).2 := by
    have hscan : 16 ≤ scanCost L tab.length (List.ofFn tab.get).flatten.length := by
      unfold scanCost
      omega
    exact (Nat.mul_le_mul_right _ hscan).trans (Nat.le_add_left _ _)
  have ht := transfer_lower m L W hk
  have hp : (slots D L + D) * overhead W ≤ 2 * (bitSelected W tab B w i x s).2 :=
    (allowance D L tab.length tab.flatten.length W).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht _))
  rw [event_eq]
  refine ⟨rfl,(Nat.add_le_add_left hp _).trans_eq ?_⟩
  exact (show ∀ a : ℕ, a + 2*a = 3*a by intro a; omega) _

def target (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (word : Fin (2^b)) : Bool × ℕ :=
  let p := OracleInput.prepare ls T w i
  let e := event W p.1.2 p.1.1 w i x
  let z := e false
  let o := e true
  let out := bitToss W b z.1 o.1 word
  (out.1, p.2 * opCost W + (z.2 + o.2) + out.2)

theorem target_simulates (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (word : Fin (2^b)) :
    Simulates (target W ls T w i x word) (bitTarget W ls T w i x word) := by
  let p := OracleInput.prepare ls T w i
  have hz := event_simulates W p.1.2 p.1.1 w i x false
  have ho := event_simulates W p.1.2 p.1.1 w i x true
  simp only [Simulates,target,bitTarget,show OracleInput.prepare ls T w i = p from rfl,
    hz.1,ho.1,true_and]
  have := hz.2
  have := ho.2
  omega

end Paper.OperationalCost
