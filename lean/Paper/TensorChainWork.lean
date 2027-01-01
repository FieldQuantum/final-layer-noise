import Paper.TensorChainMatrix

/-!
# A counted version of the transfer evaluator

The charge on an entry is paid at the point where that entry is consumed.
Only the preceding vector is shared across all output coordinates. The
running counter is instrumentation and is not needed to recover the value.
Each addition or multiplication in the coefficient ring has unit charge here.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset Paper.Circuit Paper.Contraction Paper.IntegerQuery

variable {R : Type*} [CommSemiring R] {L d D : ℕ}

/-- Charge each matrix entry exactly once, followed by a multiply and an add. -/
def chargedDot : (n : ℕ) → (Fin n → R) → (Fin n → R × ℕ) → R × ℕ
  | 0, _, _ => (0, 0)
  | n+1, a, b =>
    let prev := chargedDot n (fun i => a i.castSucc) (fun i => b i.castSucc)
    let z := b (Fin.last n)
    (prev.1 + a (Fin.last n) * z.1, prev.2 + z.2 + 2)

theorem chargedDot_spec (n : ℕ) (a : Fin n → R) (b : Fin n → R × ℕ) :
    chargedDot n a b = ((dot n a (fun i => (b i).1)).1, 2*n + ∑ i, (b i).2) := by
  induction n with
  | zero => simp [chargedDot, dot]
  | succ n ih =>
    rw [chargedDot, ih, Fin.sum_univ_castSucc, dot]
    simp only [Prod.mk.injEq, true_and]
    omega

variable (M : ℕ → Fin D → Fin D → R × ℕ)

/-- The uninstrumented matrix. -/
def plain (j : ℕ) (a b : Fin D) : R := (M j a b).1

/-- Materialize a vector per transfer, preserving the counter of each dot
product until the whole vector has been summed. -/
def chargedForward : ℕ → Vector R D × ℕ
  | 0 => (Vector.ofFn fun _ => 1, 0)
  | n + 1 =>
    let prev := chargedForward n
    let row := Vector.ofFn fun y : Fin D =>
      chargedDot D (fun i => prev.1[i.val]) (fun i => M n i y)
    (Vector.ofFn (fun y => row[y.val].1), prev.2 + ∑ y : Fin D, row[y.val].2)

theorem chargedForward_value (n : ℕ) :
    (chargedForward M n).1 =
      (forward (D := fun _ => D) (fun _ => 1) (plain M) n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chargedForward, forward]
    simp only [Vector.getElem_ofFn, chargedDot_spec, ih, plain]

theorem chargedForward_cost (n : ℕ) :
    (chargedForward M n).2 = 2*(n*(D*D)) +
      ∑ j ∈ range n, ∑ b : Fin D, ∑ a : Fin D, (M j a b).2 := by
  induction n with
  | zero => simp [chargedForward]
  | succ n ih =>
    rw [chargedForward, sum_range_succ]
    simp only [Vector.getElem_ofFn, chargedDot_spec, ih, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fin.eta]
    ring

/-- Include the terminal dot product with the pinned right boundary. -/
def chargedTransfer (n : ℕ) : R × ℕ :=
  let p := chargedForward M n
  let z := dot D (fun i => p.1[i.val]) (fun k => if k.val = 0 then 1 else 0)
  (z.1, p.2 + z.2)

theorem chargedTransfer_value (n : ℕ) :
    (chargedTransfer M n).1 = (transfer D n (plain M)).1 := by
  simp only [chargedTransfer, transfer, contract, chargedForward_value]

theorem chargedTransfer_cost (n : ℕ) :
    (chargedTransfer M n).2 = 2*(n*(D*D) + D) +
      ∑ j ∈ range n, ∑ b : Fin D, ∑ a : Fin D, (M j a b).2 := by
  simp only [chargedTransfer, dot_spec, chargedForward_cost]
  ring

/-- Count the costs of the factors and one multiplication for each factor. -/
def chargedProd : List (R × ℕ) → R × ℕ
  | [] => (1, 0)
  | z :: l =>
    let p := chargedProd l
    (z.1 * p.1, z.2 + 1 + p.2)

theorem chargedProd_value (l : List (R × ℕ)) :
    (chargedProd l).1 = (l.map Prod.fst).prod := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [chargedProd, ih]

theorem chargedProd_cost (l : List (R × ℕ)) :
    (chargedProd l).2 = (l.map Prod.snd).sum + l.length := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [chargedProd, ih, List.map_cons, List.sum_cons, List.length_cons]; omega

theorem chargedProd_const {ι : Type*} (l : List ι) (f : ι → R × ℕ) (k : ℕ)
    (hf : ∀ a, (f a).2 = k) :
    (chargedProd (l.map f)).2 = (k+1)*l.length := by
  induction l with
  | nil => simp [chargedProd]
  | cons z l ih =>
    simp only [List.map_cons, chargedProd, ih, hf, List.length_cons]
    ring

theorem chargedProd_ofFn {n : ℕ} (f : Fin n → R × ℕ) :
    (chargedProd (List.ofFn f)).2 = (∑ a, (f a).2) + n := by
  rw [chargedProd_cost, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  rfl

variable (ls : Layers L d) (W : Site L → WireValues d → R × ℕ)
  (G : Fin d → WordGate L → WireValues d → WireValues d → R × ℕ)

/-- A counted transfer entry. B is extra charge for obtaining the assigned
gate subsequences and managing the local iteration. -/
def chargedColumn (B w : ℕ) (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) : R × ℕ :=
  let wires := if hj : j < L then
      chargedProd (List.ofFn fun r : Fin L => W (r, ⟨j,hj⟩) (readWire w d i a r))
    else (1, 0)
  let gates := chargedProd (List.ofFn fun t =>
    chargedProd ((slice ls j t).map fun g =>
      G t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1)))
  (wires.1 * gates.1, wires.2 + gates.2 + 1 + B)

theorem chargedColumn_value (B w : ℕ) (i : Site L) :
    plain (chargedColumn ls W G B w i) =
      column ls (fun v u => (W v u).1) (fun t g u v => (G t g u v).1) w i := by
  funext j a b
  by_cases h : j < L <;>
    simp [plain, chargedColumn, column, chargedProd_value, List.map_ofFn, List.prod_ofFn,
      Function.comp_def, h]

theorem chargedColumn_cost {ω β : ℕ} (hW : ∀ v u, (W v u).2 = ω)
    (hG : ∀ t g u v, (G t g u v).2 = β)
    (B w : ℕ) (i : Site L) (j : ℕ) (hj : j < L) (a b : Fin (dim w d i)) :
    (chargedColumn ls W G B w i j a b).2 =
      L*(ω+1) + d + 1 + B + (β+1)*columnCount ls j := by
  unfold chargedColumn
  simp only [dif_pos hj, chargedProd_ofFn, hW, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  have he (t : Fin d) :
      (chargedProd ((slice ls j t).map fun g =>
        G t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1))).2 =
      (β+1)*(slice ls j t).length := chargedProd_const _ _ _ fun _ => hG _ _ _ _
  simp_rw [he]
  rw [← mul_sum, columnCount]
  ring

/-- Uniform word-operation budget for one event given the selected cone.
Here m counts gate occurrences in the cone. -/
def charge (D L d m ω β B : ℕ) : ℕ :=
  2*(L*(D*D) + D) + D*D*(L*(L*(ω+1) + d + 1 + B) + (β+1)*m)

theorem chargedSweep_cost {ω β : ℕ} (hW : ∀ v u, (W v u).2 = ω)
    (hG : ∀ t g u v, (G t g u v).2 = β)
    (B w : ℕ) (i : Site L) :
    (chargedTransfer (chargedColumn ls W G B w i) L).2 =
      charge (dim w d i) L d (List.ofFn ls).flatten.length ω β B := by
  rw [chargedTransfer_cost, charge]
  congr 1
  have hc : L*(L*(ω+1)+d+1+B) = ∑ _j ∈ range L, (L*(ω+1)+d+1+B) := by simp
  rw [← sum_columnCount, mul_sum, hc, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [chargedColumn_cost ls W G hW hG B w i j (mem_range.mp hj),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end Paper.TensorChain
