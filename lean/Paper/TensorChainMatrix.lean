import Paper.TensorChainCore
import Paper.IntegerQuery

/-!
# Local factors to explicit transfer kernels

Every gate occurrence is charged to the leftmost column of its endpoints,
whether the gate is written in ascending or descending order. A nearest-neighbor
gate in this column depends only on the current and next column words.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery

variable {L d : ℕ}

/-- A layer list with its time index. -/
abbrev Layers (L d : ℕ) := Fin d → List (WordGate L)

/-- Assignment of a gate to a single kernel, including vertical gates. -/
def owner (g : WordGate L) : Fin L := min g.1.2 g.2.1.2

/-- The subsequence of gates assigned to column j in each layer. -/
def slice (ls : Layers L d) (j : ℕ) (t : Fin d) : List (WordGate L) :=
  (ls t).filter fun g => decide ((owner g).val = j)

def columnCount (ls : Layers L d) (j : ℕ) : ℕ := ∑ t, (slice ls j t).length

private theorem sum_lengths (l : List (WordGate L)) :
    ∑ j ∈ range L, (l.filter fun g => decide ((owner g).val = j)).length = l.length := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have he (j : ℕ) :
        ((g :: l).filter fun k => decide ((owner k).val = j)).length =
          (l.filter fun k => decide ((owner k).val = j)).length +
          if (owner g).val = j then 1 else 0 := by
      by_cases h : (owner g).val = j <;> simp [List.filter_cons, h]
    simp_rw [he]
    rw [sum_add_distrib, ih, sum_ite_eq, if_pos (mem_range.mpr (owner g).isLt)]
    rfl

theorem sum_columnCount (ls : Layers L d) :
    (∑ j ∈ range L, columnCount ls j) = (List.ofFn ls).flatten.length := by
  unfold columnCount slice
  rw [sum_comm, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact sum_congr rfl fun t _ => sum_lengths (ls t)

/-- Read either of the two adjacent column words. -/
def adjacent (w d : ℕ) (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) (v : Site L) :
    WireValues d :=
  readWire w d i (if v.2.val = j then a else b) v.1

private theorem adjacent_eq (w d : ℕ) (i : Site L) (p : Fin L → Fin (dim w d i))
    (j : Fin L) (v : Site L) (hv : j.val ≤ v.2.val ∧ v.2.val ≤ j.val + 1) :
    adjacent w d i j.val (p j) (pad (dim_pos w d i) p j.succ) v = unpack w d i p v := by
  unfold adjacent unpack
  by_cases h : v.2.val = j.val
  · rw [if_pos h, Fin.ext h]
  · have he : j.succ = v.2.castSucc := Fin.ext (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
    rw [if_neg h, he, pad_castSucc]

private theorem adjacent_owner (g : WordGate L) (hg : gridDist g.1 g.2.1 ≤ 1) :
    ((owner g).val ≤ g.1.2.val ∧ g.1.2.val ≤ (owner g).val + 1) ∧
    ((owner g).val ≤ g.2.1.2.val ∧ g.2.1.2.val ≤ (owner g).val + 1) := by
  unfold gridDist at hg
  unfold owner
  rcases le_total g.1.2 g.2.1.2 with h|h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

section Factor
variable {R : Type*} [CommSemiring R]

private theorem prod_slices (l : List (WordGate L)) (f : Fin L → WordGate L → R)
    (F : WordGate L → R) (hf : ∀ g ∈ l, f (owner g) g = F g) :
    (∏ j : Fin L, ((l.filter fun g => decide ((owner g).val = j.val)).map (f j)).prod) =
      (l.map F).prod := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have he (j : Fin L) :
        (((g :: l).filter fun k => decide ((owner k).val = j.val)).map (f j)).prod =
        (if owner g = j then f j g else 1) *
        ((l.filter fun k => decide ((owner k).val = j.val)).map (f j)).prod := by
      by_cases h : owner g = j
      · simp [List.filter_cons, h]
      · have hn : (owner g).val ≠ j.val := fun e => h (Fin.ext e)
        simp [List.filter_cons, hn, h]
    simp_rw [he]
    rw [prod_mul_distrib, Fintype.prod_ite_eq, hf g List.mem_cons_self,
      ih (fun k h => hf k (List.mem_cons_of_mem _ h)), List.map_cons, List.prod_cons]

variable (ls : Layers L d) (W : Site L → WireValues d → R)
  (G : Fin d → WordGate L → WireValues d → WireValues d → R)

/-- All local factors of the layered network, before reindexing. -/
def factors (h : Site L → WireValues d) : R :=
  (∏ v, W v (h v)) * ∏ t, ((ls t).map fun g => G t g (h g.1) (h g.2.1)).prod

/-- A single transfer entry. The wire factors include the initial condition,
the terminal measurement and the constraints on idle wires. -/
def column (w : ℕ) (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) : R :=
  (if hj : j < L then ∏ r : Fin L, W (r, ⟨j,hj⟩) (readWire w d i a r) else 1) *
    ∏ t, ((slice ls j t).map fun g =>
      G t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1)).prod

theorem prod_column (w : ℕ) (i : Site L) (p : Fin L → Fin (dim w d i))
    (hne : ∀ t, ∀ g ∈ ls t, gridDist g.1 g.2.1 ≤ 1) :
    (∏ j : Fin L, column ls W G w i j.val (p j) (pad (dim_pos w d i) p j.succ)) =
      factors ls W G (unpack w d i p) := by
  unfold column factors
  rw [prod_mul_distrib, Fintype.prod_prod_type_right]
  congr 1
  · simp only [dif_pos (Fin.isLt _), Fin.eta, unpack]
  · rw [prod_comm]
    apply prod_congr rfl
    intro t _
    unfold slice
    apply prod_slices
    intro g hg
    obtain ⟨h₁, h₂⟩ := adjacent_owner g (hne t g hg)
    rw [adjacent_eq _ _ _ _ _ _ h₁, adjacent_eq _ _ _ _ _ _ h₂]

/-- Exact finite contraction for any such factors, including integer gates. -/
theorem transfer_column (w : ℕ) (i : Site L)
    (hne : ∀ t, ∀ g ∈ ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ v, ¬inside w d i v.1 → ∀ u, u ≠ 0 → W v u = 0) :
    (transfer (dim w d i) L (column ls W G w i)).1 = ∑ h, factors ls W G h := by
  rw [transfer_eq_sum (dim_pos w d i)]
  simp_rw [prod_column ls W G w i _ hne]
  apply sum_unpack
  intro h v hv hu
  rw [factors, prod_eq_zero (mem_univ v) (hs v hv (h v) hu), zero_mul]

end Factor
end Paper.TensorChain
