import Paper.TensorChainTrim

/-!
# The per-column and total arithmetic bounds of S2

Every coefficient product or addition has unit charge. One transfer costs
at most D^5 with D = 4^((d+1)h), including generation of its entries from
the actual gate factors. The separate word and bit analyses include scans
and indices. The extra exterior contraction costs exactly 2D.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.TensorCost Paper.ReadoutSeeds

variable {D L d : ℕ}

def columnOps (M : ℕ → Fin D → Fin D → GaussianInt × ℕ) (j : ℕ) : ℕ :=
  2*(D*D) + ∑ b : Fin D, ∑ a : Fin D, (M j a b).2

theorem transfer_ops (M : ℕ → Fin D → Fin D → GaussianInt × ℕ) (n : ℕ) :
    (chargedTransfer M n).2 = (∑ j ∈ range n, columnOps M j) + 2*D := by
  rw [chargedTransfer_cost]
  simp only [columnOps, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  ring

theorem dim_pow (w d : ℕ) (i : Site L) (k : ℕ) :
    dim w d i ^ k = 2 ^ (2 * (d+1) * height w d i * k) := by
  rw [dim, pow_mul 2 _ k, pow_mul 2 _ (height w d i), pow_mul 2 2 (d+1)]
  rfl

private theorem entry_charge (w d : ℕ) (i : Site L) :
    2 + (height w d i * (d+3) + d+1 + 2*(d*height w d i)) ≤ dim w d i ^ 3 := by
  rw [dim_pow]
  apply le_trans _ Nat.lt_two_pow_self.le
  have hh := height_pos w d i
  nlinarith

variable (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
  (x : Site L → Bool) (s : Bool)

theorem one_column_arithmetic (hm : ∀ t, Matching (ls t))
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1)
    {j : ℕ} (hj : j < L) :
    columnOps (trimmed ls A w i x s) j ≤ dim w d i ^ 5 := by
  let M := dim w d i
  let h := height w d i
  have hc := columnCount_le ls w i j hm hs
  simp only [columnOps, trimmed_cost ls A w i x s hj, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  calc
    _ = M^2 * (2 + (h*(d+3) + d+1 + 2*columnCount ls j)) := by
      unfold M h
      ring
    _ ≤ M^2 * M^3 := Nat.mul_le_mul_left _ (le_trans
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _) _)
      (entry_charge w d i))
    _ = _ := (pow_add M 2 3).symm

theorem event_arithmetic (hm : ∀ t, Matching (ls t))
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (chargedTransfer (trimmed ls A w i x s) L).2 ≤
      (L+2) * dim w d i ^ 5 := by
  rw [transfer_ops, Nat.add_mul]
  apply Nat.add_le_add
  · have h := sum_le_sum (s := range L)
      (fun j hj => one_column_arithmetic ls A w i x s hm hs (mem_range.mp hj))
    simpa only [sum_const, card_range, smul_eq_mul] using h
  · exact Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) _)

/-- A convenient explicit constant in the exponent of the manuscript's
arithmetic estimate at positive depth. -/
theorem exponent_bound (w : ℕ) (hd : 1 ≤ d) (i : Site L) :
    dim w d i ^ 5 ≤ 2 ^ (60*d*(w+d)) := by
  rw [dim_pow]
  apply Nat.pow_le_pow_right (by decide)
  have ht : (d+1)*height w d i ≤ 2*d*(3*(w+d)) :=
    Nat.mul_le_mul (by omega) ((height_le w d i).trans (by omega))
  nlinarith

/-- One integer obtained without multiplying the idle rows beyond the strip. -/
def arithmeticEvent (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  let z := chargedTransfer (trimmed tab.get A w i x s) L
  (z.1.re.natAbs, z.2)

theorem arithmeticEvent_spec (tab : Table L) (hA : ∀ v ∈ insert i A, inside w tab.length i v.1)
    (hm : ∀ l ∈ tab, Matching l)
    (hs : ∀ g ∈ tab.flatten,
      inside w tab.length i g.1.1 ∧ inside w tab.length i g.2.1.1) :
    (arithmeticEvent tab A w i x s).1 = (selectedEvent tab A w i x s).1 ∧
    (arithmeticEvent tab A w i x s).2 ≤ (L+2)*dim w tab.length i ^ 5 := by
  refine ⟨?_, event_arithmetic _ _ _ _ _ _ (fun t => hm _ (tab.get_mem t))
    (fun t g hg => hs _ (List.mem_flatten.mpr ⟨_, tab.get_mem t, hg⟩))⟩
  simp only [arithmeticEvent, selectedEvent, chargedTransfer_value, chargedKernel_value,
    trimmed_value tab.get A w i x s hA]

end Paper.TensorChain
