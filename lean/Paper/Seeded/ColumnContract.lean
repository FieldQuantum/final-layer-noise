import Paper.Seeded.GateHistory
import Paper.Seeded.ColumnLocal
import Paper.Seeded.ColumnPack
import Paper.Seeded.ColumnDP

/-!
# The executable contraction and the full paired sum

Column labels have exactly 16^H possibilities. At a physical boundary,
the dummy label is never read by a gate. Construct the table once per
column, working back from the last to the first. The output equality
holds for any signed integer gate entries.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnContract

open Finset Paper.Seeded.Circuit Paper.Seeded.IntegerQuery Paper.Seeded.ColumnInput
open Paper.Seeded.ColumnPack Paper.Seeded.ColumnLocal Paper.Seeded.GateHistory

variable {L H : ℕ} {gs : List (WordGate L)}

private theorem patch_eq (a : Fin L → Column H) (c k : Fin L)
    (h₁ : k.val ≤ c.val+1) (h₂ : c.val ≤ k.val+1) :
    patch c (ColumnDP.left a c) (a c) (ColumnDP.atCol a (c.val+1)) k = a k := by
  unfold patch
  split
  · rename_i h
    have eq : c.val - 1 = k.val := by omega
    simp [ColumnDP.left, show c.val ≠ 0 by omega, eq, ColumnDP.atCol, k.isLt]
  · split
    · rename_i h
      rw [h]
    · have eq : c.val + 1 = k.val := by omega
      simp [eq, ColumnDP.atCol, k.isLt]

theorem regroup (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (a : Fin L → Column H) :
    (∏ c : Fin L, cell h A i x s c.val (ColumnDP.left a c) (a c)
        (ColumnDP.atCol a (c.val+1))) =
    (∏ c, padCheck h c (a c)) *
      ((∏ j, weight gs (decode h a) j) * ∏ z, accept gs A i x s (decode h a) z) := by
  simp_rw [fun c => local_eq h A i x s a c _ _ (patch_eq a c)]
  unfold gates sites
  rw [prod_mul_distrib, prod_mul_distrib, prod_fiberwise, prod_fiberwise, mul_assoc]

/-- A proof of the reachable geometry is optional for the caller. On malformed
input the executable check fails before trying to index the padded array. -/
instance decidableFits (gs : List (WordGate L)) (H : ℕ) : Decidable (Fits gs H) :=
  decidable_of_iff
    ((∀ j : Fin gs.length, (gs.get j).1 ≠ (gs.get j).2.1) ∧
      (∀ j : Fin gs.length, (gs.get j).2.1.2.val = (key gs j).val ∨
        (gs.get j).2.1.2.val = (key gs j).val + 1) ∧
      ∀ c : Fin L, (univ.filter fun j => key gs j = c).card ≤ H)
    ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩,fun t => ⟨t.distinct,t.adjacent,t.width⟩⟩

/-- M is the charge per local factor, independent of numerical cancellations. -/
def run (H M : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ColumnDP.Scalar :=
  if h : Fits gs H then
    ColumnDP.execute (alphabet H) L (cell h A i x s) M
  else ColumnDP.load 0 0

theorem run_eq_sum (h : Fits gs H) (M : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (run H M gs A i x s).val =
      ∑ b : Hist gs, (∏ j, weight gs b j) * ∏ z, accept gs A i x s b z := by
  rw [run, dif_pos h, ColumnDP.execute_eq _ (alphabet_nodup H) alphabet_full,
    sum_packed h (fun b => (∏ j, weight gs b j) * ∏ z, accept gs A i x s b z)]
  exact sum_congr rfl (fun a _ => regroup h A i x s a)

/-- The two copies are traced exactly. No rounding is performed by the DP. -/
theorem run_eq (h : Fits gs H) (M : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (run H M gs A i x s).val = (numerator gs A i x s : GaussianInt) := by
  rw [run_eq_sum h]
  apply (expansion gs A i x s _).symm
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
  exact h.distinct j

theorem recover (h : Fits gs H) (M : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (run H M gs A i x s).val.re.toNat = numerator gs A i x s := by
  rw [run_eq h]
  simp

end Paper.Seeded.ColumnContract
