import Paper.Seeded.ColumnFactorBits
import Paper.Seeded.ColumnBudget
import Paper.Seeded.ColumnRefine

/-!
# Binary event computation and a binary threshold, on the same inputs

The transfer reserves the full price of each local call even when the
actual filtered lists shorten a product. The factor theorem supplies both
the equality needed to replace each call and its charge within the reservation.
One of the setup slots is spent on the division-free threshold test.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnBitDraw

open Paper.Seeded.Circuit Paper.Seeded.IntegerQuery Paper.Seeded.ColumnPack Paper.Seeded.ColumnLocal
open Paper.Seeded.ColumnSchedule Paper.Seeded.ColumnInput Paper.Seeded.ColumnArithmetic
open Paper.Seeded.ColumnBudget

variable {L d H p k b : ℕ} {gs : List (WordGate L)}

def eval (k H : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) : BinaryCost.Run GaussianInt :=
  if h : Fits gs H then
    ColumnRefine.execute k (alphabet H) L
      (fun j u v w => (ColumnFactorBits.cell k h A i x s j u v w).val)
      (factorOps (L*L) gs.length H)
  else ⟨0,0⟩

/-- The raw transfer tables, the local products, and the 2^b threshold
all fit. The last field is the intermediate product exponent before scaling. -/
structure Room (L H p b k : ℕ) : Prop where
  table : scale L p H ≤ k
  seed : b ≤ k
  local_bound : (p+1)*2*H+p+2 ≤ k

theorem room (L d w b : ℕ) :
    Room L (slots d w) (precision L d b + 2) b (registers L d w b) := by
  unfold registers
  dsimp only
  constructor
  · omega
  · omega
  · unfold scale
    simp only [Nat.mul_add,Nat.mul_one]
    omega

theorem event_spec (h : Fits gs H) (hg : Small gs p) (hk : Room L H p b k)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let M := factorOps (L*L) gs.length H
    let r := ColumnContract.run H M gs A i x s
    let t := eval k H gs A i x s
    t.val = r.val ∧ t.ops ≤ r.ops * bitUnits k ∧ t.val.re.toNat ≤ 2^k ∧
      ∀ j u v w, (ColumnFactorBits.cell k h A i x s j u v w).ops ≤ M * bitUnits k := by
  intro M r t
  have hx := measured h hg M A i x s
  have hsc : (2:ℕ)^scale L p H ≤ 2^k := Nat.pow_le_pow_right (by decide) hk.table
  have hpeak : r.peak ≤ 2^k := hx.2.1.2.trans hsc
  have he := ColumnFactorBits.cell_spec h hg hk.local_bound A i x s
  have hc : (fun j u v w => (ColumnFactorBits.cell k h A i x s j u v w).val) =
      cell h A i x s := by
    funext j u v w
    exact (he j u v w).1
  have hs : t.val = r.val ∧ t.ops ≤ r.ops * bitUnits k := by
    unfold r t ColumnContract.run eval at *
    rw [dif_pos h] at hpeak
    rw [dif_pos h,dif_pos h,hc]
    exact ColumnRefine.refine_execute k _ _ _ _ hpeak
  refine ⟨hs.1, hs.2, ?_,fun j u v w => (he j u v w).2⟩
  rw [hs.1]
  refine le_trans (b := ColumnDP.size r.val) ?_ (hx.2.1.1.trans hsc)
  unfold ColumnDP.size
  omega

def draw (k d H : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (seed : Fin (2^b)) : BinaryCost.Run Bool :=
  let a := eval k H gs A i x false
  let c := eval k H gs A i x true
  let t := ColumnArithmetic.threshold k b a.val.re.toNat c.val.re.toNat seed.val
  ⟨t.val, ((setupOps L d H - 1) * bitUnits k + t.ops) + a.ops + c.ops⟩

theorem draw_spec (h : Fits gs H) (hg : Small gs p) (hk : Room L H p b k)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (seed : Fin (2^b)) :
    let t := draw k d H gs A i x seed
    let r := ColumnSchedule.draw d H gs A i x seed
    t.val = r.val ∧ t.ops ≤ r.ops * bitUnits k := by
  have ha := event_spec h hg hk A i x false
  have hc := event_spec h hg hk A i x true
  have ht := threshold_spec ha.2.2.1 hc.2.2.1
    (Nat.pow_le_pow_right (by decide) hk.seed) seed.isLt
  constructor
  · simp only [draw, ColumnSchedule.draw]
    rw [ht.1, ha.1, hc.1]
  · simp only [draw, ColumnSchedule.draw, add_mul]
    refine Nat.add_le_add (Nat.add_le_add ?_ ha.2.1) hc.2.1
    refine (Nat.add_le_add_left ht.2 _).trans ?_
    rw [← Nat.succ_mul]
    have hl : 1 ≤ setupOps L d H := by unfold setupOps; dsimp only; omega
    exact Nat.mul_le_mul_right (bitUnits k) (Nat.sub_add_cancel hl).le

end Paper.Seeded.ColumnBitDraw
