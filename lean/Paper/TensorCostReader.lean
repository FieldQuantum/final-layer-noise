import Paper.TensorCostForward
import Paper.TensorCostColumn
import Paper.TensorChainScans

/-! A binary implementation of mixed-radix indexing. The two stages extract
one site's history and one time slice of that history. Division and remainder
are implemented by restoring division on the proved word widths. -/
set_option autoImplicit false
namespace Paper.TensorCost
open FinalLayer Paper.Circuit Paper.TensorChain

variable {L W w d : ℕ}

def bitPower (W base : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 =>
    let p := bitPower W base n
    let t := Bit.mul W p.1 base
    (t.1, p.2+t.2)

theorem bitPower_spec {a n : ℕ} (ha : a < 2^W) (h : ∀ m ≤ n, a^m < 2^W) :
    (bitPower W a n).1 = a^n ∧ (bitPower W a n).2 ≤ n*opCost W := by
  induction n with
  | zero => simp [bitPower]
  | succ n ih =>
    have hn := ih (fun m hm => h m (Nat.le_succ_of_le hm))
    have hh : (bitPower W a n).1 < 2^W := hn.1.trans_lt (h n n.le_succ)
    have ht := Bit.mul_spec hh ha
    simp only [bitPower]
    constructor
    · rw [ht.1, hn.1, pow_succ]
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hn.2 (ht.2.trans (Nat.mul_le_mul_right _ (by decide : 128 ≤ 16384)))

def bitDigit (W x m n : ℕ) : ℕ × ℕ :=
  let q := Bit.div W x m
  let rem := Bit.divMod W q.1 n
  (rem.1.2, q.2 + rem.2)

theorem bitDigit_spec {x m n : ℕ} (hx : x < 2^W) (hm : m < 2^W) (hn : n < 2^W) :
    (bitDigit W x m n).1 = x/m%n ∧ (bitDigit W x m n).2 ≤ 2*opCost W := by
  have hq := Bit.div_spec hx hm
  have hq' : (Bit.div W x m).1 < 2^W := hq.1.trans_lt ((Nat.div_le_self _ _).trans_lt hx)
  have hr := Bit.divMod_spec hq' hn
  simp only [bitDigit]
  constructor
  · rw [hr.1, hq.1]
  · rw [two_mul]
    have h : 1024*(W+1)^2 ≤ opCost W := Nat.mul_le_mul_right _ (by decide : 1024 ≤ 16384)
    exact Nat.add_le_add (hq.2.trans h) (hr.2.trans h)

def unpackPair (x : ℕ) : Qubit × Qubit :=
  (⟨x/2%2, Nat.mod_lt _ (by decide)⟩, ⟨x%2, Nat.mod_lt _ (by decide)⟩)

theorem unpackPair_eq (x : ℕ) (hx : x < 4) :
    unpackPair x = (finProdFinEquiv (m := 2) (n := 2)).symm ⟨x,hx⟩ := by
  apply Prod.ext
  · exact Fin.ext (show x/2%2 = x/2 from Nat.mod_eq_of_lt (by omega))
  · rfl

/-- The fixed charge covers the interval tests, offsets, and splitting the
two-bit digit. No full array of digits is built. -/
def bitRead (W w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (v : Fin L)
    (t : Fin (d+1)) : (Qubit × Qubit) × ℕ :=
  if inside w d i v then
    let radix := bitPower W 4 (d+1)
    let col := bitPower W radix.1 (v.val-base w d i)
    let time := bitPower W 4 t.val
    let history := bitDigit W k.val col.1 radix.1
    let digit := bitDigit W history.1 time.1 4
    (unpackPair digit.1, radix.2 + col.2 + time.2 + history.2 + digit.2 + 16*opCost W)
  else (0,12*opCost W)

theorem bitRead_refines (i : Site L) (k : Fin (dim w d i)) (v : Fin L)
    (t : Fin (d+1)) (h : ReaderFits w d i W) :
    Refines W (bitRead W w d i k v t) (digitAt w d i k v t) := by
  by_cases hv : inside w d i v
  · have h₄ : 4 < 2^W := by simpa using h.timePowers 1 (by omega)
    have ht := bitPower_spec h₄ (n := t.val) (fun m hm => by
      simpa only [powers_spec] using h.timePowers m (hm.trans t.isLt.le))
    have hr := bitPower_spec h₄ (n := d+1) (fun m hm => by
      simpa only [powers_spec] using h.timePowers m hm)
    have hc := bitPower_spec h.radix (n := v.val-base w d i) (fun m hm => by
      simpa only [powers_spec] using h.rowPowers m (hm.trans hv.2.le))
    have hc' : (4^(d+1))^(v.val-base w d i) < 2^W := by
      simpa only [powers_spec] using h.rowPowers _ hv.2.le
    have ht' : 4^t.val < 2^W := by
      simpa only [powers_spec] using h.timePowers _ t.isLt.le
    have hh := bitDigit_spec (k.isLt.trans h.dimension) hc' h.radix
    have he := bitDigit_spec (h.division k.val k.isLt.le ((4^(d+1))^(v.val-base w d i))
      (4^(d+1))).2 ht' h₄
    simp only [Refines, bitRead, digitAt, if_pos hv, powers_spec, hr.1, hc.1, ht.1, hh.1]
    constructor
    · rw [he.1]
      exact unpackPair_eq _ _
    · apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hr.2 hc.2) ht.2) hh.2) he.2) _).trans
      exact le_of_eq (by ring)
  · simp only [Refines, bitRead, digitAt, if_neg hv, le_refl, and_self]

def bitHistory (W w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (v : Fin L) : Hist d :=
  fun t => (bitRead W w d i k v t).1

theorem bitHistory_eq (i : Site L) (k : Fin (dim w d i)) (v : Fin L)
    (h : ReaderFits w d i W) : bitHistory W w d i k v = readWire w d i k v :=
  funext fun t => (bitRead_refines i k v t h).1.trans (digitAt_value _ _ _ _ _ _)

theorem bitRead_cost (i : Site L) (k : Fin (dim w d i)) (v : Fin L)
    (t : Fin (d+1)) (h : ReaderFits w d i W) :
    (bitRead W w d i k v t).2 ≤ digitCost L d * opCost W :=
  (bitRead_refines i k v t h).2.trans (Nat.mul_le_mul_right _ (digitAt_cost _ _ _ _ _ _))

end Paper.TensorCost
