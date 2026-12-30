import Paper.TensorCostBinaryToss
import Paper.OracleInputMachine

/-! The complete binary sampler on an integer table. Index loops, scan passes
and record writes are charged at the full width-dependent RAM price. The
time-varying integer values are evaluated by the provably bounded binary
programs. Every comparison is valid for all seeds, including deterministic
thresholds and zero-weight histories. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.TensorChain Paper.ReadoutSeeds Paper.OracleInput Paper.Sampler

variable {L d r b w W : ℕ} {ls : Table L}

theorem TableBounds.event_size (h : TableBounds ls d r) (T : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) :
    (TensorChain.event ls T w i x s).1 ≤ 2^(eventBits L d r) := by
  let A := context T w i
  have hc := h.selected A i
  rw [← hc.depth]
  exact (le_max_left _ _).trans (hc.event A w i x s 0 hw).transfer.result

/-- Compute a context and cone once for the two signs, then compare the
sample word against a ratio using the binary cross-product test. -/
def bitTarget (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (word : Fin (2^b)) : Bool × ℕ :=
  let p := prepare ls T w i
  let e := bitSelected W p.1.2 p.1.1 w i x
  let z := e false
  let o := e true
  let out := bitToss W b z.1 o.1 word
  (out.1, p.2 * opCost W + (z.2 + o.2) + out.2)

theorem bitTarget_refines (h : TableBounds ls d r) (T : Finset (Site L))
    (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (word : Fin (2^b)) :
    let W := digitsIn L d r b
    Refines W (bitTarget W ls T w i x word) (target ls T w i x word) := by
  intro W
  have hz := bitEvent_refines h T hw i x false b
  have ho := bitEvent_refines h T hw i x true b
  have hs := toss_size word (h.event_size T hw i x false) (h.event_size T hw i x true)
  have ht := bitToss_refines word hs (magnitude_room L d r b) (by omega)
  simp only [bitTarget, prepare_eq, target_spec, Refines]
  let m := bitEvent W ls T w i x
  let e := event ls T w i x
  let k := (prepare ls T w i).2
  change (bitToss W b (m false).1 (m true).1 word).1 =
      toss b (e false).1 (e true).1 word ∧
    k*opCost W + ((m false).2+(m true).2) + (bitToss W b (m false).1 (m true).1 word).2 ≤
      (k + ((e false).2 + (e true).2) + tossCost)*opCost W
  have h₀ : (m false).1 = (e false).1 := hz.1
  have h₁ : (m true).1 = (e true).1 := ho.1
  rw [h₀,h₁,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact ⟨ht.1, Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add hz.2 ho.2)) ht.2⟩

def bitSweep (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (seed : ↥T → Fin (2^b)) : ℕ → Record L × ℕ
  | 0 => (Vector.ofFn fun _ => false, rowCost L*opCost W)
  | k+1 =>
    let v := bitSweep W ls T w seed k
    if hk : k < L*L then
      let i := rowMajor L ⟨k,hk⟩
      let y := if hi : i ∈ T then bitTarget W ls T w i (lookup v.1) (seed ⟨i,hi⟩)
        else (false, opCost W)
      (write v.1 k y.1, v.2 + (y.2 + rowCost L*opCost W))
    else v

theorem bitSweep_refines (h : TableBounds ls d r) (T : Finset (Site L))
    (hw : w ≤ L) (seed : ↥T → Fin (2^b)) (k : ℕ) :
    let W := digitsIn L d r b
    Refines W (bitSweep W ls T w seed k) (sweepBits ls T w seed k) := by
  intro W
  induction k with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    rw [bitSweep,sweepBits]
    by_cases hk : k < L*L
    · let i := rowMajor L ⟨k,hk⟩
      simp only [dif_pos hk, Refines, ih.1, Nat.add_mul]
      by_cases hi : rowMajor L ⟨k,hk⟩ ∈ T
      · simp only [dif_pos hi]
        have ht := bitTarget_refines h T hw i (lookup (sweepBits ls T w seed k).1) (seed ⟨i,hi⟩)
        exact ⟨congrArg _ ht.1, Nat.add_le_add ih.2 (Nat.add_le_add_right ht.2 _)⟩
      · simp only [dif_neg hi, Nat.one_mul]
        exact ⟨trivial, Nat.add_le_add ih.2 le_rfl⟩
    · simp only [dif_neg hk]
      exact ih

def bitRetain (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) : (↥T → Bool) × ℕ :=
  let v := bitSweep W ls T w seed (L*L)
  (fun i => lookup v.1 i.val, v.2 + rowCost L*opCost W)

theorem bitRetain_refines (h : TableBounds ls d r) (T : Finset (Site L))
    (hw : w ≤ L) (seed : ↥T → Fin (2^b)) :
    let W := digitsIn L d r b
    Refines W (bitRetain W ls T w b seed) (retain ls T w b seed) := by
  have hv := bitSweep_refines h T hw seed (L*L)
  simp only [bitRetain, retain, Refines, hv.1, Nat.add_mul]
  exact ⟨trivial,Nat.add_le_add_right hv.2 _⟩


def bitMask (W g : ℕ) (seed : Words L b) : Finset (Site L) :=
  univ.filter fun i => (Bit.lt W (seed i).val g).1

def bitFinish (W : ℕ) (S : Finset (Site L)) (u : ℕ) (seed : Words L b) (v : Record L) :
    Record L :=
  Vector.ofFn fun j =>
    let i := rowMajor L j
    if i ∈ S then (Bit.le W u (seed i).val).1 else v[j.val]

theorem bitMask_eq {g : ℕ} (seed : Words L b) (hg : g ≤ 2^b) (hb : b < W) :
    bitMask W g seed = mask g seed := by
  have hw : 2^b < (2:ℕ)^W := Nat.pow_lt_pow_right (by decide) hb
  ext i
  simp only [bitMask, mask, mem_filter,
    (Bit.lt_spec ((seed i).isLt.trans hw) (hg.trans_lt hw)).1, decide_eq_true_eq]

theorem bitFinish_eq {u : ℕ} (S : Finset (Site L)) (seed : Words L b) (v : Record L)
    (hu : u ≤ 2^b) (hb : b < W) : bitFinish W S u seed v = OracleInput.finish S u seed v := by
  have hw : 2^b < (2:ℕ)^W := Nat.pow_lt_pow_right (by decide) hb
  have hc (i : Site L) := (Bit.le_spec (hu.trans_lt hw) ((seed i).isLt.trans hw)).1
  simp only [bitFinish, OracleInput.finish, hc]

def bitMachine (W : ℕ) (ls : Table L) (w g u : ℕ) (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let S := bitMask W g seed.1
  let v := bitSweep W ls (univ \ S) w (fun i => seed.2 i.val) (L*L)
  (lookup (bitFinish W S u seed.2 v.1), v.2 + maskCost L*opCost W)

theorem bitMachine_refines (h : TableBounds ls d r) (hw : w ≤ L) {g u : ℕ}
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) (seed : Seed L b) :
    let W := digitsIn L d r b
    Refines W (bitMachine W ls w g u seed) (machine ls w g u seed) := by
  have hb : b < digitsIn L d r b := by unfold digitsIn; omega
  have hv := bitSweep_refines h (univ \ mask g seed.1) hw (fun i => seed.2 i.val) (L*L)
  let run (S : Finset (Site L)) :=
    let v := bitSweep (digitsIn L d r b) ls (univ \ S) w (fun i => seed.2 i.val) (L*L)
    (lookup (bitFinish (digitsIn L d r b) S u seed.2 v.1),
      v.2 + maskCost L*opCost (digitsIn L d r b))
  intro W
  change Refines W (run (bitMask W g seed.1)) _
  rw [bitMask_eq seed.1 hg hb]
  simp only [run, bitFinish_eq _ _ _ hu hb, machine, Refines, hv.1, Nat.add_mul]
  exact ⟨trivial,Nat.add_le_add_right hv.2 _⟩

end Paper.TensorCost
