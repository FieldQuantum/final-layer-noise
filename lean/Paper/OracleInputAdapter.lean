import Paper.OracleInputDyadic
import Paper.IntegerSearch
import Paper.TensorCostSigned

/-!
# Bit arithmetic for arbitrary dyadic replies

The adapter accepts an upper bound on the length of the incoming
binary fields. It does not allocate an array indexed by their values.
The right-shift step uses the signed division circuit, including on
negative half ties. Word scans charge copies and counter increments.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open FinalLayer Paper.GatePrecision Paper.Circuit
open Paper.TensorCost.Bit

variable {L d p A w : ℕ}

/-- Scan to the highest set bit, with an initial allowance of w digits. -/
def logScan : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 8)
  | k+1, a =>
    if a < 2 then (0, 8*(k+2))
    else
      let t := logScan k (a/2)
      (t.1+1, t.2+8*(k+2))

private theorem log_div {a : ℕ} (ha : 2 ≤ a) : (a/2).log2 + 1 = a.log2 := by
  have hd : a/2 ≠ 0 := by omega
  have ht : a ≠ 0 := by omega
  have hf : ∀ n : ℕ, (a/2).log2 < n ↔ a.log2 < n+1 := by
    intro n
    rw [Nat.log2_lt hd, Nat.log2_lt ht, pow_succ, Nat.div_lt_iff_lt_mul (by decide)]
  have h := hf a.log2
  have h' := hf ((a/2).log2 + 1)
  omega

theorem logScan_spec {a : ℕ} (ha : a < 2^w) :
    (logScan w a).1 = a.log2 ∧ (logScan w a).2 ≤ 16*(w+1)^2 := by
  induction w generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a
    simp [logScan]
  | succ k ih =>
    by_cases h : a < 2
    · rw [logScan, if_pos h]
      have hl : a.log2 = 0 := by
        by_cases h0 : a = 0
        · simp [h0]
        · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr h))
      simp only [hl, true_and]
      nlinarith
    · rw [logScan, if_neg h]
      rw [pow_succ] at ha
      obtain ⟨he,hc⟩ := ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr ha)
      simp only [he, log_div (le_of_not_gt h), true_and]
      nlinarith

def adaptWidth (p A : ℕ) := p + A + 6

def twoPower (w n : ℕ) : ℤ × ℕ :=
  let t := shl w 1 n
  (t.1,t.2)

theorem twoPower_spec {n : ℕ} (h : n < w) :
    (twoPower w n).1 = 2^n ∧ (twoPower w n).2 ≤ 4*(w+1) := by
  have hs : 1 < (2:ℕ)^w := Nat.one_lt_two_pow (by omega)
  obtain ⟨he,hc⟩ := shl_spec hs n
  simp only [twoPower, he, one_mul, Nat.cast_pow, Nat.cast_ofNat, true_and]
  omega

private theorem power_size {n : ℕ} (h : n < w) : ((2:ℤ)^n).natAbs < 2^w := by
  rw [Int.natAbs_pow]
  exact Nat.pow_lt_pow_right (by decide) h

def nearBits (w p : ℕ) (x : Dyad) : ℤ × ℕ :=
  let s := twoPower w (p+1)
  let t := twoPower w x.2
  let u := twoPower w (x.2+1)
  let v := imul w x.1 s.1
  let a := iadd w v.1 t.1
  let r := ediv w a.1 u.1
  (r.1, s.2 + t.2 + u.2 + v.2 + a.2 + r.2 + 128*(w+1))

theorem nearBits_spec {x : Dyad} (hx : Encoded A x) (hs : ¬ cutoff p x ≤ x.2)
    (hw : p + A + 6 ≤ w) :
    (nearBits w p x).1 = nearest p x ∧ (nearBits w p x).2 ≤ 8192*(w+1)^2 := by
  have hlim := hx.limit p
  have hp : p+1 < w := by omega
  have ht : x.2 < w := by omega
  have hu : x.2 + 1 < w := by omega
  have hxw := hx.1.trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide) (show A ≤ w by omega))
  obtain ⟨hs',cs⟩ := twoPower_spec hp
  obtain ⟨ht',ct⟩ := twoPower_spec ht
  obtain ⟨hu',cu⟩ := twoPower_spec hu
  obtain ⟨hv,cv⟩ := imul_spec hxw (power_size hp)
  have hmul : (x.1 * 2^(p+1)).natAbs < 2^(p+A+2) := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    apply (Nat.mul_lt_mul_of_pos_right hx.1 (show 0 < (2:ℕ)^(p+1) by positivity)).trans_le
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmw := hmul.trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show p+A+2 ≤ w by omega))
  obtain ⟨ha,ca⟩ := iadd_spec hmw (power_size ht)
  have hsum : (x.1 * 2^(p+1) + 2^x.2).natAbs < 2^w := by
    apply (Int.natAbs_add_le _ _).trans_lt
    apply (Nat.add_lt_add hmul (power_size (show x.2 < p+A+2 by omega))).trans_le
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hr,cr⟩ := ediv_spec hsum (power_size hu) (by positivity)
  simp only [nearBits,hs',ht',hu',hv,ha,hr,nearest,true_and]
  nlinarith only [cs,ct,cu,cv,ca,cr]

/-- Compare against the length cutoff before constructing any shifted
word. The output is zero when the supplied dyadic is negligible. -/
def adapt (A p : ℕ) (x : Dyad) : ℤ × ℕ :=
  let w := adaptWidth p A
  let l := logScan A x.1.natAbs
  let u := add w (p+1) (l.1+1)
  let t := le w u.1 x.2
  let r := if t.1 then (0,0) else nearBits w p x
  (r.1, l.2 + u.2 + t.2 + r.2 + 128*(w+1))

def adaptCost (A p : ℕ) := 16384*(adaptWidth p A+1)^2

theorem adapt_spec {x : Dyad} (hx : Encoded A x) (p : ℕ) :
    (adapt A p x).1 = quantize p x ∧ (adapt A p x).2 ≤ adaptCost A p := by
  let w := adaptWidth p A
  have hw : w = p+A+6 := rfl
  have hlim : p + 1 + (x.1.natAbs.log2 + 1) ≤ p + A + 2 := hx.limit p
  have hw' := Nat.lt_two_pow_self (n := w)
  obtain ⟨hl,cl⟩ := logScan_spec hx.1
  obtain ⟨hu,cu⟩ := add_spec (show p+1 < 2^w by omega)
    (show x.1.natAbs.log2+1 < 2^w by omega)
  obtain ⟨ht,ct⟩ := le_spec (show p + 1 + (x.1.natAbs.log2 + 1) < 2^w by omega)
    (hx.2.trans_le (Nat.pow_le_pow_right (by decide) (show A ≤ w by omega)))
  have cl' : (logScan A x.1.natAbs).2 ≤ 16*(w+1)^2 :=
    cl.trans (by gcongr; omega)
  have hf : 128*(w+1) ≤ 128*(w+1)^2 := by nlinarith
  have cw : 32*(w+1) ≤ 32*(w+1)^2 := by nlinarith
  simp only [adapt,show adaptWidth p A = w from rfl,hl,hu,ht,decide_eq_true_eq,quantize,cutoff,adaptCost]
  split
  · refine ⟨rfl, ?_⟩
    change _ + _ + _ + 0 + 128*(w+1) ≤ 16384*(w+1)^2
    omega
  · obtain ⟨he,hc⟩ := nearBits_spec (p := p) hx ‹_› hw.ge
    refine ⟨he, ?_⟩
    change _ + _ + _ + (nearBits w p x).2 + 128*(w+1) ≤ 16384*(w+1)^2
    omega

def gateReply (A r : ℕ) (z : RawCode) : Code := fun a b =>
  ((adapt A (r+1) (z a b).1).1, (adapt A (r+1) (z a b).2).1)

def EncodedCode (A : ℕ) (z : RawCode) : Prop :=
  ∀ a b, Encoded A (z a b).1 ∧ Encoded A (z a b).2

theorem EncodedCode.gateReply_eq {z : RawCode} (h : EncodedCode A z) (r : ℕ) :
    gateReply A r z = encodeReply r z := by
  funext a b
  exact Prod.ext (adapt_spec (h a b).1 _).1 (adapt_spec (h a b).2 _).1

theorem ValidCode.gateReply_close {z : RawCode} {U : Gate EdgeSpace} {r : ℕ}
    (h : ValidCode (r+2) U z) (hw : EncodedCode A z) :
    Close r U (gateReply A r z) := by
  rw [hw.gateReply_eq]
  exact h.close

open Finset in
/-- This charge counts one invocation per real or imaginary component
of each occurrence. A single invocation for both components can also
be charged twice. A bounds service time as well as the field lengths. -/
def replyCost {ι : Type} [Fintype ι] (A r : ℕ) (z : ι → RawCode) :=
  ∑ i : ι × EdgeSpace × EdgeSpace,
    (A + (adapt A (r+1) (z i.1 i.2.1 i.2.2).1).2 +
     (A + (adapt A (r+1) (z i.1 i.2.1 i.2.2).2).2))

def replyBudget (A r d n : ℕ) := 16*d*n*((A+adaptCost A (r+1))+(A+adaptCost A (r+1)))

open Finset in
theorem replyCost_le {ι : Type} [Fintype ι] {z : ι → RawCode} (h : ∀ k, EncodedCode A (z k))
    {n : ℕ} (hc : Fintype.card (ι × EdgeSpace × EdgeSpace) ≤ 16*d*n) (r : ℕ) :
    replyCost A r z ≤ replyBudget A r d n := by
  unfold replyCost replyBudget
  apply (sum_le_sum (s := univ) fun i _ => Nat.add_le_add
    (Nat.add_le_add_left (adapt_spec (h i.1 i.2.1 i.2.2).1 (r+1)).2 A)
    (Nat.add_le_add_left (adapt_spec (h i.1 i.2.1 i.2.2).2 (r+1)).2 A)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

end Paper.OracleInput
