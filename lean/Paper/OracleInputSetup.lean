import Paper.OracleInputBoot

/-!
# Integer header computation

A bounded sequence of binary multiplications, scans, additions,
comparisons, and shifts computes the public program constants. This
refines the integer expressions used by the sampler. The working
width comes from the input sizes before any answer is requested.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Paper.CycleColumns Paper.TensorCost
variable {L d K M A w : ℕ}

def sizeBlock (w L M : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let n := Bit.mul w L L
  let t := Bit.mul w n.1 M
  let j := logScan w t.1
  let s := Bit.add w j.1 1
  let b := Bit.add w s.1 4
  ((n.1,s.1,b.1), n.2+t.2+j.2+s.2+b.2)

theorem sizeBlock_spec (h : BootFits L d K M w) :
    (sizeBlock w L M).1 = (L*L,scale (L*L) M,bits (L*L) M) ∧
    (sizeBlock w L M).2 ≤ opCost w := by
  obtain ⟨en,cn⟩ := Bit.mul_spec h.side h.side
  have hr := h.request
  unfold gateBits GatePrecision.precision at hr
  have hc := h.literal
  obtain ⟨et,ct⟩ := Bit.mul_spec (show L*L < 2^w by omega) h.inverse
  obtain ⟨ej,cj⟩ := logScan_spec h.product
  have hd := h.digit
  unfold bits scale at hd
  have hw : w < 2^w := Nat.lt_two_pow_self
  obtain ⟨es,cs⟩ := Bit.add_spec (show (L*L*M).log2 < 2^w by omega)
    (show 1 < 2^w by omega)
  obtain ⟨eb,cb⟩ := Bit.add_spec (show (L*L*M).log2+1 < 2^w by omega)
    (show 4 < 2^w by omega)
  have hm := Nat.le_self_pow (show 2 ≠ 0 by decide) (w+1)
  simp only [sizeBlock,en,et,ej,es,eb,bits,scale,opCost,true_and]
  omega

def gateBlock (w d n b : ℕ) : (ℕ × ℕ) × ℕ :=
  let y := Bit.mul w d n
  let z := Bit.mul w 6 y.1
  let s := Bit.add w n 1
  let t := Bit.add w n b
  let u := Bit.add w s.1 z.1
  let v := Bit.add w u.1 t.1
  let p := Bit.add w v.1 2
  ((v.1,p.1), y.2+z.2+s.2+t.2+u.2+v.2+p.2)

theorem gateBlock_spec (h : BootFits L d K M w) :
    (gateBlock w d (L*L) (bits (L*L) M)).1 = (gateBits L d M,gateBits L d M+2) ∧
    (gateBlock w d (L*L) (bits (L*L) M)).2 ≤ opCost w := by
  let n := L*L
  let b := bits (L*L) M
  have hr : n+1+6*(d*n)+(n+b)+12 < 2^w := h.request
  have hc := h.literal
  obtain ⟨ey,cy⟩ := Bit.mul_spec h.depth (show n < 2^w by omega)
  obtain ⟨ez,cz⟩ := Bit.mul_spec (show 6 < 2^w by omega) (show d*n < 2^w by omega)
  obtain ⟨es,cs⟩ := Bit.add_spec (show n < 2^w by omega) (show 1 < 2^w by omega)
  obtain ⟨et,ct⟩ := Bit.add_spec (show n < 2^w by omega) (show b < 2^w by omega)
  obtain ⟨eu,cu⟩ := Bit.add_spec (show n+1 < 2^w by omega) (show 6*(d*n) < 2^w by omega)
  obtain ⟨ev,cv⟩ := Bit.add_spec (show n+1+6*(d*n) < 2^w by omega)
    (show n+b < 2^w by omega)
  obtain ⟨ep,cp⟩ := Bit.add_spec (show n+1+6*(d*n)+(n+b) < 2^w by omega)
    (show 2 < 2^w by omega)
  have hm := Nat.le_self_pow (show 2 ≠ 0 by decide) (w+1)
  change (gateBlock w d n b).1 = (n+1+6*(d*n)+(n+b),n+1+6*(d*n)+(n+b)+2) ∧
    (gateBlock w d n b).2 ≤ opCost w
  simp only [gateBlock,ey,ez,es,et,eu,ev,ep,opCost,true_and]
  omega

def rowBlock (w L K s : ℕ) : ℕ × ℕ :=
  let y := Bit.mul w K s
  let u := Bit.div w L 4
  let t := Bit.le w y.1 u.1
  (if t.1 then y.1 else L, y.2+u.2+t.2+4*(w+1))

theorem rowBlock_spec (h : BootFits L d K M w) :
    (rowBlock w L K (scale (L*L) M)).1 = rows L K M ∧
    (rowBlock w L K (scale (L*L) M)).2 ≤ opCost w := by
  have hd := h.digit
  unfold bits at hd
  have hw := Nat.lt_two_pow_self (n := w)
  have hc := h.literal
  obtain ⟨ey,cy⟩ := Bit.mul_spec h.coefficient (show scale (L*L) M < 2^w by omega)
  obtain ⟨eu,cu⟩ := Bit.div_spec h.side (show 4 < 2^w by omega)
  obtain ⟨et,ct⟩ := Bit.le_spec h.proposed ((Nat.div_le_self _ 4).trans_lt h.side)
  have hm := Nat.le_self_pow (show 2 ≠ 0 by decide) (w+1)
  simp only [rowBlock,ey,eu,et,decide_eq_true_eq,rows,opCost,true_and]
  omega

def tossBlock (w b : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let lim := Bit.shl w 1 b
  let u := Bit.div w lim.1 2
  let p := Bit.add w b 1
  ((lim.1,u.1,p.1), lim.2+u.2+p.2)

theorem tossBlock_spec (h : BootFits L d K M w) :
    let b := bits (L*L) M
    (tossBlock w b).1 = (2^b,2^b/2,b+1) ∧ (tossBlock w b).2 ≤ opCost w := by
  intro b
  have hw := Nat.lt_two_pow_self (n := w)
  have hd : b+1 < w := h.digit
  have hc := h.literal
  obtain ⟨el,cl⟩ := Bit.shl_spec (show 1 < 2^w by omega) b
  rw [one_mul] at el
  obtain ⟨eu,cu⟩ := Bit.div_spec (Nat.pow_lt_pow_right (show 1 < (2:ℕ) by decide)
    (show b < w by omega)) (show 2 < 2^w by omega)
  obtain ⟨ep,cp⟩ := Bit.add_spec (show b < 2^w by omega) (show 1 < 2^w by omega)
  have hm := Nat.le_self_pow (show 2 ≠ 0 by decide) (w+1)
  simp only [tossBlock,el,eu,ep,opCost,true_and]
  omega

structure Header where
  n : ℕ
  b : ℕ
  r : ℕ
  gateRequest : ℕ
  noiseRequest : ℕ
  history : ℕ
  limit : ℕ
  fair : ℕ

def header (L d K M : ℕ) : Header :=
  let b := bits (L*L) M
  let r := gateBits L d M
  ⟨L*L,b,r,r+2,b+1,rows L K M,2^b,2^b/2⟩

def configure (L d K M : ℕ) : Header × ℕ :=
  let w := bootWidth L d K M
  let t := sizeBlock w L M
  let g := gateBlock w d t.1.1 t.1.2.2
  let r := rowBlock w L K t.1.2.1
  let a := tossBlock w t.1.2.2
  (⟨t.1.1,t.1.2.2,g.1.1,g.1.2,a.1.2.2,r.1,a.1.1,a.1.2.1⟩,
    16*opCost w+t.2+g.2+r.2+a.2)

theorem configure_spec (L d K M : ℕ) :
    (configure L d K M).1 = header L d K M ∧
      (configure L d K M).2 ≤ 20*opCost (bootWidth L d K M) := by
  have h := boot_fits L d K M
  obtain ⟨et,ct⟩ := sizeBlock_spec h
  obtain ⟨eg,cg⟩ := gateBlock_spec h
  obtain ⟨er,cr⟩ := rowBlock_spec h
  obtain ⟨ea,ca⟩ := tossBlock_spec h
  simp only [configure,et,eg,er,ea,header,true_and]
  omega

theorem configure_cost (L d K M A : ℕ) :
    (configure L d K M).2 ≤ setupBudget d K A (L*L) M := by
  apply (configure_spec L d K M).2.trans
  have h : opCost (bootWidth L d K M) ≤ opCost (setupWidth d K A (L*L) M) := by
    unfold opCost
    have := bootWidth_le L d K M A
    gcongr
  exact Nat.mul_le_mul (by decide : 20 ≤ 64) h

/-- Convert a signed scalar to the unsigned ticket interval. Removing
a sign and selecting zero or the magnitude costs one full word operation. -/
def threshold (w : ℕ) (x : ℤ) (lim : ℕ) : ℕ × ℕ :=
  let t := Bit.min w x.toNat lim
  (t.1,opCost w+t.2)

theorem threshold_spec {γ : ℝ} {a : Dyad} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (ha : Valid (bits (L*L) M+1) γ a) (hx : Encoded A a)
    (h : BootFits L d K M w) :
    let b := bits (L*L) M
    let t := threshold w (adapt A b a).1 (2^b)
    t.1 = clip b (adapt A b a).1 ∧ t.2 ≤ 2*opCost w := by
  intro b t
  have hd : b+1 < w := h.digit
  have hv : (adapt A b a).1.natAbs ≤ 2^(b+1) := by
    rw [(adapt_spec hx _).1]
    exact ha.threshold_size hγ hγ'
  have hp : (adapt A b a).1.toNat < 2^w :=
    lt_of_le_of_lt (by omega : (adapt A b a).1.toNat ≤ 2^(b+1))
      (Nat.pow_lt_pow_right (by decide) hd)
  obtain ⟨he,hc⟩ := Bit.min_spec hp
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show b < w by omega))
  refine ⟨he, ?_⟩
  have hh : 64*(w+1) ≤ opCost w :=
    Nat.mul_le_mul (by decide : 64 ≤ 16384) (Nat.le_self_pow (by decide) _)
  simp only [t,threshold,two_mul]
  exact Nat.add_le_add_left (hc.trans hh) _

end Paper.OracleInput
