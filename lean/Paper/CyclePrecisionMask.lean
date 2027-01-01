import Paper.CyclePrecisionKeptService

/-!
# Bit computation of the fixed-size loss request

The public reciprocal input M and fixed exponent J give base accuracy
parameter M n^J. This covers both mean accuracy (J = 0) and fixed
confidence exponents (M = 1). A binary counter for the mask and a
complement pass are charged even when its cardinality is supplied.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset FinalLayer Paper.Circuit Paper.TensorCost Paper.OracleInput Paper.CycleColumns
variable {L k M J w n : ℕ}

def fixedRequest (n k M J : ℕ) := increased n k (M*n^J)

def maskWidth (L M J : ℕ) := (L+L+1)*(J+2)+(frame M).1+16

theorem frame_cost_mask (L M J : ℕ) : (frame M).2 ≤ opCost (maskWidth L M J) := by
  apply (frame_spec M).2.trans
  simp only [opCost,maskWidth,(frame_spec _).1]
  gcongr
  · decide
  · omega

structure MaskFits (L k M J w : ℕ) : Prop where
  side : L < 2^w
  base : M < 2^w
  size : L*L+1 < 2^w
  count : k+k+1 < 2^w
  powers : ∀ m ≤ J, (L*L)^m < 2^w
  scaled : M*(L*L)^J < 2^w
  request : fixedRequest (L*L) k M J < 2^w

private theorem sites_bound (L : ℕ) : L*L < 2^(L+L) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self

private theorem lift_power {m : ℕ} (h : m ≤ J) :
    (L*L)^m ≤ 2^((L+L)*J) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (sites_bound L).le m).trans
    (Nat.pow_le_pow_right (by positivity) h)

theorem maskFits (hk : k ≤ L*L) (M J : ℕ) : MaskFits L k M J (maskWidth L M J) := by
  let w := maskWidth L M J
  have hw : w = (L+L)*J + 4*L + J + M.log2 + 18 := by
    simp only [w,maskWidth,(frame_spec _).1]
    ring
  have hW := Nat.lt_two_pow_self (n := w)
  have hn := sites_bound L
  have hpow : M*(L*L)^J < 2^(M.log2+1+(L+L)*J) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left M (lift_power (L := L) (le_refl J))).trans_lt
      (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity))
  change MaskFits L k M J w
  refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact lt_of_le_of_lt (show L*L+1 ≤ 2^(L+L) from hn)
      (Nat.pow_lt_pow_right (by decide) (by omega))
  · apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide)
      (show L+L+1 < w by omega))
    rw [pow_succ]
    omega
  · exact fun m hm => (lift_power hm).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  · exact hpow.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · apply (increased_le (L*L) k (M*(L*L)^J)).trans_lt
    have ht : L*L+1 ≤ 2^(L+L) := hn
    apply (Nat.mul_le_mul hpow.le ht).trans_lt
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Compute M n^J times the conditioning factor. The integer exponent J
is fixed before seeing the mask or the data. -/
def maskHeader (L k M J : ℕ) : ℕ × ℕ :=
  let w := maskWidth L M J
  let n := Bit.mul w L L
  let p := bitPower w n.1 J
  let base := Bit.mul w M p.1
  let a := Bit.add w n.1 1
  let b := Bit.add w k k
  let c := Bit.add w b.1 1
  let x := Bit.min w a.1 c.1
  let r := Bit.mul w base.1 x.1
  (r.1, n.2+p.2+base.2+a.2+b.2+c.2+x.2+r.2+16*opCost w)

theorem maskHeader_spec (hk : k ≤ L*L) (M J : ℕ) :
    (maskHeader L k M J).1 = fixedRequest (L*L) k M J ∧
    (maskHeader L k M J).2 ≤ (J+20)*opCost (maskWidth L M J) := by
  have h := maskFits hk M J
  have hs := h.size
  have ht := h.count
  have hn : L*L < 2^(maskWidth L M J) := by omega
  have h1 : 1 < 2^(maskWidth L M J) := by omega
  have hb : k < 2^(maskWidth L M J) := by omega
  obtain ⟨en,cn⟩ := Bit.mul_spec h.side h.side
  obtain ⟨ep,cp⟩ := bitPower_spec hn h.powers
  obtain ⟨em,cm⟩ := Bit.mul_spec h.base (h.powers J le_rfl)
  obtain ⟨ea,ca⟩ := Bit.add_spec hn h1
  obtain ⟨eb,cb⟩ := Bit.add_spec hb hb
  obtain ⟨ec,cc⟩ := Bit.add_spec (show k+k < 2^(maskWidth L M J) by omega) h1
  obtain ⟨ex,cx⟩ := Bit.min_spec hs ht
  obtain ⟨er,cr⟩ := Bit.mul_spec h.scaled
    (show Nat.min (L*L+1) (k+k+1) < 2^(maskWidth L M J) from lt_of_le_of_lt (Nat.min_le_left (L*L+1) (k+k+1)) hs)
  simp only [maskHeader,en,ep,em,ea,eb,ec,ex,er,fixedRequest,increased,two_mul,true_and]
  rw [Nat.add_mul J 20]
  have hp := Nat.le_self_pow (show 2 ≠ 0 by decide) (maskWidth L M J+1)
  unfold opCost at *
  omega

/-- Public preprocessing includes one complete complement pass, with
room for comparisons even for an unsorted list of erased indices. -/
def maskTime (L k M J : ℕ) :=
  (maskHeader L k M J).2 + maskCost L * opCost (maskWidth L M J)

def maskBudget (J n M : ℕ) := (J+20+64*(n+1)^2)*opCost (maskWidth n M J)

theorem maskTime_le (hk : k ≤ L*L) (M J : ℕ) :
    maskTime L k M J ≤ maskBudget J (L*L) M := by
  have hL : L ≤ L*L := by nlinarith
  unfold maskTime maskBudget
  apply (Nat.add_le_add_right (maskHeader_spec hk M J).2 _).trans
  rw [← Nat.add_mul]
  unfold maskCost opCost maskWidth
  gcongr

theorem maskBudget_polynomial (J : ℕ) : PolynomialIn (maskBudget J) := by
  have hm : PolynomialIn (fun _ M => (frame M).1) :=
    PolynomialIn.accuracy.mono fun _ M => (frame_spec M).1.le.trans (Nat.log2_le_self M)
  open PolynomialIn in
  have hw : PolynomialIn (fun n M => maskWidth n M J) :=
    ((((sites.add sites).add (const 1)).mul (const (J+2))).add hm).add (const 16)
  open PolynomialIn in
  exact ((const (J+20)).add ((const 64).mul ((sites.add (const 1)).pow 2))).mul
    ((const 16384).mul ((hw.add (const 1)).pow 2))

/-- Composition with the access model, uniform in the number of losses. -/
theorem mask_polynomial (d K T j J : ℕ) :
    ∃ B q : ℕ, ∀ (L k M : ℕ), k ≤ L*L →
      let n := L*L
      let m := fixedRequest n k M J
      maskTime L k M J + totalBudget d K (allowance d T j n m) n m ≤
        B*(n+M+1)^q := by
  obtain ⟨b,e,h⟩ := service_polynomial d K T j
  open PolynomialIn in
  have hp : PolynomialIn (fun n M => b*(n+M*n^J*(n+1)+1)^e) :=
    (const b).mul (((sites.add ((accuracy.mul (sites.pow J)).mul
      (sites.add (const 1)))).add (const 1)).pow e)
  obtain ⟨B,q,hq⟩ := (maskBudget_polynomial J).add hp
  refine ⟨B,q,?_⟩
  intro L k M hk n m
  have hm : m ≤ M*n^J*(n+1) := increased_le n k (M*n^J)
  apply le_trans _ (hq n M)
  exact Nat.add_le_add (maskTime_le hk M J)
    ((h n m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left hm _) _) e)))

end Paper.CyclePrecision
