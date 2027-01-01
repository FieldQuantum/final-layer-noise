import Paper.EffectTable
import Paper.TensorCostQuery

/-!
# Word sizes of the cached measurement preprocessing

The indexed tables have separate ranges for site records, matrix records
and layer headers. The same data and address widths used by the retained
sampler suffice for this stage, including the signed intermediate products
in both the pivots and the gate arithmetic.
-/

set_option autoImplicit false
namespace Paper.EffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.TensorCost
open Paper.EffectPrecision (Code)
open Paper.FinitePrecision (Gates)
open Paper.OracleInput (Input Answers)

variable {L d b r : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates L d} {z : Input L d}

/-- The site range covers raw effect words, spectra, rotation and
five-label counts. The matrix range covers both input and output records. -/
def slots (L d : ℕ) : ℕ :=
  64*(L*L+1) + 160*(circuitEdges L d).length + 16*(d+1) + 256

theorem slots_le (L d D : ℕ) : slots L d ≤ cells D L d := by
  have h := GatePrecision.gate_count L d
  unfold slots cells
  refine le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 160 h) _) _) _) ?_
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem access_le (L d w : ℕ) :
    OracleInput.stageBudget L d + access d (L*L) ≤ wordBudget L d w := by
  have h : OracleInput.stageBudget L d + access d (L*L) ≤ 65536*(L+d+1)^6 := by
    unfold OracleInput.stageBudget access
    zify
    apply sub_nonneg.mp
    ring_nf
    positivity
  apply h.trans
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  gcongr <;> omega

/-- Arbitrary subarrays of the allocated range have valid addresses.
The bound permits fresh temporary addresses at every indexed step. -/
theorem slots_fit (L d r b : ℕ) :
    slots L d + 64*(OracleInput.stageBudget L d + access d (L*L)) < 2^digitsIn L d r b := by
  apply lt_of_le_of_lt _ (cells_bits L d 0 r b)
  exact Nat.add_le_add (slots_le _ _ _) (Nat.mul_le_mul_left _ (access_le _ _ _))

theorem slot_address {base i j stride n : ℕ} (hi : i < n) (hj : j < stride)
    (hs : base + n*stride ≤ slots L d) (r b : ℕ) :
    base + i*stride + j < 2^digitsIn L d r b := by
  have ha := (address_bound hi hj hs).2
  have hw := slots_fit L d r b
  omega

/-- Extra headroom for restoring division and root digits. The double
pivot width also covers the unscaled radicand and label product. -/
theorem widths (L d r b : ℕ) :
    2*(2*PivotApprox.width (b+3) (r+10)+2)+5 < width L d r b ∧
    2*(3*r+42)+5 < width L d r b ∧
    2*(2*LabelCounts.width b)+5 < width L d r b := by
  have hm : 128*(r+b+1) ≤ width L d r b := by
    unfold width
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  unfold PivotApprox.width LabelCounts.width
  omega

/-- Sizes of the stored quantities, before and after assembly.
The precision parameters in these bounds are the ones supplied to
the charged digit algorithms. -/
structure Fits (b r : ℕ) (H : Site L → Code) (z : Input L d) : Prop where
  words : ∀ i, (H i).a.natAbs < 2^(b+2) ∧ (H i).b.natAbs < 2^(b+2) ∧
    (H i).x.natAbs < 2^(b+2) ∧ (H i).y.natAbs < 2^(b+2)
  radicand : ∀ i, (EffectMachine.radBits b (H i)).1 < 2^(2*(b+3)+2)
  spectra : LabelCounts.Ready b (upper (cache b r H)) (lower (cache b r H))
  rotations : ∀ i a c,
    let t := rotation (cache b r H) i a c
    max t.1.natAbs t.2.natAbs ≤ 2^(r+10+2)
  input : ∀ k a c, max (z k a c).1.natAbs (z k a c).2.natAbs ≤ 2^(r+10+2)
  counts : ∀ i t, (machine b r H z).1.2 i t ≤ 2^b
  output : TableBounds (machine b r H z).1.1 d r

theorem machine_fits (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) : Fits b r H z := by
  obtain ⟨hu,hl,hr,_⟩ := cache_spec r hH
  obtain ⟨hg,hc⟩ := machine_accurate hL hd hH hz
  refine ⟨fun i => (hH i).width, ?_,?_,?_,fun k => (hz k).size,?_,table_bounds hg⟩
  · intro i
    obtain ⟨ha,hb,hx,hy⟩ := (hH i).width
    obtain ⟨he,hs,_⟩ := EffectMachine.radBits_spec ha hb hx hy
    exact he.trans_lt hs
  · rw [hu,hl]
    exact LabelCounts.ready_of_spectrum M (fun i => (H i).low_le_high)
      (fun i => (hH i).spectrum.1) (fun i => (hH i).spectrum.2)
  · rw [hr]
    exact fun i => ((H i).rotation_close (r+10)).size
  · intro i t
    exact (single_le_sum (f := (machine b r H z).1.2 i) (fun _ _ => Nat.zero_le _)
      (mem_univ t)).trans_eq (hc i)

end Paper.EffectTable
