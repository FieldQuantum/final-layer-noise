import Paper.EffectTableCache
import Paper.LabelCountsTable
import Paper.TensorCostBudget

/-!
# Preprocessing the integer input to the five-label sampler

The same cached qubit data serve the computation of replacement counts
and the changes of basis. The gate stream is rotated, rounded and grouped
into physical matching layers. Everything in the algorithm is a function
of the finite input words. The exact gates and effects occur only in its
specification.
-/

set_option autoImplicit false
namespace Paper.EffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.HaarMeasure
open Paper.EffectPrecision (Code)
open Paper.FinitePrecision (Gates)
open Paper.OracleInput (Input Answers Accurate)
open Paper.ReadoutSeeds (Table)
open Paper.LabelWords (Label)
open Paper.TensorCost (width opCost)

variable {L d b r : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates L d} {z : Input L d}

/-- In addition to digit arithmetic, charge indexed reads, writes and
loop control at the full RAM rate. This allows a full layout traversal
for each of the sixteen entries of every occurrence. -/
def access (d n : ℕ) : ℕ := 4096*(d+1)*(n+1)*(d*n+1)

/-- A bound expressed in the number of sites. Replacing side lengths by
site counts in the last two terms removes square roots from this formula. -/
def budget (d b r n : ℕ) : ℕ :=
  n*(1048576*(b+(r+10)+20)^2) + (n+1)*(32768*(b+5)^2) +
    RotationTable.bitBudget r n (d*n) +
    (OracleInput.stageBudget n d + access d n) * opCost (width n d r b)

/-- The computation can be shared across all seeds. The returned pair
is ready for the retained sweep and its overwrite pass. -/
def machine (b r : ℕ) (H : Site L → Code) (z : Input L d) :
    (Table L × (Site L → Label → ℕ)) × ℕ :=
  let v := cache b r H
  let p := LabelCounts.binaryTable b (upper v) (lower v)
  let y := matrices r (rotation v) z
  let t := OracleInput.stage (gateInput y)
  ((t.1,p.1),charge v + p.2 + gateCharge y +
    (t.2 + access d (L*L))*opCost (width L d r b))

private theorem cost_bound {vc pc yc : ℕ}
    (hv : vc ≤ L*L*(1048576*(b+(r+10)+20)^2))
    (hp : pc ≤ (L*L+1)*(32768*(b+5)^2))
    (hy : yc ≤ RotationTable.bitBudget r L (d*(L*L))) (x : Input L d) :
    vc + pc + yc + ((OracleInput.stage x).2 + access d (L*L))*opCost (width L d r b)
      ≤ budget d b r (L*L) := by
  have hn : L ≤ L*L := by nlinarith
  have hy' : yc ≤ RotationTable.bitBudget r (L*L) (d*(L*L)) := by
    apply hy.trans
    unfold RotationTable.bitBudget
    gcongr
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hv hp) hy') ?_
  have hs := OracleInput.stage_cost x
  apply Nat.mul_le_mul
  · apply Nat.add_le_add_right
    apply hs.trans
    unfold OracleInput.stageBudget
    gcongr
  · unfold opCost width
    gcongr

/-- The charged computation realizes both ideal integer tables exactly.
No restrictions on eigengaps or the signs of rounded eigenvalues are used. -/
theorem machine_spec [Nonempty (Site L)] (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    (machine b r H z).1.1 =
      OracleInput.build (RotationTable.prepare r (circuitEdges_touching_nonempty hL hd)
        (fun i => (H i).rotation (r+10)) z) ∧
    (machine b r H z).1.2 =
      LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low) ∧
    (machine b r H z).2 ≤ budget d b r (L*L) := by
  obtain ⟨hu,hl,hw,hv⟩ := cache_spec r hH
  obtain ⟨he,hc⟩ := LabelCounts.physical_table M b (fun i => (H i).high)
    (fun i => (H i).low) (fun i => (H i).low_le_high)
    (fun i => (hH i).spectrum.1) (fun i => (hH i).spectrum.2)
  obtain ⟨ht,hy⟩ := matrices_spec hL hd H hz
  simp only [machine,hu,hl,hw]
  exact ⟨(OracleInput.stage_eq _).trans (congrArg OracleInput.build ht),
    he,cost_bound hv hc hy _⟩

theorem machine_accurate (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    Accurate (fun k => absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
      (fun i => (H i).basis) k * U k) r (machine b r H z).1.1 ∧
    ∀ i, ∑ t, (machine b r H z).1.2 i t = 2^b := by
  letI : Nonempty (Site L) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  obtain ⟨hg,hc,_⟩ := machine_spec hL hd hH hz
  rw [hg,hc]
  exact ⟨RotationTable.build_accurate hL hd hz (fun i => (H i).rotation_close (r+10)),
    LabelCounts.counts_sum _ _ _ (fun i => (H i).low_le_high)⟩

theorem machine_cost (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    (machine b r H z).2 ≤ budget d b r (L*L) := by
  letI : Nonempty (Site L) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  exact (machine_spec hL hd hH hz).2.2

end Paper.EffectTable
