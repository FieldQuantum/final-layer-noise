import Paper.RotationTableCycleCache

/-!
# Charged five-label preprocessing for a cyclic matching schedule

The label counts and the matrix entries use the same stored site data.
The budget is unchanged because a matching always has at most `L*L`
occurrences and all four matchings are available in a complete period.
-/

set_option autoImplicit false
namespace Paper.CycleEffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.HaarMeasure
open Paper.EffectPrecision (Code)
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.ReadoutSeeds (Table)
open Paper.LabelWords (Label)
open Paper.TensorCost (width opCost)
open Paper.EffectTable (access budget cache upper lower rotation charge cache_spec)

variable {σ : ℕ → Fin 4} {L d b r : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates σ L d} {z : Input σ L d}

/-- The computation can be shared across all seeds. The returned pair
is ready for the retained sweep and its overwrite pass. -/
def machine (b r : ℕ) (H : Site L → Code) (z : Input σ L d) :
    (Table L × (Site L → Label → ℕ)) × ℕ :=
  let v := cache b r H
  let p := LabelCounts.binaryTable b (upper v) (lower v)
  let y := matrices r (rotation v) z
  let t := stage (gateInput y)
  ((t.1,p.1),charge v + p.2 + gateCharge y +
    (t.2 + access d (L*L))*opCost (width L d r b))

private theorem cost_bound {vc pc yc : ℕ}
    (hv : vc ≤ L*L*(1048576*(b+(r+10)+20)^2))
    (hp : pc ≤ (L*L+1)*(32768*(b+5)^2))
    (hy : yc ≤ RotationTable.bitBudget r L (d*(L*L))) (x : Input σ L d) :
    vc + pc + yc + ((stage x).2 + access d (L*L))*opCost (width L d r b)
      ≤ budget d b r (L*L) := by
  have hn : L ≤ L*L := by nlinarith
  have hy' : yc ≤ RotationTable.bitBudget r (L*L) (d*(L*L)) := by
    apply hy.trans
    unfold RotationTable.bitBudget
    gcongr
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hv hp) hy') ?_
  have hs := stage_cost x
  apply Nat.mul_le_mul
  · apply Nat.add_le_add_right
    apply hs.trans
    unfold OracleInput.stageBudget
    gcongr
  · unfold opCost width
    gcongr

/-- The charged computation realizes both ideal integer tables exactly.
No restrictions on eigengaps or the signs of rounded eigenvalues are used. -/
theorem machine_spec [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    (machine b r H z).1.1 =
      build (prepare r (edges_touching_nonempty hσ hL hd)
        (fun i => (H i).rotation (r+10)) z) ∧
    (machine b r H z).1.2 =
      LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low) ∧
    (machine b r H z).2 ≤ budget d b r (L*L) := by
  obtain ⟨hu,hl,hw,hv⟩ := cache_spec r hH
  obtain ⟨he,hc⟩ := LabelCounts.physical_table M b (fun i => (H i).high)
    (fun i => (H i).low) (fun i => (H i).low_le_high)
    (fun i => (hH i).spectrum.1) (fun i => (hH i).spectrum.2)
  obtain ⟨ht,hy⟩ := matrices_spec hσ hL hd H hz
  simp only [machine,hu,hl,hw]
  exact ⟨(stage_eq _).trans (congrArg build ht),
    he,cost_bound hv hc hy _⟩

theorem machine_accurate (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    Accurate (fun k => absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
      (fun i => (H i).basis) k * U k) r (machine b r H z).1.1 ∧
    ∀ i, ∑ t, (machine b r H z).1.2 i t = 2^b := by
  letI : Nonempty (Site L) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  obtain ⟨hg,hc,_⟩ := machine_spec hσ hL hd hH hz
  rw [hg,hc]
  exact ⟨build_accurate (answers (edges_touching_nonempty hσ hL hd) hz
    (fun i => (H i).rotation_close (r+10))),
    LabelCounts.counts_sum _ _ _ (fun i => (H i).low_le_high)⟩

theorem machine_cost (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) :
    (machine b r H z).2 ≤ budget d b r (L*L) := by
  letI : Nonempty (Site L) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  exact (machine_spec hσ hL hd hH hz).2.2

end Paper.CycleEffectTable
