import Paper.RouteLogBitsUniform
import Paper.RouteBudgetLabels
import Paper.EffectProgram

/-!
# Coupled five-label runs with actual gate and readout replies

The first Boolean array is obtained from the same uniform coordinates
as the true labels. An unchanged label vector specifies both which sites
are sampled and all overwrites. Thus agreement holds for every choice of
the second Boolean array, including discarded words.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
open Finset MeasureTheory Paper.Circuit Paper.CycleCircuit Paper.ReviewTensor
open Paper.DepthGeometry (Cyclic)
open Paper.ChannelsConcrete (QubitChannel gammaEff fillBias)
open Paper.OracleInput (bits gateBits rows rows_le)
open Paper.EffectSampler (Effects Supplied measurements gateData program)
open Paper.Heterogeneous (labelWeight)
open Paper.LabelWords (empirical decode runLabels runTable joint weight)
open Paper.RouteBudget (drawLabels drawLabels_cell drawLabels_law physical_label_coupling)

variable {σ : ℕ → Fin 4} {L d A m : ℕ} {U : Gates σ L d}
  {M : Site L → QubitChannel} {z : CyclePrecision.Raw σ L d} {a : Effects L} {ε : ℝ}

/-- Two Boolean blocks per site give the same full law as the program.
This includes the single-site branch in which the padded tape need not
be exhausted. -/
theorem program_bits (A K m : ℕ) (z : CyclePrecision.Raw σ L d) (a : Effects L) :
    let b := bits (L*L) (512*m)
    empirical (fun r : Tape L b => (program A K m z a (pack L b r)).1) =
      EffectSampler.law A K m z a :=
  fair_law (fun s => (program A K m z a s).1)

/-- The mismatch event includes failure of output agreement for even a
single downstream tape. Its probability is at most ε/16. No division
by 1-g or positive survival probability is needed. -/
theorem five_run [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (he : 0 < ε) (hm : 1 ≤ ε*m) (h : Supplied U M A m z a) (K : ℕ) :
    let b := bits (L*L) (512*m)
    let r := gateBits L d (512*m)
    let w := rows L K (512*m)
    let μ := independent (Site L)
    let p := fun i => labelWeight (EffectSampler.common M) (gammaEff (M i)) (fillBias (M i))
    let F := drawLabels p
    let t := (CycleEffectTable.machine b r (measurements A m a) (gateData A m z)).1
    let C := fun s : Blocks (Site L) b => decode t.2 (words _ b s)
    let H := fun labels v => runLabels (runTable t.1 w b) labels (words _ b v)
    let P := fun s v => (program A K m z a (pack L b (s,v))).1
    law μ F = joint p ∧
    law μ (fun u => C (digits b u)) = empirical C ∧
    empirical C = joint (weight b t.2) ∧
    μ.real {u | F u ≠ C (digits b u) ∨
      ∃ v, H (F u) v ≠ P (digits b u) v} ≤ ε/16 := by
  intro b r w μ p F t C H P
  have hs (i) := Heterogeneous.label_spec (EffectSampler.common_bounds M).1
    (EffectSampler.common_le M i) (Heterogeneous.channel_bounds (M i)).1.2
    (Heterogeneous.channel_bounds (M i)).2
  have hF : law μ F = joint p := drawLabels_law (fun i => (hs i).1) (fun i => (hs i).2.1)
  have hw : w ≤ L := rows_le _ _ _
  have hc := (CycleEffectTable.machine_complete hσ hL hd h.valid h.answers).2.1
  have ht : ∀ i, ∑ l, t.2 i l = 2^b :=
    (CycleEffectTable.machine_accurate hσ hL hd h.valid h.answers).2
  have hp (s v) : P s v = H (C s) v := by
    have hne : L ≠ 1 := by omega
    simp only [P,program,dif_neg hne,EffectSampler.assembly]
    exact EffectTableSampler.sample_eq hσ hL hd h.valid h.answers hw (pack L b (s,v))
  have hC : empirical C = joint (weight b t.2) :=
    (block_law (b := b) (decode t.2)).trans (LabelWords.decode_law _ ht)
  obtain ⟨hLaw,hE⟩ := shared_run F (drawLabels (weight b t.2)) C H P
    (fun _ hu => drawLabels_cell t.2 (prefix_cell b hu)) hp
  refine ⟨hF,hLaw,hC,?_⟩
  rw [hE]
  change μ.real {u | F u ≠ drawLabels (weight b
    (CycleEffectTable.machine b r (measurements A m a) (gateData A m z)).1.2) u} ≤ ε/16
  unfold b r
  rw [hc]
  exact (physical_label_coupling he hm h.valid).2

end Paper.RouteLogBits
