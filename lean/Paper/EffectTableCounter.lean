import Paper.EffectTableSampler
import Paper.RotationTableCycleWidth
import Paper.TensorCostCertificate

/-!
# A joint counter and storage bound for the product-effect sampler

The table construction and the full random tape are included. Even if
the binary cost annotation is stored throughout the computation, it fits
in the same scratch width as the retained sampler. The bound applies to
all input precisions and window lengths up to the grid side.
-/

set_option autoImplicit false
namespace Paper.EffectTableSampler
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.TensorCost
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.ReadoutSeeds (Seed)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectPrecision (Code)

private def factor (d n : ℕ) :=
  n*1048576 + (n+1)*32768 + d*n*16*(170*4096 + 2*((32*n+9)*(d*n)+1)) + 2*n

private theorem factor_le (L d : ℕ) : factor d (L*L) ≤ 2^30*(L+d+1)^8 := by
  unfold factor
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem active_le (L d : ℕ) :
    OracleInput.stageBudget (L*L) d + EffectTable.access d (L*L) ≤
      65536*(L+d+1)^6 := by
  unfold OracleInput.stageBudget EffectTable.access
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem expanded_width (L d r b : ℕ) :
    width (L*L) d r b + 1 ≤ (L+d+1)^2 * (width L d r b + 1) := by
  unfold width
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem stage_le (L d r b : ℕ) :
    (OracleInput.stageBudget (L*L) d + EffectTable.access d (L*L)) *
        opCost (width (L*L) d r b) ≤
      2^30*(L+d+1)^16*(width L d r b+1)^2 := by
  apply (Nat.mul_le_mul (active_le L d)
    (Nat.mul_le_mul_left 16384 (Nat.pow_le_pow_left (expanded_width L d r b) 2))).trans
  rw [mul_pow, ← pow_mul]
  generalize (L+d+1) = n
  generalize (width L d r b + 1) = s
  by_cases hn : n = 0
  · simp [hn]
  have ht := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (show 10 ≤ 16 by decide)
  calc
    _ = 2^30*n^10*s^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)

private theorem arithmetic_le (L d r b n : ℕ) :
    n*(1048576*(b+(r+10)+20)^2) + (n+1)*(32768*(b+5)^2) +
        RotationTable.bitBudget r n (d*n) + 2*n*b ≤
      factor d n * (width L d r b+1)^2 := by
  let W := width L d r b
  have hm : 128*(r+b+1) ≤ W := by
    unfold W width
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have h1 : 1 ≤ (W+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : b ≤ (W+1)^2 :=
    le_trans (by omega : b ≤ W+1) (Nat.le_self_pow (by decide) _)
  unfold factor RotationTable.bitBudget RotationTable.unitCost
  rw [add_mul _ _ ((width L d r b+1)^2),add_mul _ _ ((width L d r b+1)^2),
    add_mul _ _ ((width L d r b+1)^2),mul_assoc n 1048576,mul_assoc (n+1) 32768,
    mul_assoc (d*n*16),add_mul _ _ ((width L d r b+1)^2),mul_assoc 170 4096]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) (Nat.mul_le_mul_left _ h2)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by change _ ≤ W+1; omega) _))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by change _ ≤ W+1; omega) _))
  · apply Nat.mul_le_mul_left
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by change _ ≤ W+1; omega) _))) (Nat.le_mul_of_pos_right _ h1)


/-- The single-table setup and full random tape fit one copy of the
existing sampling budget at any strip dimension. -/
theorem preprocessing_le (D L d r b : ℕ) :
    EffectTable.budget d b r (L*L) + 2*(L*L)*b ≤ sampleBudget D L d r b := by
  have hf := (factor_le L d).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (show 8 ≤ 16 by decide)))
  have ha := (arithmetic_le L d r b (L*L)).trans (Nat.mul_le_mul_right _ hf)
  have hs := stage_le L d r b
  unfold EffectTable.budget
  rw [add_right_comm]
  apply (Nat.add_le_add ha hs).trans
  let N := (L+d+1)^16
  let W := (width L d r b+1)^2
  have hw : 0 < (D+1)^2 := Nat.pow_pos (Nat.succ_pos D)
  have hc : (2:ℕ)*2^30 ≤ 2^40 := by decide
  have hp := (Nat.mul_le_mul_right N hc).trans (Nat.le_mul_of_pos_right (2^40*N) hw)
  calc
    _ = (2*2^30)*N*W := by rw [← two_mul,← mul_assoc,← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right W hp

variable {σ : ℕ → Fin 4} {L d b r w : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates σ L d} {z : Input σ L d}

theorem sample_total_cost (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) (hw : w ≤ L)
    (seed : Seed L b) :
    (sample r w H z seed).2 ≤ 4 * sampleBudget (stripDim L d w) L d r b := by
  apply (sample_cost hσ hL hd hH hz hw seed).trans
  have ha := preprocessing_le (stripDim L d w) L d r b
  have hb := labels_overhead L d w r b
  unfold LabelWords.budget
  omega

/-- A single combined storage certificate, including all subsets of the
label intervals and all possible branch histories of the sampler. -/
theorem sample_certificate (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) (hw : w ≤ L) :
    let p := (CycleEffectTable.machine b r H z).1
    CycleEffectTable.Fits b r H z ∧ SamplerFits p.1 d r w b ∧
    (∀ i (S : Finset LabelWords.Label), ∑ t ∈ S, p.2 i t < 2^digitsIn L d r b) ∧
    ∀ seed : Seed L b, (sample r w H z seed).1 = LabelWords.simulate p.1 w p.2 seed ∧
      (sample r w H z seed).2 ≤ 4 * sampleBudget (stripDim L d w) L d r b ∧
      (sample r w H z seed).2 < 2^width L d r b := by
  intro p
  have ht := CycleEffectTable.machine_fits hσ hL hd hH hz
  have hs := sampler_fits ht.output hw b
  have hc := (CycleEffectTable.machine_accurate hσ hL hd hH hz).2
  refine ⟨ht,hs,?_,?_⟩
  · intro i S
    exact ((sum_le_sum_of_subset (subset_univ S)).trans_eq (hc i)).trans_lt hs.threshold
  · intro seed
    have hy := sample_total_cost hσ hL hd hH hz hw seed
    exact ⟨sample_eq hσ hL hd hH hz hw seed,hy,
      hy.trans_lt ((Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)).trans_lt
        (sampleBudget_bits L d w r b))⟩

end Paper.EffectTableSampler
