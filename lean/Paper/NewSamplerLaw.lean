import Paper.NewSampler
import Paper.ReviewTensorChoices

/-!
# Measurability and the finite mask used by the arXiv sampler

The first seed array produces a mask by binary comparisons. Its law need
not equal the ideal mask law when γ has no exact finite representation.
The expected number of replacements changes by at most ε/16. All claims
about the code refer to the same output projection of OperationalCost.run.
-/

set_option autoImplicit false
namespace Paper.NewSampler
open Real Finset MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput Paper.ReadoutSeeds
open Paper.SpecialUnitary (embed)
open Paper.TensorCost (bitMask bitMask_eq digitsIn)
variable {σ : ℕ → Fin 4} {L d T j K M : ℕ} {γ ε : ℝ}

/-- Measurability holds for each fixed tape. Reply padding and response
times are not part of the law and need not be measurable. -/
theorem draw_measurable (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {o : Ensemble σ L d → Service σ L d} (ho : Service.Regular o)
    (hs : ∀ X, (o X).Model (embed X) γ T j) (K M : ℕ) (s : Tape L M) :
    Measurable (fun X => (OperationalCost.run (o X) K M none s).1) := by
  let f : Raw σ L d × Dyad → (Site L → Bool) :=
    fun p => (program (allowance d T j (L*L) M) K M p.1 p.2 s).1
  have hX : (fun X => (OperationalCost.run (o X) K M none s).1) =
      fun X => f ((o X).transcript M, (o X).scalar M) := by
    funext X
    rw [(OperationalCost.run_simulates (o X) K M s).1]
    change ((o X).invoke K M s).1 = _
    rw [(hs X).invoke_eq h₀ h₁]
  rw [hX]
  exact (measurable_of_countable f).comp
    ((ho.transcript M).prodMk (ho.rates (bits (L*L) M+1)))

/-- The comparison used on the mask half of a tape. -/
def sampledMask (o : Service σ L d) (K M : ℕ) (r : Words L (bits (L*L) M)) :=
  bitMask (digitsIn L d (gateBits L d M) (bits (L*L) M)) (o.control K M).2.1 r

/-- Explicitly match the mask entering the direct sweep, including the
transport from the computed header to the compile-time tape type. -/
theorem run_mask (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    let u := o.control K M
    let q := u.1
    bitMask (digitsIn L d q.r q.b) u.2.1 (OperationalCost.asTape q (o.header_eq K M) s).1 =
      sampledMask o K M s.1 := by
  have h (q : Header) (hq : q = header L d K M) :
      bitMask (digitsIn L d q.r q.b) (o.control K M).2.1
        (OperationalCost.asTape q hq s).1 = sampledMask o K M s.1 := by
    subst q
    rfl
  exact h _ (o.header_eq K M)

/-- The actual program skips exactly the sites selected by the first
random-word array. The second array drives the sweep and the fill. -/
theorem run_split (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    let q := header L d K M
    let W := digitsIn L d q.r q.b
    let S := sampledMask o K M s.1
    let tab := (OperationalCost.load o q.r q.gateRequest).1.1
    let v := OperationalCost.sweep W tab (univ \ S) q.history (fun i => s.2 i.val)
    (OperationalCost.run o K M none s).1 =
      lookup (TensorCost.bitFinish W S q.fair s.2 v.1) := by
  have h (q : Header) (hq : q = header L d K M) :
      (OperationalCost.core o q q.history (o.control K M).2.1
        (OperationalCost.asTape q hq s)).1 =
      let q' := header L d K M
      let W := digitsIn L d q'.r q'.b
      let S := sampledMask o K M s.1
      let tab := (OperationalCost.load o q'.r q'.gateRequest).1.1
      let v := OperationalCost.sweep W tab (univ \ S) q'.history (fun i => s.2 i.val)
      lookup (TensorCost.bitFinish W S q'.fair s.2 v.1) := by
    subst q
    rfl
  exact h _ (o.header_eq K M)

/-- For each circuit separately, compare the finite mask count with
the count under the independent ideal mask. -/
theorem rounded_mean (hL : 1 ≤ L) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (he : 0 < ε) (hm : 1 ≤ ε * M) {U : Gates σ L d} {o : Service σ L d}
    (hs : o.Model U γ T j) (K : ℕ) :
    |(↑(L*L) : ℝ) * γ -
      ∑ S : Finset (Site L), LabelWords.empirical (sampledMask o K M) S * (S.card : ℝ)|
      ≤ ε / 16 := by
  let b := bits (L*L) M
  let g := (o.control K M).2.1
  have hticket : g = clip b (quantize b (o.scalar M)) :=
    (hs.ticket h₀ h₁ K M).trans (hs.supplied M).ticket_eq
  have hg : g ≤ 2^b := hticket.trans_le (clip_le _ _)
  have hw : b < digitsIn L d (gateBits L d M) b := by unfold digitsIn; omega
  have heq : sampledMask o K M = fun r : Words L b => mask g r :=
    funext (fun r => bitMask_eq r hg hw)
  have law (S : Finset (Site L)) :
      LabelWords.empirical (sampledMask o K M) S = maskWeight (g / (2:ℝ)^b) S := by
    rw [heq]
    exact mask_law hg S
  have hn : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have hr : |γ - g/(2:ℝ)^b| ≤ ε / (16 * ↑(L*L)) := by
    rw [hticket]
    exact (clip_error h₀ h₁ (hs.supplied M).noise.quantized).trans
      (ReviewTensor.grid_error (Nat.mul_pos hL hL) he hm)
  simp_rw [law]
  rw [mask_mean, show Fintype.card (Site L) = L*L by simp [Site],
    ← mul_sub, abs_mul, abs_of_pos hn]
  apply (mul_le_mul_of_nonneg_left hr hn.le).trans
  exact le_of_eq (by field_simp; ring)

end Paper.NewSampler
