import Paper.EmpiricalWindow
import Paper.CycleCircuitDeterminant
import Paper.ReviewS8squareShift

/-!
# Conditional dependence of a retained bit and the distant past

For a full retained prefix H and its window B, the comparison law is
P(H) P(i | B). Both factors use the original distribution. Its distance
from P(H,i) is exactly the true-history prediction error of SM S2.
This also bounds the absolute conditional covariance with any individual
old bit, averaged over window records.
-/

set_option autoImplicit false
namespace Paper.RouteConditional
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.BandChain
open Paper.Empirical (bitError bit_error_eq older_losses bitCov bit_covariance)
open Paper.CycleCircuit.Reveal (averageCov averageCov_eq_spin)
noncomputable section

section Product

variable {V : Type} [Fintype V] [DecidableEq V]
variable {p : (V → Bool) → ℝ} {H B : Finset V} {i : V}

/-- The true history is retained and the target is redrawn from its
conditional law given B. The domain records the entire history and i. -/
def conditionalProduct (p : (V → Bool) → ℝ) (H B : Finset V) (i : V)
    (z : ↥(insert i H) → Bool) : ℝ :=
  let x := pad (insert i H) z
  marginalOn p H x * condBitOn p B i x (x i)

/-- The product law written without dividing by a window probability. -/
theorem product_identity (hp : ∀ x, 0 ≤ p x) (H B : Finset V) (i : V)
    (z : ↥(insert i H) → Bool) :
    let x := pad (insert i H) z
    marginalOn p B x * conditionalProduct p H B i z =
      marginalOn p H x * marginalOn p (insert i B) x := by
  intro x
  change marginalOn p B x * (marginalOn p H x * condBitOn p B i x (x i)) = _
  rw [mul_left_comm, marginalOn_mul_condBitOn hp]

/-- The comparison preserves the marginal of the complete history. -/
theorem product_history (p : (V → Bool) → ℝ) (hb : B ⊆ H) (hi : i ∉ H)
    {f : (V → Bool) → ℝ} (hf : Reads H f) :
    (∑ z, conditionalProduct p H B i z * f (pad (insert i H) z)) = ∑ x, p x * f x := by
  change records (insert i H) (fun x => marginalOn p H x * condBitOn p B i x (x i) * f x) = _
  rw [records_insert hi, ← records_marginal p H hf]
  apply congrArg (records H)
  funext x
  have he (b : Bool) := reads_update hi x b
  have hb' (b : Bool) : agreeOn B x (Function.update x i b) :=
    fun v hv => he b v (hb hv)
  simp_rw [Function.update_self, fun b => (marginalOn_congr (p := p) (he b)).symm,
    fun b => (condBitOn_congr (p := p) (i := i) (hb' b) b).symm,
    fun b => (hf (he b)).symm, ← sum_mul, ← mul_sum]
  rw [condBitOn_sum, mul_one]

/-- The comparison also preserves the true joint law on B and i. -/
theorem product_window (hp : ∀ x, 0 ≤ p x) (hb : B ⊆ H) (hi : i ∉ H)
    {f : (V → Bool) → ℝ} (hf : Reads (insert i B) f) :
    (∑ z, conditionalProduct p H B i z * f (pad (insert i H) z)) = ∑ x, p x * f x := by
  change records (insert i H) (fun x => marginalOn p H x * condBitOn p B i x (x i) * f x) = _
  have hu (A : Finset V) : A ∪ {i} = insert i A := by ext; simp [or_comm]
  have hr : Reads (B ∪ {i}) (fun x => condBitOn p B i x (x i)) := by
    rw [hu]
    intro x y h
    have hB : agreeOn B x y := fun v hv => h v (mem_insert_of_mem hv)
    exact (condBitOn_congr hB _).trans (congrArg _ (h i (mem_insert_self _ _)).symm)
  rw [← hu H]
  refine records_conditional (p := p) hb (disjoint_singleton_right.mpr hi)
    hr (by rw [hu]; exact hf) ?_
  intro x
  rw [hu]
  exact marginalOn_mul_condBitOn hp B i x

theorem product_law (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hb : B ⊆ H) (hi : i ∉ H) :
    (∀ z, 0 ≤ conditionalProduct p H B i z) ∧ ∑ z, conditionalProduct p H B i z = 1 := by
  refine ⟨fun z => mul_nonneg (marginalOn_nonneg hp _ _) (condBitOn_nonneg hp _ _ _ _),?_⟩
  simpa only [mul_one,hs] using
    product_history p hb hi (f := fun _ => 1) (fun _ _ _ => rfl)

/-- L¹ is evaluated before averaging over the actual prefixes. -/
theorem product_tv (hp : ∀ x, 0 ≤ p x) (hb : B ⊆ H) (hi : i ∉ H) :
    tv (marginalDist p (insert i H)) (conditionalProduct p H B i) =
      (∑ x, p x * |condSpinOn p H i x - condSpinOn p B i x|) / 2 := by
  have hf : Reads H (fun x => |condSpinOn p H i x - condSpinOn p B i x|) := by
    intro x y h
    have hB : agreeOn B x y := fun v hv => h v (hb hv)
    dsimp only
    rw [condSpinOn_congr h, condSpinOn_congr hB]
  change records (insert i H) (fun x =>
    |marginalOn p (insert i H) x - marginalOn p H x * condBitOn p B i x (x i)|) / 2 = _
  rw [records_insert hi, ← records_marginal p H hf]
  apply congrArg (· / (2 : ℝ))
  apply congrArg (records H)
  funext x
  have hbit : (∑ b, |condBitOn p H i x b - condBitOn p B i x b|) =
      |condSpinOn p H i x - condSpinOn p B i x| :=
    (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp
      (tv_bit (condFalseOn p H i x) (condFalseOn p B i x))
  rw [← hbit,mul_sum]
  apply sum_congr rfl
  intro b _
  have he := reads_update hi x b
  have hB : agreeOn B x (Function.update x i b) := fun v hv => he v (hb hv)
  rw [← marginalOn_mul_condBitOn hp H i, ← marginalOn_congr he, Function.update_self,
    ← condBitOn_congr he, ← condBitOn_congr hB, ← mul_sub, abs_mul,
    abs_of_nonneg (marginalOn_nonneg hp H x)]

end Product

section Physical

variable {L w : ℕ} {p : (Site L → Bool) → ℝ} {T : Finset (Site L)} {i j : Site L}

/-- The retained bit error uses the ideal marginal on T. In particular
it is a TV discrepancy for the true joint distribution of all the old
coordinates, the window, and the target together. -/
theorem bit_error_product (hp : ∀ x, 0 ≤ p x) (hi : i ∈ T) (w : ℕ) :
    let H := T ∩ pastOf i
    let B := retainedWindow T w i
    bitError p T w i =
      tv (marginalDist p (insert i H)) (conditionalProduct p H B i) := by
  intro H B
  have hb : B ⊆ H := inter_subset_inter Subset.rfl (windowOf_subset_pastOf w i)
  have hn : i ∉ H := fun h => not_mem_pastOf i (mem_inter.mp h).2
  rw [product_tv hp hb hn, bit_error_eq, deltaSite, if_pos hi]

/-- Every retained distant bit j has small absolute conditional
covariance in the same averaged sense, with conditioning fixed to B.
The error can involve correlations with the whole distant past. -/
theorem covariance_le (hp : ∀ x, 0 ≤ p x) (hi : i ∈ T) (hj : j ∈ retainedOld T w i) :
    (∑ x, p x * |bitCov p (retainedWindow T w i) i j x|) ≤ bitError p T w i / 2 := by
  let B := retainedWindow T w i
  let T' := insert i (insert j B)
  obtain ⟨hjT,hjo⟩ := mem_inter.mp hj
  obtain ⟨hjp,hjw⟩ := mem_sdiff.mp hjo
  have hbp : B ⊆ pastOf i := inter_subset_right.trans (windowOf_subset_pastOf w i)
  have hbi : i ∉ windowOf w i := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i h)
  have hsub : T' ⊆ T := insert_subset hi (insert_subset hjT inter_subset_left)
  have hwin : retainedWindow T' w i = B := by
    change insert i (insert j B) ∩ windowOf w i = B
    rw [insert_inter_of_not_mem hbi,insert_inter_of_not_mem hjw]
    exact inter_eq_left.mpr inter_subset_right
  have hpre : T' ∩ pastOf i = insert j B := by
    rw [show T' = insert i (insert j B) by rfl, insert_inter_of_not_mem (not_mem_pastOf i)]
    exact inter_eq_left.mpr (insert_subset hjp hbp)
  have he : bitError p T' w i = averageCov p B i j / 2 := by
    rw [bit_error_eq,deltaSite,if_pos (mem_insert_self _ _),hwin,hpre,averageCov_eq_spin hp]
  have h := older_losses hp (show i ∈ T' from mem_insert_self _ _) hsub hwin
  rw [he] at h
  simp_rw [bit_covariance hp,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
    ← mul_div_assoc,← sum_div]
  unfold averageCov B at h
  linarith

end Physical
end
end Paper.RouteConditional
