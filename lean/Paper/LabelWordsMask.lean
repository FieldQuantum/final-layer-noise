import Paper.LabelWordsCore
import Paper.Heterogeneous

/-!
# Five labels and the common-mask law

Summing over the labels at fixed common mask gives an unnormalized product
kernel. All identities avoid division by a mask probability and remain valid
when a mask has probability zero.
-/

set_option autoImplicit false

namespace Paper.LabelWords
open Finset FinalLayer Paper.Sampler Paper.Heterogeneous
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem commonSet_iff (labels : V → Label) (S : Finset V) :
    commonSet labels = S ↔ ∀ i, (common (labels i) = true ↔ i ∈ S) := by
  simp only [Finset.ext_iff, commonSet, mem_filter, mem_univ, true_and]

/-- At fixed mask, each factor tests both the mask bit and the final output bit. -/
theorem sum_at_mask (p : V → Label → ℝ) (S : Finset V) (x y : V → Bool) :
    (∑ labels ∈ univ.filter (fun labels => commonSet labels = S),
      joint p labels * (if overwrite labels x = y then 1 else 0)) =
    ∏ i, ∑ t, if (common t = true ↔ i ∈ S) ∧ writeBit t (x i) = y i then p i t else 0 := by
  rw [Fintype.prod_sum, sum_filter]
  apply sum_congr rfl
  intro labels _
  rw [Fintype.prod_ite_zero]
  have he : (∀ i, (common (labels i) = true ↔ i ∈ S) ∧ writeBit (labels i) (x i) = y i) ↔
      commonSet labels = S ∧ overwrite labels x = y := by
    rw [forall_and, commonSet_iff, funext_iff]
    rfl
  rw [if_congr he rfl rfl]
  simp only [joint, ite_and, mul_ite, mul_one, mul_zero]

private theorem label_sum {g γ : ℝ} (hle : g ≤ γ) (hγ : γ ≤ 1) (q : ℝ)
    (x y : Bool) (P : Prop) [Decidable P] :
    (∑ t : Label, if (common t = true ↔ P) ∧ writeBit t x = y then
      Heterogeneous.labelWeight g γ q t else 0) =
      (if P then g else 1-g) *
        (if P then bit q y else localKernel (extra g γ) q x y) := by
  by_cases hP : P
  · cases y <;> simp [Label, Fintype.sum_option, Fintype.sum_prod_type,
      Fintype.sum_bool, common, writeBit, hP, Heterogeneous.labelWeight]
  · rw [if_neg hP, if_neg hP, ← labels_retained hle hγ]
    cases x <;> cases y <;> simp [Label, Fintype.sum_option, Fintype.sum_prod_type,
      Fintype.sum_bool, common, writeBit, hP, add_comm]

private theorem mask_product (g : ℝ) (S : Finset V) :
    (∏ i, if i ∈ S then g else 1-g) = maskWeight g S := by
  rw [prod_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, prod_const, prod_const]
  rfl

/-- The complete replacement kernel at a fixed mask, including its mask weight. -/
theorem labels_at_mask {g : ℝ} {γ : V → ℝ} (hle : ∀ i, g ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (q : V → ℝ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (y : V → Bool) :
    (∑ labels ∈ univ.filter (fun labels => commonSet labels = S),
      joint (fun i => Heterogeneous.labelWeight g (γ i) (q i)) labels *
        (if overwrite labels (pad (univ \ S) z) = y then 1 else 0)) =
      maskWeight g S * postKernel g γ q S z y := by
  rw [sum_at_mask, ← mask_product, postKernel, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => label_sum (hle i) (hγ i) _ _ _ _

/-- The five-label simulation with exact local weights implements the
common-mask postprocessing of *any* retained law. -/
theorem exact_mask {g : ℝ} {γ : V → ℝ} (hle : ∀ i, g ≤ γ i)
    (hγ : ∀ i, γ i ≤ 1) (q : V → ℝ)
    (a : ∀ T : Finset V, (↥T → Bool) → ℝ) :
    push (joint (fun i => Heterogeneous.labelWeight g (γ i) (q i))) (kernel a) =
      maskedLaw g γ q a := by
  funext y
  let p := fun i => Heterogeneous.labelWeight g (γ i) (q i)
  let k := fun (S : Finset V) (labels : V → Label) => push (a (univ \ S))
    (fun z y => if overwrite labels (pad (univ \ S) z) = y then 1 else 0) y
  change (∑ labels, joint p labels * k (commonSet labels) labels) =
    ∑ S, maskWeight g S * push (a (univ \ S)) (postKernel g γ q S) y
  rw [← sum_fiberwise univ commonSet]
  apply sum_congr rfl
  intro S _
  have he (labels : V → Label) (h : labels ∈ univ.filter (fun l => commonSet l = S)) :
      joint p labels * k (commonSet labels) labels = joint p labels * k S labels := by
    rw [(mem_filter.mp h).2]
  rw [sum_congr rfl he]
  unfold k push
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [mul_left_comm (maskWeight g S), ← labels_at_mask hle hγ q, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end Paper.LabelWords
