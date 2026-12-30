import Paper.RouteEstimatesRejection

/-!
# SM S9. Sampling the labels after rejecting the clear flag pattern

A full labeled trajectory has one prescribed flag vector. Sampling the
labels only after the accepted attempt produces precisely the conditional
law used for the four cached trajectories.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rejection

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {p : ∀ i, A i → ℝ} {z : ∀ i, A i}

def flags (p : ∀ i, A i → ℝ) (z : ∀ i, A i) := product (fun i => flag (p i) (z i))

def labels (p : ∀ i, A i → ℝ) (z : ∀ i, A i) (b : I → Bool) :=
  product (fun i => mark (p i) (z i) (b i))

def hits (z x : ∀ i, A i) (i : I) := decide (x i ≠ z i)

def firstPath (p : ∀ i, A i → ℝ) (z x : ∀ i, A i) :=
  ∑ b, (∑' n, attempt (flags p z) (fun _ => false) b n) * labels p z b x

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem flags_sum (p : ∀ i, A i → ℝ) (z : ∀ i, A i) : ∑ b, flags p z b = 1 :=
  sum_product fun i => flag_sum (p i) (z i)

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [DecidableEq I] in
theorem flags_clear (p : ∀ i, A i → ℝ) (z : ∀ i, A i) :
    flags p z (fun _ => false) = product p z := by simp [flags,flag,product]

theorem labels_sum (sp : ∀ i, ∑ x, p i x = 1) (z : ∀ i, A i) (b : I → Bool) :
    ∑ x, labels p z b x = 1 :=
  sum_product fun i => mark_sum (sp i) (z i) (b i)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem hits_clear (z x : ∀ i, A i) : hits z x = (fun _ => false) ↔ x = z := by
  simp [funext_iff,hits]

omit [DecidableEq I] in
theorem mark_product (hp : ∀ i x, 0 ≤ p i x) (sp : ∀ i, ∑ x, p i x = 1)
    (z : ∀ i, A i) (b : I → Bool) (x : ∀ i, A i) :
    flags p z b * labels p z b x = if b = hits z x then product p x else 0 := by
  rw [flags,labels,product,product,← prod_mul_distrib]
  simp_rw [fun i => mark_mass (hp i) (sp i) (z i) (b i) (x i)]
  split
  · subst b
    simp [hits,product]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem first_path (hp : ∀ i x, 0 ≤ p i x) (sp : ∀ i, ∑ x, p i x = 1)
    (hz : product p z < 1) : firstPath p z = except (product p) z := by
  funext x
  have hq : 0 ≤ flags p z (fun _ => false) := by rw [flags_clear]; exact nonneg_product hp _
  have hlt : flags p z (fun _ => false) < 1 := by rw [flags_clear]; exact hz
  rw [firstPath]
  simp_rw [fun b => (accepted hq hlt b).tsum_eq,except,ite_mul,zero_mul,
    div_mul_eq_mul_div,mark_product hp sp,flags_clear]
  rw [sum_eq_single (hits z x)]
  · simp [hits_clear]
  · intro b _ hb
    simp [hb]
  · simp

theorem four_paths (hp : ∀ i x, 0 ≤ p i x) (sp : ∀ i, ∑ x, p i x = 1)
    (hz : product p z < 1) :
    let q := iid (firstPath p z) (M := 4)
    (∑ t, q t = 1) ∧ (∀ t, q t ≠ 0 → ∀ j, ∃ i, t j i ≠ z i) := by
  rw [first_path hp sp hz]
  exact ⟨iid_sum (except_sum (sum_product sp) hz) 4,four_faults⟩

end
end Paper.RouteEstimates.Rejection
