import Paper.ShellJoint
import Paper.ShellJointRecordProjection

/-!
# The shell multipliers on individual Walsh characters

This gives the operator formulas in SM S11. The one-copy projections D
commute and are idempotent. H is a sum of two disjoint alternatives. The
failed-center multiplier is the sum of the first-missed-shell terms, and
the full two-copy product is exactly the union-dependent defect test.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Walsh
open Finset Real MeasureTheory FinalLayer Paper.DepthProof
open scoped Classical
noncomputable section

variable {I Ω : Type*} {N : ℕ} {v : Point} {Q : Point → ℕ → Finset I}

/-- A single-copy miss multiplier. -/
def D (U S : Finset I) : ℝ := flag (Disjoint U S)

/-- The shell hit multiplier on an ordered pair of supports. -/
def H (U : Finset I) (p : SupportPair I) : ℝ := 1 - D U p.1 * D U p.2

def C (Q : Point → ℕ → Finset I) (v : Point) (p : SupportPair I) : ℝ :=
  ∏ a ∈ Icc 1 6000, H (Q v a) p

def defect (N : ℕ) (Q : Point → ℕ → Finset I) (v : Point) (p : SupportPair I) : ℝ :=
  C Q v p * (1 - ∏ w ∈ neighbors N v, C Q w p)

/-- Single-copy multiplier for the assigned hits and the specified miss. -/
def P (Q : Point → ℕ → Finset I) (A : Point → Finset ℕ) (Z : Point → Finset I)
    (v : Point) (S : Finset I) := D (Z v) S * ∏ a ∈ A v, (1 - D (Q v a) S)

private theorem flag_mul (A B : Prop) : flag A * flag B = flag (A ∧ B) := by
  by_cases ha : A <;> simp [flag,ha]

private theorem flag_sub (A : Prop) : 1 - flag A = flag (¬A) := by
  by_cases ha : A <;> simp [flag,ha]

private theorem flag_prod {α : Type*} (U : Finset α) (G : α → Prop) :
    ∏ s ∈ U, flag (G s) = flag (∀ s ∈ U, G s) := by
  by_cases ha : ∀ s ∈ U, G s
  · exact (prod_eq_one (fun s hs => if_pos (ha s hs))).trans (if_pos ha).symm
  rw [show flag (∀ s ∈ U, G s) = 0 from if_neg ha]
  push_neg at ha
  obtain ⟨s,hs,hn⟩ := ha
  exact prod_eq_zero hs (if_neg hn)

theorem split_hit (U : Finset I) (p : SupportPair I) :
    H U p = (1 - D U p.1) + D U p.1 * (1 - D U p.2) := by
  unfold H
  ring

theorem single_product (Q : Point → ℕ → Finset I) (A : Point → Finset ℕ)
    (Z : Point → Finset I) (V : Finset Point) (S : Finset I) :
    ∏ v ∈ V, P Q A Z v S =
      flag (∀ v ∈ V, (∀ a ∈ A v, ¬Disjoint (Q v a) S) ∧ Disjoint (Z v) S) := by
  rw [flag_all]
  refine prod_congr rfl fun v _ => ?_
  simp only [P,D,flag_sub,flag_prod,flag_mul,and_comm]

variable [DecidableEq I]

theorem average_twice (m : Ω → Finset I → ℝ) (U V : Finset I) :
    offCell (offCell m U) V = offCell m (U ∪ V) := by
  funext u S
  by_cases hu : Disjoint U S <;> simp [offCell,scaleCoeff,disjoint_union_left,hu]

theorem average_idempotent (m : Ω → Finset I → ℝ) (U : Finset I) :
    offCell (offCell m U) U = offCell m U := by rw [average_twice,union_idempotent]

theorem average_commute (m : Ω → Finset I → ℝ) (U V : Finset I) :
    offCell (offCell m U) V = offCell (offCell m V) U := by
  rw [average_twice,average_twice,union_comm]

theorem tensor_miss (U : Finset I) (p : SupportPair I) :
    D U p.1 * D U p.2 = D U (occupied p) := by
  rw [D,D,D,flag_mul,occupied,disjoint_union_right]

theorem tensor_hit (U : Finset I) (p : SupportPair I) :
    H U p = flag (¬ Disjoint U (occupied p)) := by
  rw [H,tensor_miss,D,flag_sub]

theorem center (hv : v ∈ grid N) (p : SupportPair I) :
    C Q v p = flag (v ∈ active N Q (occupied p)) := by
  simp only [C,tensor_hit,flag_prod,mem_active,hv,true_and]

theorem first_miss_expansion (hv : v ∈ grid N) (p : SupportPair I) :
    1 - C Q v p =
      ∑ a ∈ Icc 1 6000, (1 - H (Q v a) p) * ∏ b ∈ Ico 1 a, H (Q v b) p := by
  rw [center hv,flag_sub,inactive_iff Q hv]
  simp only [tensor_hit,flag_sub,not_not,flag_prod,flag_mul]
  change flag (∃ a ∈ Icc 1 6000, firstMiss Q v a p) =
    ∑ a ∈ Icc 1 6000, flag (firstMiss Q v a p)
  by_cases ht : ∃ a ∈ Icc 1 6000, firstMiss Q v a p
  · obtain ⟨a,ha,hm⟩ := ht
    rw [sum_eq_single_of_mem a ha]
    · exact (if_pos (show ∃ i ∈ Icc 1 6000, firstMiss Q v i p from ⟨a,ha,hm⟩)).trans (if_pos hm).symm
    · exact fun b hb hne => if_neg fun h => hne (firstMiss_unique Q v hb ha p h hm)
  rw [show flag (∃ a ∈ Icc 1 6000, firstMiss Q v a p) = 0 from if_neg ht]
  exact (sum_eq_zero fun a ha => if_neg (fun hm => ht ⟨a,ha,hm⟩)).symm

theorem defect_iff (hv : v ∈ grid N) (p : SupportPair I) :
    defect N Q v p = flag (v ∈ defects N Q (occupied p)) := by
  have he : (∏ w ∈ neighbors N v, C Q w p) =
      flag (∀ w ∈ neighbors N v, w ∈ active N Q (occupied p)) := by
    rw [flag_all]
    exact prod_congr rfl (fun _ hw => center (mem_neighbors.mp hw).1 p)
  rw [defect,he,center hv,flag_sub,flag_mul,defects,mem_filter]
  congr 1
  apply propext
  push_neg
  constructor
  · rintro ⟨h,w,hw,h'⟩
    obtain ⟨hg,_,hs⟩ := mem_neighbors.mp hw
    exact ⟨h,w,hg,hs,h'⟩
  · rintro ⟨h,w,hg,hs,h'⟩
    exact ⟨h,w,mem_neighbors.mpr ⟨hg,fun he => h' (he.symm ▸ h),hs⟩,h'⟩

theorem defect_product {W : Finset Point} (hW : W ⊆ grid N) (p : SupportPair I) :
    (∏ v ∈ W, defect N Q v p) = mark W (defects N Q (occupied p)) := by
  rw [prod_congr rfl (fun _ hv => defect_iff (Q := Q) (hW hv) p),flag_prod,mark]
  by_cases h : W ⊆ defects N Q (occupied p)
  · exact (if_pos (fun _ hv => h hv)).trans (if_pos h).symm
  · exact (if_neg (fun h' => h (fun {_} hv => h' _ hv))).trans (if_neg h).symm

variable [Fintype I] [MeasurableSpace Ω] {ν : Measure Ω}
  {m : Ω → Finset I → ℝ} {i j : I} {x : ℝ}

/-- Exact single-copy product formulation of SM depth-onecopy. -/
theorem single_bound (hc : OneCopy ν m N Q x)
    (V : Finset Point) (hV : V ⊆ grid N)
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (A : Point → Finset ℕ) (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (Z : Point → Finset I)
    (hZ : ∀ v ∈ V, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a) :
    avgNorm ν (scaleCoeff m (fun S => ∏ v ∈ V, P Q A Z v S)) ≤
      ∏ v ∈ V, exp (x/2 * (2200 - 15*((A v).card:ℝ))) := by
  simp_rw [single_product]
  convert hc V hV hsep A hA Z hZ using 3
  funext S
  unfold flag
  congr 1

/-- The signed two-copy determinant with the prescribed product of defect
multipliers. The product acts on the Walsh indices before the absolute value. -/
theorem joint_bound (hj : Joint ν m i j (grid N) (defects N Q) (exp (-50*x)))
    (W : Finset Point) (hW : W ⊆ grid N) :
    (∫ u, Real.sqrt |∑ p : SupportPair I, (∏ v ∈ W, defect N Q v p) * kernel (m u) i j p| ∂ν)
      ≤ 8*exp (-50*x*W.card) := by
  simp_rw [defect_product hW]
  rw [mul_comm (-50*x),exp_nat_mul]
  exact hj.estimate W hW

end
end Paper.ShellJoint.Walsh
