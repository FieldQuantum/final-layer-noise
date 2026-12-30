import Paper.NoiseContentTensor

/-!
# Direct operator calculation of the retained marginal in SM S5

At a lost site, summing both projectors inserts an identity. The
tensor product then sums over all completions of the retained record.
Conjugating this operator by the measurement rotation gives the
projector in the original coordinates of the input.
-/

set_option autoImplicit false
namespace Paper.RouteMask
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
open Paper.BasisTrace Paper.NoiseContent
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The identity at every site of S leaves all its bits free. -/
theorem projector_completion (S : Finset I) (x : I → Bool) :
    tensor (fun i => if i ∈ S then 1 else readoutProjector x i) =
      ∑ y ∈ univ.filter (agreeOn (univ \ S) x), tensor (readoutProjector y) := by
  let A (i : I) (b : Bool) : Mat Qubit :=
    if i ∈ S ∨ b = x i then (if b then proj1 else proj0) else 0
  have h (i : I) :
      (if i ∈ S then 1 else readoutProjector x i) = ∑ b, A i b := by
    by_cases hi : i ∈ S
    · simp [A,hi,Fintype.sum_bool,add_comm proj1,proj0_add_proj1]
    cases hx : x i <;> simp [A,hi,Fintype.sum_bool,readoutProjector,hx]
  rw [funext h,tensor_sum A, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : agreeOn (univ \ S) x y
  · rw [if_pos hy]
    apply congrArg tensor
    funext i
    have hi : i ∈ S ∨ y i = x i :=
      or_iff_not_imp_left.mpr fun hi => hy i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    exact if_pos hi
  rw [if_neg hy]
  unfold agreeOn at hy
  push_neg at hy
  obtain ⟨i,hi,hne⟩ := hy
  ext a b
  rw [tensor,Matrix.of_apply,Matrix.zero_apply]
  exact prod_eq_zero (mem_univ i) (by simp [A,(mem_sdiff.mp hi).2,hne])

/-- Only retained sites receive rank-one projectors. The identity
on a lost site is independent of the chosen local basis. -/
def maskedEffect (V : I → Gate Qubit) (S : Finset I) (x : I → Bool) :
    Mat (Config I) :=
  tensor fun i => if i ∈ S then 1 else star (V i).val * readoutProjector x i * (V i).val

theorem masked_rotation (V : I → Gate Qubit) (S : Finset I) (x : I → Bool) :
    maskedEffect V S x =
      star (rotation V) * tensor (fun i => if i ∈ S then 1 else readoutProjector x i) *
        rotation V := by
  rw [maskedEffect,rotation,tensor_star,tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The retained projector is the sum of the mutually orthogonal
full-record projectors in the same basis. -/
theorem masked_completion (V : I → Gate Qubit) (S : Finset I) (x : I → Bool) :
    maskedEffect V S x =
      ∑ y ∈ univ.filter (agreeOn (univ \ S) x),
        star (rotation V) * tensor (readoutProjector y) * rotation V := by
  rw [masked_rotation,projector_completion,Finset.mul_sum,Finset.sum_mul]

/-- Complex trace against an arbitrary matrix, before taking real parts. -/
theorem retained_trace (V : I → Gate Qubit) (ρ : Mat (Config I)) (S : Finset I) (x : I → Bool) :
    (ρ * maskedEffect V S x).trace =
      ∑ y ∈ univ.filter (agreeOn (univ \ S) x),
        (rotation V * ρ * star (rotation V)) (configBoolEquiv I y) (configBoolEquiv I y) := by
  rw [masked_completion,Finset.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← trace_projector y (rotation V * ρ * star (rotation V)), Matrix.trace_mul_cycle',
    Matrix.trace_mul_comm (tensor (readoutProjector y))]
  simp only [Matrix.mul_assoc]

theorem trace_marginal (V : I → Gate Qubit) (ρ : Mat (Config I)) (S : Finset I) (x : I → Bool) :
    (ρ * maskedEffect V S x).trace.re =
      marginalDist (rotatedLaw V ρ) (univ \ S) (Paper.Sampler.restrict (univ \ S) x) := by
  rw [retained_trace,Complex.re_sum]
  exact marginalOn_congr (p := rotatedLaw V ρ) (A := univ \ S) (x₁ := x)
    (x₂ := pad (univ \ S) (Paper.Sampler.restrict (univ \ S) x))
    (fun i hi => by simp [pad,Paper.Sampler.restrict,hi])

end
end Paper.RouteMask
