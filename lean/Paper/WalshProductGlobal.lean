import Paper.WalshProductSpectrum

/-!
# S7 product observables with phases on the factors

A nonzero Hermitian product of complex matrices can always be written
with individually Hermitian local factors, without changing the product
or any local norm. The phases multiply to one. A zero product has the
zero diagonal function in every basis.
-/
set_option autoImplicit false
namespace Paper.WalshProduct
open Finset Matrix FinalLayer Paper.Circuit Paper.BasisTrace
open scoped Matrix.L2OpNorm
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {A B : I → Mat Qubit}

omit [DecidableEq I] in
theorem scale_tensor (A : I → Mat Qubit) (p : I → ℂ) :
    tensor (fun i => p i • A i) = (∏ i, p i) • tensor A := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,prod_mul_distrib]

private theorem proportional (he : tensor B = tensor A) (hn : tensor A ≠ 0) (i : I) :
    A i ≠ 0 ∧ ∃ c : ℂ, B i = c • A i := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, tensor A x y ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  let rest := fun (D : I → Mat Qubit) => ∏ j ∈ univ.erase i, D j (x j) (y j)
  have at_xy (D : I → Mat Qubit) :
      tensor D x y = rest D * D i (x i) (y i) :=
    (prod_erase_mul _ (fun j => D j (x j) (y j)) (mem_univ i)).symm
  have ha : A i ≠ 0 := by
    intro h
    apply hxy
    rw [at_xy,h,Matrix.zero_apply,mul_zero]
  have hb : rest B ≠ 0 := by
    intro h
    apply hxy
    rw [← he,at_xy,h,zero_mul]
  have entry (D : I → Mat Qubit) (u v : Qubit) :
      tensor D (Function.update x i u) (Function.update y i v) = rest D * D i u v := by
    simp only [tensor, Matrix.of_apply]
    rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1,Function.update_of_ne (mem_erase.mp hj).1]
  refine ⟨ha,rest A / rest B,Matrix.ext fun u v => ?_⟩
  apply mul_left_cancel₀ hb
  rw [← entry, he, entry, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hb]

private theorem local_phase {D : Mat Qubit} {c : ℂ} (h : D ≠ 0)
    (hc : star D = c • D) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z • D).IsHermitian := by
  have hn : ‖c‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr h)
    rw [← norm_smul,← hc,norm_star,one_mul]
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff _).mp hn
  let z := Complex.exp (↑(θ / 2) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : z^2 = c := by
    rw [← hθ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hu : star z * z = 1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
  refine ⟨z,hz,?_⟩
  change star (z • D) = _
  rw [star_smul,hc,smul_smul,← hp,sq,← mul_assoc,hu,one_mul]

theorem tensor_phases (h : (tensor A).IsHermitian) (hn : tensor A ≠ 0) :
    ∃ p : I → ℂ, (∀ i, ‖p i‖ = 1) ∧ (∏ i, p i) = 1 ∧
      ∀ i, (p i • A i).IsHermitian := by
  change star (tensor A) = tensor A at h
  have hl (i : I) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z • A i).IsHermitian := by
    obtain ⟨hi,c,hc⟩ := proportional ((tensor_star A).symm.trans h) hn i
    exact local_phase hi hc
  choose z hz hh using hl
  let d := ∏ i, z i
  have hd : ‖d‖ = 1 := by simp [d,norm_prod,hz]
  have hs : star d = d := by
    have ht : star (tensor fun i => z i • A i) = tensor fun i => z i • A i := by
      rw [tensor_star]
      exact congrArg tensor (funext hh)
    rw [scale_tensor,star_smul,h] at ht
    exact smul_left_injective ℂ hn ht
  rcases isEmpty_or_nonempty I with hem | hnI
  · exact ⟨z,hz,by simp,hh⟩
  let k : I := Classical.choice hnI
  let t : I → ℂ := fun i => if i = k then star d else 1
  have ht : (∏ i, t i) = star d := by simp [t]
  refine ⟨fun i => t i * z i,?_,?_,?_⟩
  · intro i
    rw [norm_mul,hz,mul_one]
    unfold t
    split <;> simp [hs,hd]
  · rw [prod_mul_distrib,ht]
    change star d * d = 1
    rw [Complex.star_def,Complex.conj_mul',hd]
    norm_num
  · intro i
    have ht' : star (t i) = t i := by unfold t; split <;> simp [hs]
    change star ((t i * z i) • A i) = _
    rw [← smul_smul,star_smul,ht',show star (z i • A i) = z i • A i from hh i]


omit [DecidableEq I] in
theorem zero_tensor_factor (h : tensor A = 0) : ∃ i, A i = 0 := by
  by_contra! hn
  have ha (i) : ∃ u v, A i u v ≠ 0 := by
    by_contra! hm
    exact hn i (Matrix.ext hm)
  choose x y hxy using ha
  have ht : tensor A x y ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hxy i
  exact ht (by rw [h]; rfl)

/-- A nonzero Hermitian tensor is diagonal in local unitary bases.
Even if its original local eigenvalues are complex, their product is
real and has absolute value at most one. The zero tensor is handled
separately because unrelated zero-product factors can be nonnormal. -/
theorem global_hermitian (h : (tensor A).IsHermitian) (hb : ∀ i, ‖A i‖ ≤ 1) :
    ∃ (V : I → Gate Qubit) (f : (I → Bool) → ℝ),
      tensor A = BasisTrace.observable V f ∧ (∀ x, |f x| ≤ 1) ∧
      ((∃ i, A i = 0) ∧ f = (fun _ => 0) ∨
        ∃ t : I → Qubit → ℂ,
          (∀ i, star (V i).val * diagonal (t i) * (V i).val = A i) ∧
          (∀ x, (f x : ℂ) = ∏ i, t i (boolToQubit (x i)))) := by
  by_cases hn : tensor A = 0
  · refine ⟨fun _ => 1,fun _ => 0,?_,fun _ => by norm_num,Or.inl ⟨zero_tensor_factor hn,rfl⟩⟩
    simp [hn,BasisTrace.observable]
  obtain ⟨p,hp,hp',hh⟩ := tensor_phases h hn
  let B : I → Mat Qubit := fun i => p i • A i
  have hu (i) : ‖B i‖ ≤ 1 := by simpa [B,norm_smul,hp] using hb i
  have he : tensor B = tensor A := by unfold B; rw [scale_tensor,hp',one_smul]
  refine ⟨spectralBasis hh,productValue hh,he.symm.trans (tensor_observable hh),
    productValue_bound hh hu,Or.inr ?_⟩
  let g := fun i j => ((hh i).eigenvalues j : ℂ)
  refine ⟨fun i => star (p i) • g i,?_,?_⟩
  · intro i
    have hd : star (spectralBasis hh i).val * diagonal (g i) * (spectralBasis hh i).val =
        p i • A i := spectral_decomposition (hh i)
    have hi : star (p i) * p i = 1 := by rw [Complex.star_def,Complex.conj_mul',hp]; norm_num
    rw [diagonal_smul,Matrix.mul_smul,smul_mul_assoc,hd,smul_smul,hi,one_smul]
  · intro x
    simp only [productValue,Complex.ofReal_prod,Pi.smul_apply,smul_eq_mul,prod_mul_distrib]
    rw [← star_prod,hp',star_one,one_mul]

end
end Paper.WalshProduct
