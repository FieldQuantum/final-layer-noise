import Paper.WalshProductSingular

/-!
# Completing the kernel directions in S7

A selected orthonormal family in the kernel of the approximation
occupies the first positions of a full orthonormal basis. Parseval
then gives an exact sum for the Frobenius error, including the
contribution from the remaining basis vectors.
-/
set_option autoImplicit false
namespace Paper.RouteFrobenius
open Finset Matrix Module Paper.WalshProduct
open scoped InnerProductSpace
noncomputable section

variable {m k t r : ℕ}

/-- Complete an arbitrary ordered orthonormal family without changing
the positions of its first k vectors. -/
theorem complete_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (hdim : finrank ℂ E = k+t)
    {v : Fin k → E} (hv : Orthonormal ℂ v) :
    ∃ b : OrthonormalBasis (Fin (k+t)) ℂ E, ∀ i, b (Fin.castAdd t i) = v i := by
  let s : Set (Fin (k+t)) := {i | i.val < k}
  let j : s → Fin k := fun i => ⟨i.val.val,i.property⟩
  let f : Fin (k+t) → E := fun i => if h : i.val < k then v ⟨i.val,h⟩ else 0
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun a : Fin k => a.val) h))
  have hres : s.restrict f = v ∘ j := by
    funext i
    exact dif_pos i.property
  have ho : Orthonormal ℂ (s.restrict f) := hres.symm ▸ hv.comp j hj
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (v := f) (hdim.trans (Fintype.card_fin _).symm)
  refine ⟨b,fun i => ?_⟩
  rw [hb _ (show Fin.castAdd t i ∈ s from i.isLt)]
  exact dif_pos i.isLt

/-- Rank-nullity supplies exactly N minus r orthonormal directions.
Natural subtraction selects the empty family when r exceeds N. -/
theorem kernel_family (A : Matrix (Bits m) (Bits m) ℂ) (hr : A.rank ≤ r) :
    ∃ v : Fin (2^m-r) → EuclideanSpace ℂ (Bits m),
      Orthonormal ℂ v ∧ ∀ i, toEuclideanLin A (v i) = 0 := by
  let K := LinearMap.ker (toEuclideanLin A)
  let b := stdOrthonormalBasis ℂ K
  have hd : A.rank + finrank ℂ K = 2^m := (rank_nullity A).trans (card_bits m)
  have hk : 2^m-r ≤ finrank ℂ K := by omega
  have hv := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  exact ⟨_,hv.comp _ (Fin.castLE_injective hk),fun i => (b (Fin.castLE hk i)).property⟩

theorem kernel_energy (A : Matrix (Bits m) (Bits m) ℂ) {x : EuclideanSpace ℂ (Bits m)}
    (hx : ‖x‖ = 1) (ha : toEuclideanLin A x = 0) :
    toEuclideanLin (H m - A) x = toEuclideanLin (H m) x ∧
    ‖toEuclideanLin (H m - A) x‖ ^ 2 = (2^m:ℝ) := by
  rw [map_sub,LinearMap.sub_apply,ha,sub_zero,H_energy,hx,one_pow,mul_one]
  exact ⟨rfl,rfl⟩

section Frobenius
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- The norm here is the complex matrix Frobenius norm. Its square
agrees with the trace of the Gram matrix, including the imaginary part. -/
theorem gram_trace {I : Type} [Fintype I] (D : Matrix I I ℂ) :
    (Dᴴ * D).trace = ((‖D‖^2 : ℝ) : ℂ) := by
  rw [frobenius_energy]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.conj_mul',energy,Complex.ofReal_sum,Complex.ofReal_pow]
  exact sum_comm

/-- Parseval on the conjugated rows gives equality for a complete basis. -/
theorem basis_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (D : Matrix I I ℂ) (b : OrthonormalBasis J ℂ (EuclideanSpace ℂ I)) :
    ‖D‖^2 = ∑ i, ‖toEuclideanLin D (b i)‖^2 := by
  rw [frobenius_energy,energy]
  simp only [PiLp.norm_sq_eq_of_L2]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let w : EuclideanSpace ℂ I := (WithLp.equiv 2 _).symm (star (D i))
  have he (j : J) : ⟪w, b j⟫_ℂ = toEuclideanLin D (b j) i := by
    change (b j) ⬝ᵥ star (star (D i)) = D i ⬝ᵥ (b j)
    rw [star_star, dotProduct_comm]
  calc
    _ = ‖w‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine sum_congr rfl fun j _ => ?_
      change _ = ‖star (D i j)‖^2
      rw [norm_star]
    _ = ∑ j, ‖⟪b j,w⟫_ℂ‖^2 := (b.sum_sq_norm_inner w).symm
    _ = _ := sum_congr rfl fun j _ => by rw [norm_inner_symm,he]

/-- Every choice of k orthonormal vectors in the kernel gives this
decomposition of the error after completion of the basis. -/
theorem complete_error (A : Matrix (Bits m) (Bits m) ℂ) (hd : k+t = 2^m)
    {v : Fin k → EuclideanSpace ℂ (Bits m)} (hv : Orthonormal ℂ v)
    (ha : ∀ i, toEuclideanLin A (v i) = 0) :
    ∃ b : OrthonormalBasis (Fin (k+t)) ℂ (EuclideanSpace ℂ (Bits m)),
      (∀ i, b (Fin.castAdd t i) = v i) ∧
      ‖H m - A‖^2 = (2^m:ℝ)*k +
        ∑ j : Fin t, ‖toEuclideanLin (H m - A) (b (Fin.natAdd k j))‖^2 := by
  have hdim : finrank ℂ (EuclideanSpace ℂ (Bits m)) = k+t :=
    finrank_euclideanSpace.trans ((card_bits m).trans hd.symm)
  obtain ⟨b,hb⟩ := complete_prefix hdim hv
  refine ⟨b,hb,?_⟩
  rw [basis_sum _ b,Fin.sum_univ_add]
  simp only [hb,fun i => (kernel_energy A (hv.1 i) (ha i)).2,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (k:ℝ)]

/-- The first N minus r directions contribute N each. If r is larger
than N, the selected family is empty and the left side is nonpositive. -/
theorem lower (A : Matrix (Bits m) (Bits m) ℂ) (hr : A.rank ≤ r) :
    (2^m:ℝ) * (2^m - r) ≤ ‖H m - A‖^2 := by
  obtain ⟨v,hv,ha⟩ := kernel_family A hr
  obtain ⟨b,_,hs⟩ := complete_error A (Nat.sub_add_min_cancel (2^m) r) hv ha
  rw [hs]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases h : r ≤ 2^m
  · rw [Nat.cast_sub h,Nat.cast_pow,Nat.cast_ofNat]
  · have h' : (2^m:ℝ) ≤ r := by exact_mod_cast (le_of_not_ge h)
    exact (sub_nonpos.mpr h').trans (Nat.cast_nonneg _)

/-- The two inequalities of S7 for the same complex Frobenius norm. -/
theorem bounds (A : Matrix (Bits m) (Bits m) ℂ) {η : ℝ} (hr : A.rank ≤ r)
    (ha : ∀ i j, ‖H m i j - A i j‖ ≤ η) :
    (2^m:ℝ) * (2^m - r) ≤ ‖H m - A‖^2 ∧
    ‖H m - A‖^2 ≤ ((2^m:ℝ)^2)*η^2 := by
  refine ⟨lower A hr,?_⟩
  rw [frobenius_energy]
  simpa only [card_bits,Nat.cast_pow,Nat.cast_ofNat] using energy_upper (D := H m - A) ha

/-- Rearranging the displayed bounds yields the count of product terms. -/
theorem bounds_count (A : Matrix (Bits m) (Bits m) ℂ) {η : ℝ} (hr : A.rank ≤ r)
    (ha : ∀ i j, ‖H m i j - A i j‖ ≤ η) :
    (2^m:ℝ) * (2^m - r) ≤ ‖H m - A‖^2 ∧
    ‖H m - A‖^2 ≤ ((2^m:ℝ)^2)*η^2 ∧
    (1 - η^2) * (2^m:ℝ) ≤ r := by
  obtain ⟨hl,hu⟩ := bounds A hr ha
  refine ⟨hl,hu,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^m)
  linarith only [hl.trans hu]

end Frobenius
end
end Paper.RouteFrobenius
