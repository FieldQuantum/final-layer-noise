import Paper.AllToAllEvolution

/-! # Swap traces in the marginal collision test

Requiring equal outcomes on the retained set T combines with a swap on
H to impose equality on precisely the union. This gives the discarded
factor directly by counting diagonal entries, independently of Walsh
inversion. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer
noncomputable section

section Register
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Diagonal two-copy test which imposes equality exactly at the retained sites. -/
def equalityTest (T : Finset V) : Mat (TwoStrings V) :=
  Matrix.diagonal fun z => if ∀ i ∈ T, z.1 i = z.2 i then 1 else 0

theorem partialSwap_diagonal (H : Finset V) (x y : Config V) :
    partialSwap H (x,y) (x,y) = if ∀ i ∈ H, x i = y i then 1 else 0 := by
  have h : (x,y) = exchangeSites H (x,y) ↔ ∀ i ∈ H, x i = y i := by
    constructor
    · intro he i hi
      simpa [exchangeSites,patched,hi] using congrArg (fun z : TwoStrings V => z.1 i) he
    · intro he
      ext i <;> by_cases hi : i ∈ H
      all_goals first | simp [exchangeSites,patched,hi,he i hi] | simp [exchangeSites,patched,hi]
  simp [partialSwap,h]

theorem partialSwap_sum (H : Finset V) (x : Config V) :
    (∑ y, partialSwap H (x,y) (x,y)) =
      2^Fintype.card V * (1/2 : ℂ)^H.card := by
  let f (i : V) (b : Qubit) : ℂ := if i ∈ H → x i = b then 1 else 0
  have h (y : Config V) : partialSwap H (x,y) (x,y) = ∏ i, f i (y i) := by
    simp only [partialSwap_diagonal,f,Fintype.prod_ite_zero,prod_const_one]
  have hs (i : V) : ∑ b, f i b = 2 * (if i ∈ H then (1/2 : ℂ) else 1) := by
    by_cases hi : i ∈ H <;> norm_num [f,hi,Qubit]
  simp_rw [h]
  rw [← Fintype.prod_sum f]
  simp_rw [hs]
  rw [prod_mul_distrib,prod_const,card_univ,prod_ite,filter_mem_eq_inter,univ_inter,
    prod_const,prod_const_one,mul_one]

theorem partialSwap_trace (H : Finset V) :
    (1/4 : ℂ)^Fintype.card V * (partialSwap H).trace = (1/2 : ℂ)^H.card := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,partialSwap_sum,sum_const,
    card_univ,nsmul_eq_mul,Config,Fintype.card_fun,Qubit,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

theorem partialSwap_equal (H : Finset V) :
    (1/4 : ℂ)^Fintype.card V * ∑ x, partialSwap H (x,x) (x,x) =
      (1/2 : ℂ)^Fintype.card V := by
  simp only [partialSwap_diagonal,implies_true,forall_const,if_true,sum_const,card_univ,
    nsmul_eq_mul,mul_one,Config,Fintype.card_fun,Qubit,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,← mul_pow]
  norm_num

theorem trace_equalityTest (T H : Finset V) :
    (equalityTest T * partialSwap H).trace = (partialSwap (T ∪ H)).trace := by
  unfold Matrix.trace
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  have h : (∀ i ∈ T ∪ H, x i = y i) ↔
      (∀ i ∈ T, x i = y i) ∧ (∀ i ∈ H, x i = y i) := by
    simp [or_imp,forall_and]
  rw [Matrix.diag_apply,Matrix.diag_apply,equalityTest,Matrix.diagonal_mul]
  simp only [partialSwap_diagonal,h,ite_and,ite_mul,zero_mul,one_mul]

theorem normalized_collision (S H : Finset V) :
    2^(univ \ S).card * ((1/4 : ℂ)^Fintype.card V *
      (equalityTest (univ \ S) * partialSwap H).trace) = (1/2 : ℂ)^(H ∩ S).card := by
  let T := univ \ S
  have he : T ∪ H = T ∪ (H ∩ S) := by ext; simp [T]; tauto
  have hd : Disjoint T (H ∩ S) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  rw [trace_equalityTest,partialSwap_trace,he,card_union_of_disjoint hd,pow_add,
    ← mul_assoc,← mul_pow]
  norm_num

end Register

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

theorem trace_productMoment (heven : Even (Fintype.card V)) (d : ℕ) :
    (productSecondMoment V d).trace = 1 := by
  rw [two_copy_evolution,Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,mul_sum]
  refine Eq.trans ?_ (congrArg Complex.ofReal (weights_trace heven d))
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro H _
  rw [Matrix.trace_smul,smul_eq_mul,mul_left_comm,partialSwap_trace]
  push_cast
  rfl

/-- Normalization of the marginal test including the discarded-site factor. -/
theorem productMoment_collision (d : ℕ) (S : Finset V) :
    2^(univ \ S).card * (equalityTest (univ \ S) * productSecondMoment V d).trace =
      ∑ H, (weights d H : ℂ) * (1/2 : ℂ)^(H ∩ S).card := by
  rw [two_copy_evolution,Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum,
    smul_eq_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro H _
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_left_comm _ (weights d H : ℂ),
    mul_left_comm _ (weights d H : ℂ),normalized_collision]

open Paper.Circuit Paper.Sampler

theorem secondMoment_collision (hd : 0 < d) (S : Finset V) :
    (equalityTest (univ \ S) * secondMoment V d).trace =
      (expectation d (fun ψ => ∑ y, marginalDist (bornProb ψ) (univ \ S) y ^ 2) : ℂ) := by
  apply mul_left_cancel₀ (show (2:ℂ)^(univ \ S).card ≠ 0 from pow_ne_zero _ (by norm_num))
  rw [← productSecondMoment_pos V hd,productMoment_collision]
  have h := congrArg Complex.ofReal (expected_collision hd S)
  push_cast at h
  exact h.symm

end
end Paper.AllToAll
