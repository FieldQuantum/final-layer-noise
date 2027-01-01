import Paper.EmpiricalFault
import Paper.EmpiricalTV

/-!
# SM S9. Kraus operators and the probability of invisible Pauli faults

Here p denotes the total nonidentity probability. The resulting channel
is trace-preserving for the full interval from zero to one, including
values for which the replacement representation has a negative coefficient.
-/

set_option autoImplicit false
namespace Paper.Empirical

open Finset FinalLayer Matrix
open scoped Kronecker
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def nonidentity (V : Type) [DecidableEq V] [Fintype V] : Finset (Word V) :=
  univ.erase (fun _ => 0)

theorem nonidentity_card (V : Type) [DecidableEq V] [Fintype V] :
    (nonidentity V).card = 4 ^ Fintype.card V - 1 := by
  simp [nonidentity,Word,PLabel,Fintype.card_fun]

def pauliWeight (p : ℝ) (a : Word V) : ℝ :=
  if a = (fun _ => 0) then 1-p else p / (4 ^ Fintype.card V - 1)

omit [DecidableEq V] in
theorem pauliWeight_nonneg {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) (a : Word V) :
    0 ≤ pauliWeight p a := by
  unfold pauliWeight
  split
  · exact sub_nonneg.mpr h.2
  · exact div_nonneg h.1 (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem pauliWeight_sum [Nonempty V] (p : ℝ) : ∑ a : Word V, pauliWeight p a = 1 := by
  have h : 1 < (4 : ℝ)^Fintype.card V := one_lt_pow₀ (by norm_num) Fintype.card_pos.ne'
  have hn : (1 : ℕ) ≤ 4^Fintype.card V := Nat.one_le_pow _ _ (by norm_num)
  rw [← sum_erase_add _ _ (mem_univ (fun _ : V => (0 : PLabel)))]
  have he : ∑ a ∈ nonidentity V, pauliWeight p a =
      ∑ _a ∈ nonidentity V, p / ((4 : ℝ)^Fintype.card V - 1) :=
    sum_congr rfl fun a ha => if_neg (mem_erase.mp ha).1
  change (∑ a ∈ nonidentity V, pauliWeight p a) + _ = _
  rw [he,sum_const,nonidentity_card,nsmul_eq_mul,Nat.cast_sub hn]
  push_cast
  rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne',pauliWeight,if_pos rfl]
  ring

omit [DecidableEq V] [Fintype E] in
theorem register_star (a : Word V) : star (registerPauli (E := E) a) = registerPauli a := by
  have h (x y : Config V) : star (wordMatrix a y x) = wordMatrix a x y :=
    congrArg (fun A : Mat (Config V) => A x y) (word_star a)
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [registerPauli,Matrix.star_apply,Matrix.kronecker_apply,StarMul.star_mul,h,
    Matrix.one_apply]
  split_ifs <;> simp_all

theorem register_involution (a : Word V) :
    registerPauli (E := E) a * registerPauli a = 1 := by
  rw [registerPauli,← Matrix.mul_kronecker_mul,word_involution,one_mul,one_kronecker_one]

def pauliKraus (p : ℝ) (a : Word V) : Mat (Config V × E) :=
  (Real.sqrt (pauliWeight p a) : ℂ) • registerPauli a

omit [DecidableEq V] [Fintype E] in
theorem pauliKraus_star (p : ℝ) (a : Word V) :
    star (pauliKraus (E := E) p a) = pauliKraus p a := by
  simp only [pauliKraus,star_smul,Complex.star_def,Complex.conj_ofReal,register_star]

omit [DecidableEq V] in
private theorem root_weight {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) (a : Word V) :
    (Real.sqrt (pauliWeight p a) : ℂ) * (Real.sqrt (pauliWeight p a) : ℂ) = pauliWeight p a := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (pauliWeight_nonneg h a)]

theorem kraus_complete [Nonempty V] {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) :
    (∑ a : Word V, star (pauliKraus (E := E) p a) * pauliKraus p a) = 1 := by
  simp only [pauliKraus_star]
  simp only [pauliKraus,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_weight h,
    register_involution,← Finset.sum_smul,← Complex.ofReal_sum,pauliWeight_sum,
    Complex.ofReal_one,one_smul]

theorem kraus_channel {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) (ρ : Mat (Config V × E)) :
    (∑ a : Word V, pauliKraus p a * ρ * star (pauliKraus p a)) = pauliFaults p ρ := by
  simp only [pauliKraus_star]
  simp only [pauliKraus,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_weight h]
  rw [← sum_erase_add _ _ (mem_univ (fun _ : V => (0 : PLabel))),add_comm,pauliFaults]
  congr 1
  · have hz : registerPauli (E := E) (fun _ : V => 0) = 1 := by
      rw [registerPauli, word_zero, one_kronecker_one]
    simp [pauliWeight,hz]
  · rw [Finset.smul_sum]
    exact sum_congr rfl fun a ha => by simp [pauliWeight,(mem_erase.mp ha).1]

theorem fault_trace [Nonempty V] {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1)
    (ρ : Mat (Config V × E)) : (pauliFaults p ρ).trace = ρ.trace := by
  rw [← kraus_channel h,Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle _ ρ _]
  rw [← Matrix.trace_sum,← Finset.sum_mul,kraus_complete h,one_mul]

end
end Paper.Empirical
