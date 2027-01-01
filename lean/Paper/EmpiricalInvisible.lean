import Paper.EmpiricalPauliChannel
import Paper.CircuitDisintegration

/-!
# SM S9. Integrating out terminal I/Z faults

A final diagonal Pauli on any register preserves every computational
outcome, even in the presence of an entangled environment. We count this
stratum, compute its exact probability and give its weighted contribution
to an arbitrary statistic of the output probabilities.
-/

set_option autoImplicit false
namespace Paper.Empirical
open Finset FinalLayer Paper.CircuitDisintegration Paper.ObservableMean
open scoped Kronecker
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def diagonal (V : Type) [DecidableEq V] [Fintype V] : Finset (Word V) :=
  (univ : Finset (Finset V)).image wordZ

omit [Fintype V] in
theorem diagonal_injective : Function.Injective (wordZ (V := V)) := by
  intro A B h
  ext i
  have he := congrFun h i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp +decide [wordZ,ha,hb] at he ⊢

theorem diagonal_card : (diagonal V).card = 2 ^ Fintype.card V := by
  rw [diagonal,card_image_of_injective _ diagonal_injective,card_univ,Fintype.card_finset]

theorem diagonal_zero : (fun _ : V => (0 : PLabel)) ∈ diagonal V :=
  mem_image.mpr ⟨∅,mem_univ _,by funext i; simp [wordZ]⟩

theorem diagonal_mass (p : ℝ) :
    ∑ a ∈ diagonal V, pauliWeight p a =
      1-p + (2^Fintype.card V-1) * (p / (4^Fintype.card V-1)) := by
  let zero : Word V := fun _ => 0
  have hn : zero ∈ diagonal V := diagonal_zero
  have ht : (1 : ℕ) ≤ 2^Fintype.card V := Nat.one_le_pow _ _ (by norm_num)
  rw [← sum_erase_add _ _ hn,add_comm,show pauliWeight p zero = 1-p from if_pos rfl]
  congr 1
  have h : (∑ a ∈ (diagonal V).erase zero, pauliWeight p a) =
      ∑ _a ∈ (diagonal V).erase zero, p / ((4 : ℝ)^Fintype.card V-1) :=
    sum_congr rfl fun a ha => if_neg (mem_erase.mp ha).1
  rw [h,sum_const,nsmul_eq_mul,card_erase_of_mem hn,diagonal_card,Nat.cast_sub ht]
  norm_num

omit [Fintype E] in
theorem diagonal_off {a : Word V} (ha : a ∈ diagonal V)
    {x y : Config V × E} (hxy : x ≠ y) : registerPauli a x y = 0 := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp ha
  rw [registerPauli,Matrix.kronecker_apply,Matrix.one_apply]
  by_cases h : x.2 = y.2
  · have hn : x.1 ≠ y.1 := fun g => hxy (Prod.ext g h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hz (k l : Qubit) (h : k ≠ l) : pauli (wordZ A i) k l = 0 := by
      by_cases hA : i ∈ A <;> fin_cases k <;> fin_cases l <;>
        first | exact (h rfl).elim | simp [wordZ,hA,pauli]
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (hz _ _ hi)) _
  · simp [h]

theorem diagonal_preserves {a : Word V} (ha : a ∈ diagonal V)
    (ρ : Mat (Config V × E)) (x : Config V × E) :
    (registerPauli (E := E) a * ρ * registerPauli (E := E) a) x x = ρ x x := by
  let A := registerPauli (E := E) a
  have hm (B : Mat (Config V × E)) : (B * A) x x = B x x * A x x := by
    rw [Matrix.mul_apply,sum_eq_single x]
    · exact fun _ _ h => mul_eq_zero_of_right _ (diagonal_off ha h)
    · exact fun h => (h (mem_univ _)).elim
  have hn : (A * ρ) x x = A x x * ρ x x := by
    rw [Matrix.mul_apply,sum_eq_single x]
    · exact fun _ _ h => mul_eq_zero_of_left (diagonal_off ha (Ne.symm h)) _
    · exact fun h => (h (mem_univ _)).elim
  have hu : A x x * A x x = 1 := by
    rw [← hm A,show A * A = 1 from register_involution a,Matrix.one_apply_eq]
  change (A * ρ * A) x x = _
  rw [hm,hn,mul_right_comm,hu,one_mul]

def faultScore (ρ : Mat (Config V × E)) (f : ((Config V × E) → ℂ) → ℝ) (a : Word V) : ℝ :=
  f fun x => (registerPauli (E := E) a * ρ * registerPauli (E := E) a) x x

theorem invisible_stratum [Nonempty V] {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1)
    (ρ : Mat (Config V × E)) (f : ((Config V × E) → ℂ) → ℝ) :
    let a := 1-p + (2^Fintype.card V-1) * (p / (4^Fintype.card V-1))
    mean (pauliWeight p) (faultScore ρ f) = a * f (fun x => ρ x x) +
      (1-a) * ∑ b ∈ (diagonal V)ᶜ, pauliWeight p b * faultScore ρ f b / (1-a) := by
  have ht := stratified_mean (pauliWeight_nonneg h) (pauliWeight_sum p) (diagonal V)
    (faultScore ρ f) (f (fun x => ρ x x)) (fun _ hb =>
      congrArg f (funext fun x => diagonal_preserves hb ρ x))
  simpa only [diagonal_mass] using ht

end
end Paper.Empirical
