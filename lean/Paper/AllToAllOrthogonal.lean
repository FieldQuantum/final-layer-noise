import Paper.AllToAllEnsemble

/-! # Vanishing of the off-diagonal Pauli correlations

One local Pauli rotation suffices to reverse the sign of exactly one of
two different words. Absorbing that rotation into the final touching
gate proves orthogonality for the physical SU(4) ensemble. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary
noncomputable section

def pauliGate (a : PLabel) : Gate Qubit :=
  ⟨pauli a, by rw [unitary.mem_iff,pauli_star,pauli_sq]; exact ⟨rfl,rfl⟩⟩

def commSign (a b : PLabel) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

theorem commSign_mul (a b : PLabel) :
    pauli b * pauli a = (commSign a b : ℂ) • (pauli a * pauli b) := by
  unfold commSign
  split
  · rename_i h
    rcases h with rfl|rfl|rfl <;> simp [pauli_zero]
  · rename_i h
    simp only [not_or] at h
    rw [pauli_anti b a h.2.1 h.1 (Ne.symm h.2.2)]
    simp

theorem opposite_sign {a b : PLabel} (hn : a ≠ b) :
    ∃ c : PLabel, commSign c a * commSign c b = -1 := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨c,hc,_,hbc⟩ := third_label b
    exact ⟨c,by simp [commSign,hc,Ne.symm hn,Ne.symm hbc]⟩
  by_cases hb : b = 0
  · subst b
    obtain ⟨c,hc,_,hac⟩ := third_label a
    exact ⟨c,by simp [commSign,hc,ha,Ne.symm hac]⟩
  exact ⟨a,by simp [commSign,ha,hb,hn]⟩

section State
variable {V : Type} [DecidableEq V] [Fintype V]

def moment (ψ : State V) (p : Word V) : ℝ :=
  (form (reduced (pure ψ) (fun _ => 1)) p).re

theorem moment_inner (ψ : State V) (p : Word V) :
    moment ψ p = (innerState ψ (applyAllSingles (pauliGate ∘ p) ψ)).re := by
  unfold moment form innerState
  congr 1
  apply sum_congr rfl
  intro x _
  rw [applyAllSingles_apply,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [reduced,Matrix.of_apply,Fintype.sum_unique,pure,Complex.ofReal_one,mul_one,
    stringEntry,Function.comp_apply,pauliGate]
  ring

theorem continuous_moment (p : Word V) : Continuous (fun ψ : State V => moment ψ p) := by
  unfold moment form reduced
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
    continuous_finset_sum _ fun y _ => ?_)
  simp only [Matrix.of_apply,Fintype.sum_unique,pure,Complex.ofReal_one,mul_one]
  exact ((continuous_star.comp (continuous_apply x)).mul (continuous_apply y)).mul continuous_const

theorem all_inner (A : V → Gate Qubit) (ψ φ : State V) :
    innerState (applyAllSingles A ψ) (applyAllSingles A φ) = innerState ψ φ := by
  suffices ∀ (l : List V) (ψ φ : State V),
      innerState (applySingleList l A ψ) (applySingleList l A φ) = innerState ψ φ from
    this _ ψ φ
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro ψ φ
    exact (ih (applySingle x (A x) ψ) (applySingle x (A x) φ)).trans
      (applySingle_inner x (A x) ψ φ)

theorem all_compose (A B : V → Gate Qubit) (ψ : State V) :
    applyAllSingles A (applyAllSingles B ψ) = applyAllSingles (A * B) ψ := by
  funext x
  simp only [applyAllSingles_apply,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul]
  congr 1
  change _ = ∏ i, ((A i).val * (B i).val) (x i) (y i)
  simp only [Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]

def localPauli (v : V) (a : PLabel) (x : V) : Gate Qubit :=
  if x = v then pauliGate a else 1

theorem local_comm (v : V) (a : PLabel) (p : Word V) (ψ : State V) (x : Config V) :
    applyAllSingles (pauliGate ∘ p) (applyAllSingles (localPauli v a) ψ) x =
      (commSign a (p v) : ℂ) *
        applyAllSingles (localPauli v a) (applyAllSingles (pauliGate ∘ p) ψ) x := by
  rw [all_compose,all_compose,applyAllSingles_apply,applyAllSingles_apply,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ v)]
  conv_rhs => rhs; rw [← mul_prod_erase _ _ (mem_univ v)]
  rw [← mul_assoc]
  apply congrArg₂ (· * ·)
  · simp only [Pi.mul_apply,Function.comp_apply,localPauli,if_true,pauliGate]
    exact congrArg (fun B : Mat Qubit => B (x v) (y v)) (commSign_mul a (p v))
  · exact prod_congr rfl fun j hj => by simp [localPauli,(mem_erase.mp hj).1]

theorem moment_local (v : V) (a : PLabel) (p : Word V) (ψ : State V) :
    moment (applyAllSingles (localPauli v a) ψ) p = commSign a (p v) * moment ψ p := by
  have hm (c : ℝ) (z : ℂ) : ((c:ℂ) * z).re = c * z.re := by simp
  rw [moment_inner,moment_inner,← hm]
  congr 1
  conv_rhs => rhs; rw [← all_inner (localPauli v a)]
  unfold innerState
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [local_comm,mul_left_comm]

theorem moment_phase (es : List (V × V)) {U W : GateTable es} (hp : SamePhase W U)
    (p : Word V) : moment (state es W) p = moment (state es U) p := by
  obtain ⟨c,hc,he⟩ := state_phase es hp
  have he' : star c * c = 1 := by rw [Complex.star_def,Complex.conj_mul',hc]; norm_num
  rw [he]
  unfold moment
  congr 3
  ext x y
  simp only [reduced,Matrix.of_apply,Fintype.sum_unique,pure,Complex.ofReal_one,mul_one,
    StarMul.star_mul,mul_assoc,← mul_assoc (star c) c,he',one_mul]

/-- The product of the two word expectations has a real-valued integral
on both gate spaces. A fixed final single-site rotation is harmless. -/
theorem su_mixed_shift (es : List (V × V)) (p q : Word V) (A : GateTable es) :
    (∫ U, moment (state es (A * embed U)) p * moment (state es (A * embed U)) q
      ∂productHaar (Fin es.length)) =
    (∫ U : GateTable es, moment (state es U) p * moment (state es U) q
      ∂circuitHaar (Fin es.length)) := by
  let f (U : GateTable es) := moment (state es U) p * moment (state es U) q
  have hc : Continuous f :=
    ((continuous_moment p).mul (continuous_moment q)).comp (continuous_pi (continuous_state es))
  have hi : Integrable f (circuitHaar (Fin es.length)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (transfer hi (fun _ _ h => congrArg₂ (· * ·)
    (moment_phase es h p) (moment_phase es h q)) A).2

end State

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

theorem schedule_covers (hd : 0 < d) (σ : Schedule V d) (v : V) :
    (touchingIndices (edges σ) v).Nonempty := by
  obtain ⟨e,he,ht⟩ := (layer_perfect (σ ⟨0,hd⟩)).covers v (mem_univ _)
  have h : e ∈ edges σ := List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨⟨0,hd⟩,rfl⟩,mem_toList.mpr he⟩
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,ht.imp Eq.symm Eq.symm⟩⟩

/-- Exact mixed Pauli moment conditional on the matching schedule. -/
theorem schedule_mixed (hd : 0 < d) (σ : Schedule V d) (p q : Word V) :
    (∫ U, moment (state (edges σ) (embed U)) p * moment (state (edges σ) (embed U)) q
      ∂productHaar (Fin (edges σ).length)) =
      if p = q then expand (coeffs (edges σ)) p else 0 := by
  let es := edges σ
  have h₀ := su_mixed_shift es p q 1
  simp only [one_mul] at h₀
  rw [h₀]
  split
  · rename_i he
    subst q
    simp only [← sq]
    exact (haar_pauli_square es (proper_edges σ) p).trans
      (congrFun (zero_expand hd σ) p)
  rename_i hn
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  obtain ⟨a,ha⟩ := opposite_sign hv
  let B := localPauli v a
  let A := absorbFactor es (schedule_covers hd σ) B
  have hshift (U : GateTable es) : state es (A * U) = applyAllSingles B (state es U) :=
    (absorb_all_singles es (proper_edges σ) (schedule_covers hd σ) B U (ketZero V)).symm
  have h := su_mixed_shift es p q A
  simp only [hshift,B,moment_local] at h
  simp_rw [mul_mul_mul_comm (commSign a (p v)) _ (commSign a (q v)),ha] at h
  rw [integral_const_mul,h₀] at h
  linarith

theorem expectation_mixed (hd : 0 < d) (p q : Word V) :
    expectation d (fun ψ => moment ψ p * moment ψ q) =
      if p = q then expand (weights d) p else 0 := by
  unfold expectation
  simp_rw [schedule_mixed hd]
  split
  · rename_i he
    simp only [he,if_true]
    exact (linear_test d (fun H => swapCoeff H q)).symm
  · rename_i hn
    simp [hn,avg]

end
end Paper.AllToAll
