import Paper.ShellJointExpand

/-!
# Signed two-copy shell multipliers

A test acts on ordered pairs of Walsh supports, before taking an absolute
value or square root. Separable tests factor the signed determinant into its
four corner series. Both series use the same random parameter.
-/
set_option autoImplicit false
namespace Paper.ShellJoint

open Finset Real MeasureTheory FinalLayer
open scoped Classical
noncomputable section

variable {I Ω : Type*} [DecidableEq I] [Fintype I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}
  {i j : I} {G : SupportPair I → Prop}

def det (m : Ω → Finset I → ℝ) (i j : I) (G : SupportPair I → Prop) (u : Ω) : ℝ :=
  ∑ p : SupportPair I, (if G p then (1:ℝ) else 0) * kernel (m u) i j p

def charge (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (G : SupportPair I → Prop) : ℝ :=
  ∫ u, Real.sqrt |det m i j G u| ∂ν

theorem det_integrable (hf : FlipLaw ν m) (i j : I) (G : SupportPair I → Prop) :
    Integrable (fun u => Real.sqrt |det m i j G u|) ν := by
  have h : Statistic (det m i j G) :=
    stat_sum fun p => stat_mul (stat_const (if G p then (1:ℝ) else 0))
      (stat_mul (stat_mul (stat_mul (hf.bounded p.1) (hf.bounded p.2))
        (stat_const (walshSign i p.2))) (stat_const (walshSign j p.2 - walshSign j p.1)))
  obtain ⟨b,hb⟩ := h.bound
  apply bounded_int (Real.continuous_sqrt.measurable.comp (meas_abs h.meas)) (B := Real.sqrt b)
  intro u
  change |Real.sqrt (|det m i j G u|)| ≤ Real.sqrt b
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hb u)

private theorem det_triangle (hf : FlipLaw ν m) {P Q : SupportPair I → Prop}
    (he : ∀ u, Real.sqrt |det m i j G u| ≤
      Real.sqrt |det m i j P u| + Real.sqrt |det m i j Q u|) :
    charge ν m i j G ≤ charge ν m i j P + charge ν m i j Q := by
  have hi := det_integrable hf i j P
  have hj := det_integrable hf i j Q
  unfold charge
  rw [← integral_add hi hj]
  exact integral_mono (det_integrable hf i j G) (hi.add hj) he

theorem charge_signed (hf : FlipLaw ν m) (i j : I) : Signed (charge ν m i j) := by
  constructor
  · simp [charge, det]
  · intro P Q hd
    apply det_triangle hf
    intro u
    have he : det m i j (fun p => P p ∨ Q p) u = det m i j P u + det m i j Q u := by
      unfold det
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : P p
      · simp [hp, show ¬ Q p from hd p hp]
      · simp [hp]
    rw [he]
    exact root_triangle _ _
  · intro P Q
    apply det_triangle hf
    intro u
    have he : det m i j (fun p => P p ∧ ¬ Q p) u =
        det m i j P u - det m i j (fun p => P p ∧ Q p) u := by
      unfold det
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : P p <;> by_cases hq : Q p <;> simp [hp,hq]
    rw [he, sub_eq_add_neg]
    exact (root_triangle _ _).trans_eq (by rw [abs_neg])

/-- A single-copy support test in Walsh coordinates. -/
def pick (m : Ω → Finset I → ℝ) (P : Finset I → Prop) :=
  scaleCoeff m (fun S => if P S then 1 else 0)

theorem pick_contract (hf : FlipLaw ν m) {P R : Finset I → Prop}
    (Z : Finset I) (h : ∀ S, R S ↔ P S ∧ Disjoint Z S) :
    avgNorm ν (pick m R) ≤ avgNorm ν (pick m P) := by
  have he : pick m R = offCell (pick m P) Z := by
    funext u S
    by_cases hp : P S <;> by_cases hz : Disjoint Z S <;>
      simp [pick, offCell, scaleCoeff, h S, hp, hz]
  rw [he]
  exact off_contract (flip_scaled hf _) _

omit [MeasurableSpace Ω] in
theorem det_factor (m : Ω → Finset I → ℝ) (i j : I)
    (P Q : Finset I → Prop) (u : Ω) :
    det m i j (fun p => P p.1 ∧ Q p.2) u =
      series (pick m P) u *
        series (scaleCoeff (scaleCoeff (pick m Q) (walshSign i)) (walshSign j)) u -
      series (scaleCoeff (pick m P) (walshSign j)) u *
        series (scaleCoeff (pick m Q) (walshSign i)) u := by
  unfold det series
  rw [Fintype.sum_prod_type, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  by_cases ha : P A <;> by_cases hb : Q B <;> simp [pick, scaleCoeff, kernel, ha, hb]
  ring

private theorem endpoint (hf : FlipLaw ν m) {a : ℝ} (h : avgNorm ν m ≤ exp a) :
    EndBound ν (series m) a :=
  ⟨stat_int (flip_stat hf), h.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))⟩

/-- The two-copy cost uses the geometric mean of the two one-copy bounds.
No independence assumption between the copies is needed. -/
theorem charge_tensor (hf : FlipLaw ν m) (i j : I) {P Q : Finset I → Prop} {a b : ℝ}
    (hP : avgNorm ν (pick m P) ≤ exp a)
    (hQ : avgNorm ν (pick m Q) ≤ exp b) :
    charge ν m i j (fun p => P p.1 ∧ Q p.2) ≤ 8 * exp ((a+b)/2) := by
  have hfP : FlipLaw ν (pick m P) := flip_scaled hf _
  have hfQ : FlipLaw ν (pick m Q) := flip_scaled hf _
  have hfi := flip_scaled hfQ (walshSign i)
  have hPj := (sign_norm hfP j).le.trans hP
  have hQi := (sign_norm hfQ i).le.trans hQ
  have hQij := (sign_norm hfi j).le.trans hQi
  unfold charge
  simp_rw [det_factor]
  exact (pattern_cost (endpoint hfP hP) (endpoint (flip_scaled hfP _) hPj)
    (endpoint hfi hQi) (endpoint (flip_scaled hfi _) hQij)).2

omit [IsProbabilityMeasure ν] in
theorem charge_mark {X : Type*} [DecidableEq X] (ν : Measure Ω)
    (m : Ω → Finset I → ℝ) (i j : I) (W : Finset X) (B : Finset I → Finset X) :
    (∫ u, rootCost m i j (fun S => mark W (B S)) u ∂ν) =
    charge ν m i j (fun p => W ⊆ B (occupied p)) := by
  unfold charge rootCost det signedSum mark
  congr 1
  funext u
  congr 2
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : W ⊆ B (occupied p) <;> simp [hp]

end
end Paper.ShellJoint
