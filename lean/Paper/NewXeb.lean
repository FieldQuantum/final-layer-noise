import Paper.EmpiricalCalibration

/-!
# arXiv SM S10. Instance products, hardware comparisons and error bars

The twenty-instance mean is linear even for dependent records. Factoring
the expectation of a product within an instance requires the corresponding
patch law. A conditional TV score refers to the modeled laws. Two finite
examples separate it from both the TV of the averaged laws and hardware
mismatch.
-/

set_option autoImplicit false
namespace Paper.NewXeb

open Finset FinalLayer Paper.ObservableMean Paper.Empirical Paper.Empirical.Calibration
noncomputable section

private theorem record_mean {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (w : Ω → ℝ) (record : Ω → Y) (p f : Y → ℝ)
    (h : ∀ y, (∑ ω, if record ω = y then w ω else 0) = p y) :
    mean w (fun ω => f (record ω)) = mean p f := by
  unfold mean
  conv_rhs =>
    simp only [← h, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
  simp

/-- SM 2907–2921. For each of the twenty instances, the joint law of
the patch batches factors. Different instances may share randomness.
Within a patch only the mean of the empirical ideal probability is needed.
Both the patch alphabets and shot counts may vary. -/
theorem twenty_xeb_mean {Ω R : Type} [Fintype Ω] [Fintype R] [DecidableEq R]
    {X : Fin 20 → R → Type} [∀ i r, Fintype (X i r)] [∀ i r, DecidableEq (X i r)]
    (n m : Fin 20 → R → ℕ) (p q : ∀ i r, X i r → ℝ)
    (w : Ω → ℝ) (record : ∀ i : Fin 20, Ω → ∀ r, Fin (m i r) → X i r)
    (batch : ∀ i r, (Fin (m i r) → X i r) → ℝ)
    (hrecord : ∀ i z, (∑ ω, if record i ω = z then w ω else 0) =
      ∏ r, batch i r (z r))
    (hs : ∀ i r, ∑ xs, batch i r xs = 1)
    (he : ∀ i r, mean (batch i r) (fun xs => empirical (p i r) xs) =
      mean (q i r) (p i r)) :
    mean w (fun ω => twenty fun i => ∏ r, xeb (n i r) (p i r) (record i ω r)) =
      twenty (fun i => ∏ r, ((2 : ℝ) ^ n i r * mean (q i r) (p i r) - 1)) := by
  have h (i : Fin 20) :
      mean w (fun ω => ∏ r, xeb (n i r) (p i r) (record i ω r)) =
        ∏ r, ((2 : ℝ) ^ n i r * mean (q i r) (p i r) - 1) :=
    (record_mean w (record i) _ (fun zs => ∏ r, xeb (n i r) (p i r) (zs r))
      (hrecord i)).trans
        (patch_xeb_expectation (n i) (m i) (p i) (q i) (batch i) (hs i) (he i))
  unfold twenty
  conv_lhs =>
    simp only [mean, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
  exact congrArg (fun x : ℝ => x / 20) (sum_congr rfl fun i _ => h i)

/-- SM 2994–2997. A comparison to a hardware law H requires a separate
model discrepancy term. The absolute difference of the two discrepancies
is bounded by the mean conditional score, even with variable retained
alphabets and common stochastic readout. -/
theorem hardware_transfer {Ω Y : Type} [Fintype Ω] [Fintype Y]
    {Z : Ω → Type} [∀ a, Fintype (Z a)] {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    (P Q : ∀ a, Z a → ℝ) (hp : ∀ a z, 0 ≤ P a z) (hq : ∀ a z, 0 ≤ Q a z)
    (sp : ∀ a, ∑ z, P a z = 1) (sq : ∀ a, ∑ z, Q a z = 1)
    (K : ∀ a, Z a → Y → ℝ) (hK : ∀ a, Stochastic (K a)) (H : Y → ℝ) :
    let A := push w (fun a => push (P a) (K a))
    let B := push w (fun a => push (Q a) (K a))
    |tv H B - tv H A| ≤ mean w (fun a => mean (Q a) (shortfall (P a) (Q a))) := by
  intro A B
  have bound : tv A B ≤ _ := likelihood_mixture hw P Q hp hq sp sq K hK
  have symm : tv B A = tv A B := by
    unfold tv
    simp_rw [abs_sub_comm (B _) (A _)]
  rw [abs_le]
  constructor
  · linarith only [tv_triangle H B A, symm, bound]
  · linarith only [tv_triangle H A B, bound]

/-- Without further structure, mixing can erase the entire average
conditional distance. Given the latent fair bit, the two predictions
are opposite deterministic bits. Their averaged laws coincide. -/
theorem cancellation :
    ∃ (w : Bool → ℝ) (P Q : Bool → Bool → ℝ),
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ Stochastic P ∧ Stochastic Q ∧
      mean w (fun a => mean (Q a) (shortfall (P a) (Q a))) = 1 ∧
      tv (push w P) (push w Q) = 0 := by
  refine ⟨fun _ => 1/2, fun a b => if a = b then 1 else 0,
    fun a b => if a = b then 0 else 1, ?_⟩
  norm_num [Stochastic, mean, shortfall, push, tv, Fintype.sum_bool, Bool.forall_bool]

/-- Even a positive and exactly matching linear XEB score can coexist
with maximal TV from hardware. The ideal two-bit law assigns half its
mass to each of two strings. The model and sampler always return the
first, and the comparison device always returns the second. -/
theorem matching_xeb :
    ∃ p q H : Bool × Bool → ℝ,
      (∀ x, 0 ≤ p x ∧ 0 ≤ q x ∧ 0 ≤ H x) ∧
      (∑ x, p x = 1) ∧ (∑ x, q x = 1) ∧ (∑ x, H x = 1) ∧
      mean q (shortfall q q) = 0 ∧ tv q H = 1 ∧
      ∀ M : ℕ, 0 < M →
        mean (iid q) (fun xs : Fin M → Bool × Bool => xeb 2 p xs) = 1 ∧
        mean (iid H) (fun xs : Fin M → Bool × Bool => xeb 2 p xs) = 1 := by
  let p : Bool × Bool → ℝ := fun x => if x.1 then 0 else 1/2
  let q : Bool × Bool → ℝ := fun x => if x = (false, false) then 1 else 0
  let H : Bool × Bool → ℝ := fun x => if x = (false, true) then 1 else 0
  have sq : ∑ x, q x = 1 := by simp [q]
  have sh : ∑ x, H x = 1 := by simp [H]
  refine ⟨p, q, H, ?_, ?_, sq, sh, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> norm_num [p,q,H]
  · norm_num [p, Fintype.sum_prod_type, Fintype.sum_bool]
  · norm_num [q, mean, shortfall, Fintype.sum_prod_type, Fintype.sum_bool]
  · norm_num [q, H, tv, Fintype.sum_prod_type, Fintype.sum_bool]
  · intro M hM
    rw [xeb_iid 2 p sq hM, xeb_iid 2 p sh hM]
    norm_num [mean, p, q, H, Fintype.sum_prod_type, Fintype.sum_bool]

/-- SM 3008–3012. A systematic additive shift in all twenty instance
scores changes the reported mean by that shift, keeping its error bar
exactly unchanged. -/
theorem common_shift (v : Fin 20 → ℝ) (b : ℝ) :
    twenty (fun i => v i + b) = twenty v + b ∧
    circuitSE id (fun i => v i + b) = circuitSE id v := by
  have h : twenty (fun i => v i + b) = twenty v + b := by
    unfold twenty
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have e : empirical id (fun i => v i + b) = empirical id v + b := by
    simpa [empirical, twenty] using h
  refine ⟨h, ?_⟩
  simp only [circuitSE, e, id_eq, add_sub_add_right_eq_sub]

end
end Paper.NewXeb
