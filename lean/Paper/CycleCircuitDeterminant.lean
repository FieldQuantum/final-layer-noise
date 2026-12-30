import Paper.CycleCircuitIncrement

/-!
# Single-reveal determinant bounds in both normalizations

The bit determinant uses the unnormalized joint law. Scaling the table by
the number of assignments of the two endpoints and the old record gives
the uniform average used in the support expansion.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Reveal
open Finset FinalLayer Paper.Sampler
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {p : (V → Bool) → ℝ}

/-- Mean absolute change in the conditional probability of outcome one. -/
def delta (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) : ℝ :=
  ∑ x, p x * |condBitOn p (insert j F) i x true - condBitOn p F i x true|

/-- Spin covariance averaged over records with Born weights. -/
def averageCov (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) : ℝ :=
  ∑ x, p x * |condCovOn p F i j x|

theorem spin_bit (p : (V → Bool) → ℝ) (A B : Finset V) (i : V) (x : V → Bool) :
    |condSpinOn p A i x - condSpinOn p B i x| =
      2 * |condBitOn p A i x true - condBitOn p B i x true| := by
  have he : condSpinOn p A i x - condSpinOn p B i x =
      -2 * (condBitOn p A i x true - condBitOn p B i x true) := by
    simp only [condSpinOn, condBitOn, bit, ite_true]
    ring
  rw [he, abs_mul]
  norm_num

theorem averageCov_eq_spin (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    averageCov p F i j =
      ∑ x, p x * |condSpinOn p (insert j F) i x - condSpinOn p F i x| := by
  have H := revelation_history hp F i [j]
  have h : 0 < [j].length := by simp
  have he := reveal_l1 hp (H.reveals 0 h) (H.means 0 h.le) (H.means 1 h) (H.cov 0 h)
  rw [show insert j F = F ∪ {j} by ext; simp [or_comm]]
  simpa [averageCov] using he.symm

theorem averageCov_eq_delta (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    averageCov p F i j = 2 * delta p F i j := by
  rw [averageCov_eq_spin hp]
  unfold delta
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [spin_bit, mul_left_comm]

theorem averageCov_le_one (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (F : Finset V) (i j : V) : averageCov p F i j ≤ 1 := by
  rw [← hn]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (hp x) (covariance_le_one hp F i j x)

def record (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (z : ↥F → Bool) : Table :=
  joint p F i j (pad F z)

theorem averageCov_records (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) :
    averageCov p F i j =
      ∑ z : ↥F → Bool, marginalDist p F z * |condCovOn p F i j (pad F z)| := by
  unfold averageCov
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (↥F → Bool)))
    (g := Paper.Sampler.restrict F) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  have hr : univ.filter (fun x => Paper.Sampler.restrict F x = z) =
      univ.filter (agreeOn F (pad F z)) := by
    ext x
    rw [mem_filter, mem_filter, agreeOn_pad_iff Subset.rfl, funext_iff]
    rfl
  rw [hr]
  unfold marginalDist marginalOn
  rw [sum_mul]
  exact sum_congr rfl fun y hy => by rw [← condCovOn_congr (mem_filter.mp hy).2]

theorem averageCov_det (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    averageCov p F i j = ∑ z : ↥F → Bool,
      4 * |determinant (record p F i j z)| / total (record p F i j z) := by
  rw [averageCov_records]
  refine sum_congr rfl fun z _ => ?_
  unfold record marginalDist
  rw [← total_joint p F i j (pad F z), covariance, abs_div,
    abs_of_nonneg (sq_nonneg (total (joint p F i j (pad F z)))), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hm := marginalOn_nonneg hp F (pad F z)
  rw [← total_joint p F i j (pad F z)] at hm
  rcases hm.eq_or_lt with h | h
  · rw [← h, zero_mul, div_zero]
  · field_simp [h.ne']
    ring

theorem delta_det (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    delta p F i j = 2 * ∑ z : ↥F → Bool,
      |determinant (record p F i j z)| / marginalDist p F z := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [← averageCov_eq_delta hp, averageCov_det hp, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold record marginalDist
  rw [total_joint]
  ring

theorem remove (J : Table) (hJ : ∀ a b, 0 ≤ J a b) :
    2 * (|determinant J| / total J) ≤ Real.sqrt |determinant J| := by
  have h := remove_denominator (hJ false false) (hJ false true) (hJ true false) (hJ true true)
  change 4 * |determinant J| / total J ≤ Real.sqrt |16 * determinant J| / 2 at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16), Real.sqrt_mul (by norm_num),
    show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num), mul_div_assoc] at h
  linarith

/-- Main-text determinant estimate, valid even at null records. -/
theorem delta_le (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    delta p F i j ≤ ∑ z : ↥F → Bool, Real.sqrt |determinant (record p F i j z)| := by
  rw [delta_det hp, mul_sum]
  refine sum_le_sum fun z _ => ?_
  unfold marginalDist
  rw [← total_joint p F i j (pad F z)]
  exact remove _ (joint_nonneg hp _ _ _ _)


/-- The scaled record table in the two-copy expansion. -/
def scaled (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (z : ↥F → Bool) : Table :=
  fun a b => (2:ℝ)^(F.card+2) * record p F i j z a b

theorem scaled_total (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (z : ↥F → Bool) :
    total (scaled p F i j z) = (2:ℝ)^(F.card+2) * marginalDist p F z := by
  unfold marginalDist
  rw [← total_joint p F i j (pad F z)]
  unfold scaled record total mass
  ring

theorem scaled_det (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (z : ↥F → Bool) :
    determinant (scaled p F i j z) =
      (2:ℝ)^(2*(F.card+2)) * determinant (record p F i j z) := by
  rw [Nat.mul_comm, pow_mul]
  unfold determinant det4 scaled
  ring

theorem scaled_sqrt (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (z : ↥F → Bool) :
    Real.sqrt |determinant (scaled p F i j z)| =
      (2:ℝ)^(F.card+2) * Real.sqrt |determinant (record p F i j z)| := by
  rw [scaled_det, Nat.mul_comm, pow_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem scale_average (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) :
    (1/4:ℝ) * ((2:ℝ)^F.card)⁻¹ *
      (∑ z : ↥F → Bool, Real.sqrt |determinant (scaled p F i j z)|) =
        ∑ z : ↥F → Bool, Real.sqrt |determinant (record p F i j z)| := by
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [scaled_sqrt, pow_add]
  field_simp
  ring

/-- S3's uniform-record estimate, with the spin-normalization factor 1/2. -/
theorem scaled_bound (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    averageCov p F i j ≤ (1/2:ℝ) * ((2:ℝ)^F.card)⁻¹ *
      (∑ z : ↥F → Bool, Real.sqrt |determinant (scaled p F i j z)|) := by
  have h := delta_le hp F i j
  rw [← scale_average] at h
  rw [averageCov_eq_delta hp]
  linarith

theorem averageCov_scaled_det (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) :
    averageCov p F i j = ((2:ℝ)^F.card)⁻¹ * ∑ z : ↥F → Bool,
      |determinant (scaled p F i j z)| / total (scaled p F i j z) := by
  rw [averageCov_det hp, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [scaled_total, scaled_det, abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(F.card+2)))]
  unfold record marginalDist
  rw [total_joint, Nat.mul_comm, pow_mul, pow_add]
  by_cases hm : marginalOn p F (pad F z) = 0
  · simp [hm]
  · field_simp [hm]
    ring

end
end Paper.CycleCircuit.Reveal
