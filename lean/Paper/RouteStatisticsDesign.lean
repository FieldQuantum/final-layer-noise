import Paper.RouteEstimatesCovariance
import Paper.EmpiricalScores

/-!
# SM S10. Circuit-level uncertainty with reused masks and records

A trial consists of a circuit and the complete data collected for it.
The squared standard error estimates the sum of between-circuit and
within-circuit variances divided by the number of independent circuits.
For independent arrays of masks and records evaluated on every pair,
the two main effects and their interaction have different denominators.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing Paper.RouteEstimates
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]
  {q : X → ℝ} {p : Y → ℝ} {K : X → Y → ℝ} {C B M : ℕ}

theorem joint_variance (sq : ∑ x, q x = 1) (sk : ∀ x, ∑ y, K x y = 1)
    (f : X → Y → ℝ) :
    variance (joint q K) (fun z => f z.1 z.2) =
      variance q (fun x => mean (K x) (f x)) + mean q (fun x => variance (K x) (f x)) := by
  simpa only [diagonal] using joint_covariance sq sk f f

/-- The circuit statistic can depend on a complete, internally correlated
batch. Only the outer draws are required to be independent and identical. -/
theorem circuit_variance (sq : ∑ x, q x = 1) (sk : ∀ x, ∑ y, K x y = 1)
    (f : X → Y → ℝ) (hc : 1 < C) :
    mean (iid (joint q K))
      (fun zs : Fin C → X × Y => circuitSE (fun z => f z.1 z.2) zs ^ 2) =
      (variance q (fun x => mean (K x) (f x)) +
        mean q (fun x => variance (K x) (f x))) / C := by
  rw [circuitSE_unbiased (joint_sum sq sk) _ hc, ← joint_variance sq sk f]
  exact empirical_variance (joint_sum sq sk) _ (by omega)

private theorem swap_mean (q : X → ℝ) (p : Y → ℝ) (f : X → Y → ℝ) :
    mean (joint q (fun _ => p)) (fun z => f z.1 z.2) =
      mean (joint p (fun _ => q)) (fun z => f z.2 z.1) := by
  simp only [mean, joint, Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (q _) (p _)]

private theorem swap_variance (q : X → ℝ) (p : Y → ℝ) (f : X → Y → ℝ) :
    variance (joint q (fun _ => p)) (fun z => f z.1 z.2) =
      variance (joint p (fun _ => q)) (fun z => f z.2 z.1) := by
  rw [variance, variance, swap_mean q p f]
  exact swap_mean q p (fun x y =>
    (f x y - mean (joint p (fun _ => q)) (fun z => f z.2 z.1)) ^ 2)

omit [Fintype X] in
private theorem mean_batch (p : Y → ℝ) (f : X → Y → ℝ) (b : Fin B → X) :
    mean p (fun y => empirical (fun x => f x y) b) =
      empirical (fun x => mean p (f x)) b := by
  simp only [empirical, mean, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]

omit [Fintype Y] in
private theorem mean_div (q : X → ℝ) (f : X → ℝ) (a : ℝ) :
    mean q (fun x => f x / a) = mean q f / a := by
  simp only [mean, ← mul_div_assoc, ← sum_div]

def crossedSample (f : X → Y → ℝ) (b : Fin B → X) (a : Fin M → Y) : ℝ :=
  empirical (fun y => empirical (fun x => f x y) b) a

def crossedVariance (q : X → ℝ) (p : Y → ℝ) (f : X → Y → ℝ) (B M : ℕ) : ℝ :=
  let v := variance (joint q (fun _ => p)) (fun z => f z.1 z.2)
  let vx := variance q (fun x => mean p (f x))
  let vy := variance p (fun y => mean q (fun x => f x y))
  vx / B + vy / M + (v - vx - vy) / ((B : ℝ) * M)

/-- B independent masks and M independent records give B times M entries
but the entries sharing one coordinate retain its variance component. -/
theorem crossed_variance (sq : ∑ x, q x = 1) (sp : ∑ y, p y = 1)
    (f : X → Y → ℝ) (hb : 0 < B) (hm : 0 < M) :
    variance (joint (iid q) (fun _ => iid p))
      (fun z : (Fin B → X) × (Fin M → Y) => crossedSample f z.1 z.2) =
      crossedVariance q p f B M := by
  let g := fun b : Fin B → X => fun y => empirical (fun x => f x y) b
  let vx := variance q (fun x => mean p (f x))
  let vy := variance p (fun y => mean q (fun x => f x y))
  let v := variance (joint q (fun _ => p)) (fun z => f z.1 z.2)
  have hv : v = vy + mean p (fun y => variance q (fun x => f x y)) := by
    unfold v vy
    rw [swap_variance q p f]
    exact joint_variance sp (fun _ => sq) (fun y x => f x y)
  have h₁ : variance (joint (iid q) (fun _ => p))
      (fun z : (Fin B → X) × Y => g z.1 z.2) =
      vx / B + mean (iid q) (fun b => variance p (g b)) := by
    rw [joint_variance (iid_sum sq B) (fun _ => sp) g]
    simp only [g, mean_batch, iid_variance sq hb, vx]
  have h₂ : variance (joint (iid q) (fun _ => p))
      (fun z : (Fin B → X) × Y => g z.1 z.2) =
      vy + (v - vy) / B := by
    rw [swap_variance (iid q) p g, joint_variance sp (fun _ => iid_sum sq B)
      (fun y b => g b y), hv, add_sub_cancel_left]
    simp only [g, empirical_mean sq _ hb, iid_variance sq hb, vy, mean_div]
  have h₃ : mean (iid q) (fun b => variance p (g b)) =
      vy + (v - vy) / B - vx / B := by linarith only [h₁, h₂]
  rw [joint_variance (iid_sum sq B) (fun _ => iid_sum sp M)
    (crossedSample (B := B) (M := M) f)]
  change variance (iid q) (fun b => mean (iid p)
      (fun a : Fin M → Y => empirical (g b) a)) +
    mean (iid q) (fun b => variance (iid p) (fun a : Fin M → Y => empirical (g b) a)) =
      vx / B + vy / M + (v - vx - vy) / ((B : ℝ) * M)
  simp only [empirical_mean sp _ hm, iid_variance sp hm, mean_div, h₃]
  have h₄ : variance (iid q) (fun b => mean p (g b)) = vx / B := by
    simp only [g, mean_batch, iid_variance sq hb, vx]
  rw [h₄]
  ring

end
end Paper.RouteStatistics
