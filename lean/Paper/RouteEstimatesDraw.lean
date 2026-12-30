import Paper.RouteEstimatesPrefix

/-!
# SM S9. Drawing one fault record for every patch

Every patch has a separate list of conditional paths. On a draw, each
patch uses the clear path with its full-depth probability and otherwise
picks uniformly from its list. Averaging over the lists restores the
joint law, including for observables that do not factor over patches.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Draw

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
noncomputable section

section One

variable {Y : Type} [DecidableEq Y] [Fintype Y] {q : Y → ℝ} {a : Y} {n : ℕ}

def pick (q : Y → ℝ) (a : Y) (t : Fin n → Y) (y : Y) :=
  q a * (if a = y then 1 else 0) +
    (1 - q a) * empirical (fun x => if x = y then 1 else 0) t

omit [Fintype Y] in
theorem pick_nonneg (hq : ∀ y, 0 ≤ q y) (ha : q a < 1) (t : Fin n → Y) (y : Y) :
    0 ≤ pick q a t y :=
  add_nonneg (mul_nonneg (hq a) (by split <;> norm_num))
    (mul_nonneg (sub_nonneg.mpr ha.le) (div_nonneg
      (sum_nonneg fun _ _ => by dsimp only; split <;> norm_num) (by positivity)))

theorem pick_sum (q : Y → ℝ) (a : Y) (t : Fin n → Y) (hn : 0 < n) :
    ∑ y, pick q a t y = 1 := by
  have ht : ∑ y, empirical (fun x => if x = y then 1 else 0) t = (1:ℝ) := by
    unfold empirical
    rw [← sum_div,sum_comm]
    simp [show (n : ℝ) ≠ 0 by positivity]
  simp [pick,sum_add_distrib,← mul_sum,ht]

theorem pick_mass (hq : ∀ y, 0 ≤ q y) (sq : ∑ y, q y = 1) (ha : q a < 1)
    (hn : 0 < n) (y : Y) :
    mean (iid (except q a)) (fun t : Fin n → Y => pick q a t y) = q y :=
  (weighted_batch hq sq a ha (fun x => if x = y then 1 else 0) hn).trans (by simp [mean])

end One

variable {R : Type} [DecidableEq R] [Fintype R] {X : R → Type}
  [∀ r, DecidableEq (X r)] [∀ r, Fintype (X r)]
  {p : ∀ r, X r → ℝ} {z : ∀ r, X r} {n : ℕ}

abbrev Cache (X : R → Type) (n : ℕ) := ∀ r, Fin n → X r

def cache (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (n : ℕ) : Cache X n → ℝ :=
  product (fun r => iid (except (p r) (z r)))

def choose (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (t : Cache X n) : (∀ r, X r) → ℝ :=
  product (fun r => pick (p r) (z r) (t r))

theorem cache_sum (sp : ∀ r, ∑ x, p r x = 1) (hz : ∀ r, p r (z r) < 1) (n : ℕ) :
    ∑ t, cache p z n t = 1 :=
  sum_product fun r => iid_sum (except_sum (sp r) (hz r)) n

theorem choose_sum (p : ∀ r, X r → ℝ) (z : ∀ r, X r) (t : Cache X n) (hn : 0 < n) :
    ∑ x, choose p z t x = 1 :=
  sum_product fun r => pick_sum (p r) (z r) (t r) hn

theorem choose_mass (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (x : ∀ r, X r) :
    mean (cache p z n) (fun t => choose p z t x) = product p x := by
  refine (independent_product (fun r => iid (except (p r) (z r)))
    (fun r t => pick (p r) (z r) t (x r))).trans ?_
  exact prod_congr rfl fun r _ => pick_mass (hp r) (sp r) (hz r) hn (x r)

theorem choose_mean (hp : ∀ r x, 0 ≤ p r x) (sp : ∀ r, ∑ x, p r x = 1)
    (hz : ∀ r, p r (z r) < 1) (hn : 0 < n) (f : (∀ r, X r) → ℝ) :
    mean (cache p z n) (fun t => mean (choose p z t) f) = mean (product p) f := by
  simp only [mean,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    rw [← sum_mul]
    exact congrArg (· * f x) (choose_mass hp sp hz hn x)

end
end Paper.RouteEstimates.Draw
