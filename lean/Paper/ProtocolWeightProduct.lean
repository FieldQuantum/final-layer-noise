import Paper.ProtocolWeightMean

/-!
# SM S9. Independent choices in separate patches

Every patch has its own alphabet, list of conditional trajectories
and total weight. For products of local tests the corrected mean
factors into the corresponding one-patch means.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Multi

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
open Paper.RouteEstimates
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {X : R → Type}
  [∀ r, Fintype (X r)] [∀ r, DecidableEq (X r)]
  (P : ∀ r, Plan (X r)) {B : ℕ}

abbrev Cache (X : R → Type) (B : ℕ) := ∀ r, Fin B → X r

def caches (B : ℕ) : Cache X B → ℝ := product (fun r => (P r).cache B)

def choose (t : Cache X B) : (R → Branch B) → ℝ :=
  product (fun r => (P r).prob (t r))

def selected (t : Cache X B) (b : R → Branch B) (r : R) := (P r).select (t r) (b r)

def collapsed (x : ∀ r, X r) (r : R) := (P r).collapse (x r)

def scale (t : Cache X B) : ℝ := ∏ r, (P r).W (t r)

def original := product (fun r => (P r).p)

theorem caches_sum (B : ℕ) : ∑ t, caches P B t = 1 :=
  sum_product fun r => (P r).cache_sum B

omit [DecidableEq R] in
theorem caches_nonneg (t : Cache X B) : 0 ≤ caches P B t :=
  nonneg_product (fun r => (P r).cache_nonneg) t

theorem choose_sum (t : Cache X B) : ∑ b, choose P t b = 1 :=
  sum_product fun r => (P r).prob_sum (t r)

omit [DecidableEq R] in
theorem choose_nonneg (t : Cache X B) (b : R → Branch B) : 0 ≤ choose P t b :=
  nonneg_product (fun r => (P r).prob_nonneg (t r)) b

omit [DecidableEq R] in
theorem scale_pos (t : Cache X B) : 0 < scale P t :=
  prod_pos fun r _ => (P r).W_pos (t r)

theorem expected_scale (hB : 0 < B) : mean (caches P B) (scale P) = 1 := by
  refine (independent_product (fun r => (P r).cache B) (fun r => (P r).W)).trans ?_
  exact prod_eq_one fun r _ => (P r).expected_W hB

theorem product_test (hB : 0 < B) (f : ∀ r, X r → ℝ) :
    mean (caches P B) (fun t => scale P t *
      mean (choose P t) (fun b => ∏ r, f r (selected P t b r))) =
      mean (original P) (fun x => ∏ r, f r (collapsed P x r)) := by
  have he (t : Cache X B) :
      scale P t * mean (choose P t) (fun b => ∏ r, f r (selected P t b r)) =
        ∏ r, (P r).W (t r) * mean ((P r).prob (t r))
          (fun b => f r ((P r).select (t r) b)) := by
    rw [prod_mul_distrib]
    exact congrArg (scale P t * ·) (independent_product (fun r => (P r).prob (t r))
      (fun r b => f r ((P r).select (t r) b)))
  simp_rw [he]
  refine (independent_product (fun r => (P r).cache B)
    (fun r t => (P r).W t * mean ((P r).prob t) (fun b => f r ((P r).select t b)))).trans ?_
  refine Eq.trans ?_ (independent_product (fun r => (P r).p)
    (fun r x => f r ((P r).collapse x))).symm
  exact prod_congr rfl fun r _ => (P r).weighted_mean hB (f r)

end
end Paper.ProtocolWeight.Multi
