import Paper.ProtocolWeightReported

/-!
# SM S9. Reindexing the common shots by patch

Independent shot rows with independent patch coordinates can equally
be indexed as one independent array per patch. This is conditional
on the lists, which are held fixed throughout the shot batch.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Coupled

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
open Paper.RouteEstimates
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {Y : R → Type}
  [∀ r, Fintype (Y r)] {N : ℕ}

def transpose (Y : R → Type) (N : ℕ) :
    (∀ r, Fin N → Y r) ≃ (Fin N → ∀ r, Y r) where
  toFun x j r := x r j
  invFun x r j := x j r
  left_inv _ := rfl
  right_inv _ := rfl

theorem iid_product (q : ∀ r, Y r → ℝ) (f : ∀ r, (Fin N → Y r) → ℝ) :
    mean (iid (product q)) (fun x => ∏ r, f r (fun j => x j r)) =
      ∏ r, mean (iid (q r)) (f r) := by
  refine Eq.trans ?_ (independent_product (fun r => iid (q r)) f)
  rw [mean,← Equiv.sum_comp (transpose Y N),mean]
  refine sum_congr rfl fun t _ => ?_
  unfold iid product
  rw [prod_comm]
  rfl

theorem projection {Z : Type} [Fintype Z] [∀ r, DecidableEq (Y r)]
    (p : Z → ℝ) (q : ∀ r, Y r → ℝ) (π : Z → ∀ r, Y r)
    (h : ∀ g, mean p (fun z => g (π z)) = mean (product q) g)
    (f : ∀ r, (Fin N → Y r) → ℝ) :
    mean (iid p) (fun z => ∏ r, f r (fun j => π (z j) r)) =
      ∏ r, mean (iid (q r)) (f r) := by
  refine Eq.trans ?_ (iid_product q f)
  exact Distance.image_mean (fun _ : Fin N => p) (fun _ => product q)
    (fun _ => π) (fun _ => h) (fun x => ∏ r, f r (fun j => x j r))

end
end Paper.ProtocolWeight.Coupled
