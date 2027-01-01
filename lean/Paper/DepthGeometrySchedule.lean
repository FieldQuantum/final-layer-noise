import Paper.DepthGeometry
import Mathlib.Data.Nat.Dist

/-!
# Anisotropic propagation bounds for the four matchings
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


/-- The horizontal matchings have fixed first coordinate.
The vertical matchings have fixed second coordinate. -/
def fixedAxis (m : Fin 4) : Bool := decide (m.val < 2)

/-- Agreement after the preceding matching. -/
def Aligned (V S : Finset Point) (m : Fin 4) : Prop :=
  ∀ p ∈ V, inc (fixedAxis m) p ∈ V →
    coord (!(fixedAxis m)) p % 2 = m.val % 2 →
    (p ∈ S ↔ inc (fixedAxis m) p ∈ S)

def step (m : Fin 4) (b : Bool) : ℕ := if b = fixedAxis m then 0 else 1

def remaining (σ : ℕ → Fin 4) (d t : ℕ) (b : Bool) : ℕ :=
  ∑ i ∈ Ico t d, step (σ i) b

def Reach (a : Bool → ℕ) (p q : Point) : Prop :=
  ∀ b, Nat.dist (coord b p) (coord b q) ≤ a b

theorem Reach.refl (a : Bool → ℕ) (p : Point) : Reach a p p := by
  intro b
  simp [Nat.dist]

theorem Reach.symm {a : Bool → ℕ} {p q : Point} (h : Reach a p q) : Reach a q p := by
  intro b
  rw [Nat.dist_comm]
  exact h b

theorem Reach.trans {a a' : Bool → ℕ} {p q r : Point} (h : Reach a p q)
    (h' : Reach a' q r) : Reach (a + a') p r := by
  intro b
  exact (Nat.dist.triangle_inequality _ (coord b q) _).trans (Nat.add_le_add (h b) (h' b))

theorem Reach.mono {a a' : Bool → ℕ} {p q : Point} (h : Reach a p q)
    (hle : ∀ b, a b ≤ a' b) : Reach a' p q :=
  fun b => (h b).trans (hle b)

theorem remaining_step (σ : ℕ → Fin 4) {d t : ℕ} (ht : t < d) :
    remaining σ d t = remaining σ d (t+1) + step (σ t) := by
  funext b
  simp only [remaining, Pi.add_apply, sum_eq_sum_Ico_succ_bot ht, add_comm]

@[simp] theorem remaining_end (σ : ℕ → Fin 4) (d : ℕ) : remaining σ d d = 0 := by
  funext b
  simp [remaining]

theorem step_le (m : Fin 4) (b : Bool) : step m b ≤ 1 := by
  unfold step
  split <;> omega

theorem fixed_reach (m : Fin 4) (p : Point) :
    Reach (step m) p (inc (fixedAxis m) p) := by
  intro b
  by_cases h : b = fixedAxis m
  · subst b
    simp [Nat.dist]
  have he : b = !(fixedAxis m) := by
    exact Bool.eq_not_of_ne h
  rw [he, coord_inc_other]
  simp [step, Nat.dist]


end

end Paper.DepthGeometry
