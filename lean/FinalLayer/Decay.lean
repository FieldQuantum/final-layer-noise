import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! S48–S49. F j s records j one-site deletions and s whole blocks. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

structure Comparison (F : ℕ → ℕ → ℝ) (m : ℕ) (A u v a b : ℝ) : Prop where
  whole : ∀ s ≤ m, F 0 s ≤ A * (u + v^s)
  single : ∀ j s, j+1+s ≤ m → F (j+1) s ≤ a * F j s + b * F j (s+1)

theorem iterate {F : ℕ → ℕ → ℝ} {m : ℕ} {A u v a b : ℝ}
    (H : Comparison F m A u v a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (j s : ℕ) (hs : j+s ≤ m) :
    F j s ≤ A * (u * (a+b)^j + v^s * (a+b*v)^j) := by
  induction j generalizing s with
  | zero => simpa using H.whole s (by omega)
  | succ j ih =>
    apply (H.single j s hs).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih s (by omega)) ha)
      (mul_le_mul_of_nonneg_left (ih (s+1) (by omega)) hb)).trans
    simp only [pow_succ]
    exact le_of_eq (by ring)

theorem choose_rates {β lam η₀ : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hη₀ : 0 < η₀) :
    let v := exp (-β)
    let r := (1+v)/2
    ∃ η κ : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 ∧ 0 < κ ∧
      1-η+η/r ≤ exp (lam/2) ∧ 1-η+(η/r)*v ≤ exp (-κ) := by
  intro v r
  have hv : v < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr : 0 < r := by unfold r v; positivity
  have hv' : v < r := by unfold r; linarith
  let η := min η₀ (min 1 (lam/2*r))
  have hp : 0 < η := by unfold η; positivity
  have hb : η ≤ min 1 (lam/2*r) := min_le_right _ _
  let κ := η * (1-v/r)
  have hk : 0 < κ := mul_pos hp (sub_pos.mpr ((div_lt_one hr).mpr hv'))
  refine ⟨η, κ, hp, min_le_left _ _, hb.trans (min_le_left _ _), hk, ?_, ?_⟩
  · have hf : η/r ≤ lam/2 := (div_le_iff₀ hr).mpr (hb.trans (min_le_right _ _))
    linarith [add_one_le_exp (lam/2)]
  · apply le_trans _ (add_one_le_exp (-κ))
    unfold κ
    exact le_of_eq (by ring)

theorem random_sites {F : ℕ → ℕ → ℝ} {m w : ℕ} {A lam v a b κ : ℝ}
    (H : Comparison F m A (exp (-lam*w)) v a b)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hlam : 0 ≤ lam) (hw : m ≤ w) (hg : a+b ≤ exp (lam/2)) (hd : a+b*v ≤ exp (-κ)) :
    F m 0 ≤ A * (exp (-(lam/2)*w) + exp (-κ*m)) := by
  have hm : (m:ℝ) ≤ w := by exact_mod_cast hw
  have hi := iterate H ha hb m 0 (by omega)
  rw [pow_zero, one_mul] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA)
  · refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg ha hb) hg m) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hm hlam]
  · refine (pow_le_pow_left₀ (by positivity) hd m).trans ?_
    rw [← exp_nat_mul, mul_comm (m : ℝ)]

theorem block_to_site {β lam η₀ : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hη₀ : 0 < η₀) :
    let r := (1+exp (-β))/2
    ∃ η κ : ℝ, 0 < η ∧ η ≤ η₀ ∧ 0 < κ ∧
      ∀ (A : ℝ) (m w : ℕ) (F : ℕ → ℕ → ℝ), 0 ≤ A → m ≤ w →
        Comparison F m A (exp (-lam*w)) (exp (-β)) (1-η) (η/r) →
        F m 0 ≤ A * (exp (-(lam/2)*w) + exp (-κ*m)) := by
  obtain ⟨η, κ, hη, hη', h₁, hκ, hg, hd⟩ := choose_rates hβ hlam hη₀
  refine ⟨η, κ, hη, hη', hκ, ?_⟩
  intro A m w F hA hw H
  exact random_sites H hA (by linarith) (by positivity) (exp_pos _).le hlam.le hw hg hd

end
end FinalLayer
