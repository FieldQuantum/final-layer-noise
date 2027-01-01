import Paper.DepthCountChecks
import Paper.DepthProofUpdate
import Paper.DepthProofReverse

/-!
# Local coin laws for the potential estimate in SM S11

Each of the four assignments to the two coins is retained, even if one
coin is unused. The final count then has two assignments for each value
in the fair cases, for both signs of the potential increment.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Connector

open Real Finset

def terminal (g : Connector) (u : Bits) :=
  count g.observed (update g.gates.1 g.left u.1) (update g.gates.2 g.right u.2)

def frequency (g : Connector) (a : ℤ) := (univ.filter fun u => g.terminal u = a).card

abbrev fairValues (g : Connector) (a b : ℤ) : Prop :=
  g.frequency a = 2 ∧ g.frequency b = 2 ∧ ∀ u, g.terminal u = a ∨ g.terminal u = b

theorem final_counts (g : Connector) (hv : g.valid) :
    let initial := count g.observed g.left g.right
    (g.observed = (true,true) → g.charge = 1 → initial = 1 ∧ g.fairValues 0 2) ∧
    (g.observed = (true,true) → g.charge = 2 → (initial = 0 ∨ initial = 2) ∧
       g.fairValues 0 2) ∧
    (g.observed.1 ≠ g.observed.2 → 0 < g.charge → (initial = 0 ∨ initial = 1) ∧
       g.fairValues 0 1) ∧
    (g.charge = 0 ∨ g.observed = (false,false) → ∀ u, g.terminal u = initial) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    rcases g with ⟨⟨ga,gb⟩,⟨sa,sb⟩,⟨a,b⟩,⟨c,d⟩⟩
    revert hv a b c d
    unfold valid
    cases ga <;> cases gb <;> cases sa <;> cases sb <;> decide +kernel

theorem average {g : Connector} {a b : ℤ} (hab : a ≠ b) (h : g.fairValues a b)
    (f : ℤ → ℝ) : ∑ u, f (g.terminal u) / 4 = (f a + f b) / 2 := by
  have he (u : Bits) : f (g.terminal u) / 4 =
      (if g.terminal u = a then f a / 4 else 0) +
      (if g.terminal u = b then f b / 4 else 0) := by
    rcases h.2.2 u with hu|hu <;> simp [hu,hab,Ne.symm hab]
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const]
  have ha := h.1
  have hb := h.2.1
  unfold frequency at ha hb
  rw [ha,hb]
  norm_num
  ring

theorem one_unequal (g : Connector) (hv : g.valid) (h : g.observed = (true,true))
    (hg : g.charge = 1) (p : Bool) (z : ℝ) :
    g.moment p z = fairMoment (-(2*z)) := by
  obtain ⟨hi,hf⟩ := (final_counts g hv).1 h hg
  let f : ℤ → ℝ := fun a =>
    exp (z * (((if p then a - count g.observed g.left g.right
      else -(a - count g.observed g.left g.right) : ℤ) : ℝ) - g.charge))
  change ∑ u, f (g.terminal u) / 4 = _
  rw [average (by decide) hf]
  cases p <;> norm_num [f,hg,hi,fairMoment] <;> ring_nf

theorem single_edge_bounds {z : ℝ} (hz : 0 ≤ z) :
    (1+exp (-z))/2 ≤ √((1+exp (-(2*z)))/2) ∧
    exp (-z) ≤ √((1+exp (-(2*z)))/2) := by
  have hu : exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  rw [show -(2*z) = -z + -z by ring,Real.exp_add]
  have hp : 0 ≤ (1+exp (-z)*exp (-z))/2 := by positivity
  constructor <;> apply le_of_sq_le_sq _ (Real.sqrt_nonneg _) <;> rw [Real.sq_sqrt hp]
  · nlinarith only [sq_nonneg (1-exp (-z))]
  · nlinarith only [hu,exp_pos (-z)]

end Paper.DepthCount.Connector

namespace Paper.DepthCount

open Finset Real

theorem moment_CS {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∑ k, w k * exp (X k + Y k) ≤
      √(∑ k, w k * exp (2 * X k)) * √(∑ k, w k * exp (2 * Y k)) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ
    (fun k => √(w k) * exp (X k)) (fun k => √(w k) * exp (Y k))
  have he (k : Ω) : √(w k) * exp (X k) * (√(w k) * exp (Y k)) =
      w k * exp (X k + Y k) := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hw k),Real.exp_add]
  have hf (k : Ω) (x : ℝ) : (√(w k) * exp x)^2 = w k * exp (2*x) := by
    rw [mul_pow,Real.sq_sqrt (hw k),two_mul,Real.exp_add,sq]
  simp_rw [he,hf] at hc
  have hn (Z : Ω → ℝ) : 0 ≤ ∑ k, w k * exp (2*Z k) :=
    sum_nonneg fun k _ => mul_nonneg (hw k) (exp_pos _).le
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (hn X),Real.sq_sqrt (hn Y)]
  exact hc

theorem perpendicular_power {Ω : Type*} [Fintype Ω] {w X : Ω → ℝ} {m : ℕ}
    (h : Perpendicular w X m) {z : ℝ} (hz : 0 ≤ z) :
    ∑ k, w k * exp (z * (X k - m)) ≤ ((1+exp (-(2*z)))/2)^((m:ℝ)/2) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < (1+exp (-(2*z)))/2),
    show log ((1+exp (-(2*z)))/2) * ((m:ℝ)/2) =
      m * log (fairMoment (-(2*z))) / 2 by unfold fairMoment; ring]
  exact perpendicular_moment h hz

end Paper.DepthCount

namespace Paper.DepthProof

open DepthGeometry SwapScheduleConcrete FinalLayer DepthNumbers Real

/-- Disagreement counts on the fixed core at the end of the three
initial backward updates, for every assignment of their gate coins. -/
theorem after_three {σ : ℕ → Fin 4} (hσ : Cyclic σ)
    {R U V W : Labels} (hu : R ⊆ U) (hv : R ⊆ V)
    {es fs gs : List Edge} (he : IsLayer U (σ 1) es)
    (hf : IsLayer V (σ 2) fs) (hg : IsLayer W (σ 3) gs)
    (S : Labels) (x y z : Edge → Bool) :
    let S₁ := run es x S
    let S₂ := run fs y S₁
    let S₃ := run gs z S₂
    let m₂ := (charge fs S₁:ℝ)
    let m₃ := (charge gs S₂:ℝ)
    count R S₃ (σ 6) ≤ m₃ ∧ count R S₃ (σ 5) ≤ m₂ + m₃ ∧
      potential σ 3 R S₃ ≤ m₂ + 2*m₃ := by
  intro S₁ S₂ S₃ m₂ m₃
  have h₁ : count R S₁ (σ 1) = 0 := count_aligned (aligned_subset hu (he.run_aligned x S))
  have h₂ : count R S₂ (σ 2) = 0 := count_aligned (aligned_subset hv (hf.run_aligned y S₁))
  have h₃ : count R S₃ (σ 6) ≤ m₃ := by
    rw [show σ 6 = σ 2 from CycleCircuit.period_four hσ 2]
    exact (hg.serial.change_bound z S₂ R (σ 2)).trans (by rw [h₂,zero_add])
  have h₄ : count R S₃ (σ 5) ≤ m₂ + m₃ := by
    rw [show σ 5 = σ 1 from CycleCircuit.period_four hσ 1]
    exact (hg.serial.change_bound z S₂ R (σ 1)).trans (add_le_add_right
      ((hf.serial.change_bound y S₁ R (σ 1)).trans (by rw [h₁,zero_add])) _)
  refine ⟨h₃,h₄,?_⟩
  have hm : 0 ≤ m₂ := Nat.cast_nonneg _
  unfold potential
  cases hk : kind σ 3 <;> simp only [DepthCount.Step.phi] <;>
    linarith only [h₃,h₄,hm,count_nonneg R S₃ (σ 4),count_nonneg R S₃ (σ 5)]

theorem initial_loss {m₁ m₂ m₃ : ℕ} {F : ℝ}
    (hF : F ≤ (m₂:ℝ) + 2*(m₃:ℝ)) :
    loss m₁ * loss m₂ * loss m₃ * exp ((κ:ℝ)*F) ≤ 1 := by
  have hk := DepthCount.twice_kappa_lt
  have h₀ := Paper.DepthProof.kappa_pos
  rw [loss,loss,loss,← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  linarith only [mul_nonneg (show 0 ≤ log (5/4) by linarith) (Nat.cast_nonneg (α := ℝ) m₁),
    mul_le_mul_of_nonneg_right (by linarith only [hk,h₀] : (κ:ℝ) ≤ log (5/4))
      (Nat.cast_nonneg (α := ℝ) m₂),
    mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α := ℝ) m₃),
    mul_le_mul_of_nonneg_left hF h₀.le]

end Paper.DepthProof
