import Paper.SquareFarContrast
import Paper.SquareFarRows

/-!
# S6. A vanishing change in every row can coexist with a large joint change

At a logarithmic loss budget, an identity circuit almost surely has at
least one changed bit. Yet every marginal on at most one row's worth of
sites has vanishing perturbation. This is a pointwise example.
-/

set_option autoImplicit false
namespace Paper.SquareFar
open Finset Real FinalLayer Paper.Circuit
open Filter Topology Asymptotics
noncomputable section

variable {L d : ℕ} {γ K : ℝ}

theorem identity_state (L d : ℕ) : circuitState L d 1 = ketZero (Site L) :=
  Scheduled.identity_state CycleCircuit.standard L d

theorem identity_probability (L d : ℕ) (x : Site L → Bool) :
    circuitBorn L d 1 x = if x = (fun _ => false) then 1 else 0 :=
  Scheduled.identity_probability CycleCircuit.standard L d x

def jointChange (L d : ℕ) (γ : ℝ) : ℝ :=
  tv (circuitBorn L d 1) (depol γ (circuitBorn L d 1))

theorem joint_identity (L d : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    jointChange L d γ = 1 - (1-γ/2)^(L^2) := by
  let z := fun _ : Site L => false
  have hz : depol γ (circuitBorn L d 1) z = (1-γ/2)^(L^2) := by
    simp [depol, push, identity_probability, z, depBit_eq, Site, sq]
  have hu : (1-γ/2)^(L^2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ho := tv_overlap (circuitBorn_sum L d 1) (depol_sum γ (circuitBorn_sum L d 1))
  rw [sum_eq_single z] at ho
  · rw [hz, identity_probability, if_pos (rfl : z = _), min_eq_right hu] at ho
    unfold jointChange
    linarith
  · intro x _ hx
    rw [identity_probability, if_neg hx]
    exact min_eq_left (depol_nonneg h0 h1 (circuitBorn_nonneg L d 1) _)
  · exact fun h => (h (mem_univ _)).elim

theorem unchanged_bound {n : ℕ} (hn : 1 ≤ n) (h : logRate K n ≤ 1) :
    (1-logRate K n/2)^n ≤ exp (-(K/2) * log n) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ exp (-(logRate K n/2)) ^ n :=
      pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) _
    _ = _ := by
      rw [← exp_nat_mul, logRate]
      congr 1
      field_simp
      ring

theorem jointChange_limit (hK : 0 < K) (D : ℕ → ℕ) :
    Tendsto (fun L : ℕ => jointChange L (D L) (logRate K (L^2))) atTop (𝓝 1) := by
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hl : Tendsto (fun L : ℕ => log (↑(L^2) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hs)
  have he : Tendsto (fun L : ℕ => exp (-(K/2) * log (↑(L^2) : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hK)))
  have hz : Tendsto (fun L : ℕ => (1-logRate K (L^2)/2)^(L^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards [hs.eventually ((logRate_zero K).eventually_le_const zero_lt_one)]
        with L hL
      exact pow_nonneg (by linarith) _
    · filter_upwards [hs.eventually ((logRate_zero K).eventually_le_const zero_lt_one),
        hs.eventually (eventually_ge_atTop 1)] with L hL hn
      exact unchanged_bound hn hL
  rw [← sub_zero (1:ℝ)]
  refine (hz.const_sub 1).congr' ?_
  filter_upwards [hs.eventually ((logRate_zero K).eventually_le_const zero_lt_one),
    hs.eventually (eventually_ge_atTop 1)] with L hL hn
  exact (joint_identity L (D L) (logRate_nonneg hK.le hn) hL).symm

/-- The row condition holds for every prescribed sequence of sets, while the
joint variation converges to one on exactly the same identity circuits. -/
theorem rows_and_joint (hK : 0 < K) (D : ℕ → ℕ) :
    (∀ A : ∀ L, Finset (Site L), (∀ᶠ L in atTop, (A L).card ≤ L) →
      Tendsto (fun L : ℕ => marginalError (logRate K (L^2))
        (1 : Gates L (D L)) (A L)) atTop (𝓝 0)) ∧
    Tendsto (fun L : ℕ => jointChange L (D L) (logRate K (L^2))) atTop (𝓝 1) := by
  refine ⟨?_,jointChange_limit hK D⟩
  intro A hA
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ logRate K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact logRate_nonneg hK.le hn
  have hg : logRate K =O[atTop] (fun n : ℕ => log n / (n : ℝ)) := by
    simpa only [logRate, ← mul_div_assoc] using
      (isBigO_refl (fun n : ℕ => log n / (n:ℝ)) atTop).const_mul_left K
  exact row_log_limit hg h0 (fun L => (1 : Gates L (D L))) A hA

end
end Paper.SquareFar
