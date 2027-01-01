import Paper.LiteralScale
import Paper.ReviewS8square
import Paper.ReviewS8squareDecay

/-!
# S8 and the discussion at a common loss rate

All TV distances are per circuit before integration. The same coefficient
A works for a window of width ceil(A log n) and A log n expected flags.
The finite-bit program uses its computable integer width and its own
dyadic request rule, at a specified inverse-power accuracy.
-/

set_option autoImplicit false
namespace Paper.ReviewS8square
open Finset Real Filter Topology MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.SquareFar (logRate logWindow logRate_zero logRate_nonneg logWindow_short
  admissibleRate admissibleRate_eq)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} {A C c a : ℝ}

def channel (A : ℝ) (n : ℕ) :=
  let γ := admissibleRate A n
  depolarizingChannel γ γ.property.1 γ.property.2

theorem channel_rate (A : ℝ) (n : ℕ) : gammaEff (channel A n) = admissibleRate A n :=
  (table1_depolarizing (admissibleRate A n).property.1 (admissibleRate A n).property.2).1

theorem rate_vanishes (hA : 0 ≤ A) :
    Tendsto (fun n => (admissibleRate A n : ℝ)) atTop (𝓝 0) :=
  (logRate_zero A).congr' ((admissibleRate_eq hA).mono fun _ h => h.symm)

theorem rate_at_size (hA : 0 ≤ A) :
    ∀ᶠ L : ℕ in atTop, (admissibleRate A (L*L) : ℝ) = A * (log (↑(L*L):ℝ) / ↑(L*L)) := by
  have hs : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  filter_upwards [hs.eventually (admissibleRate_eq hA)] with L h
  rw [h,logRate,mul_div_assoc]

theorem mean_lost_count (hA : 0 ≤ A) :
    ∀ᶠ L : ℕ in atTop,
    (∑ S : Finset (Site L), maskWeight (admissibleRate A (L*L)) S * (S.card:ℝ)) =
      A * log (↑(L*L):ℝ) := by
  filter_upwards [eventually_ge_atTop 1,rate_at_size hA] with L hL h
  have hn : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  rw [OracleInput.mask_mean,show Fintype.card (Site L) = L*L by simp [Site],h,
    mul_left_comm, mul_div_cancel₀ _ hn.ne']

def ideal_error (σ : ℕ → Fin 4) (d : ℕ) (A : ℝ) (L : ℕ) : ℝ :=
  ∫ U, tv (noisyBorn (channel A (L*L)) (state σ L d (embed U)))
    (GroupAssembly.fillLaw (logWindow A L) (admissibleRate A (L*L)) (1/2)
      (born σ L d (embed U))) ∂productHaar (Index σ L d)

theorem ideal_error_zero (h : GroupAssembly.Scale σ d C c) (ha : 2/c ≤ A) :
    Tendsto (ideal_error σ d A) atTop (𝓝 0) := by
  have hA := (show 0 < 2/c from div_pos (by norm_num) h.pos).le.trans ha
  have hn : Tendsto (fun L : ℕ => (↑(L*L):ℝ)) atTop atTop := by
    simp only [← sq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht : Tendsto (fun L : ℕ => C*((↑(L*L):ℝ)⁻¹ + ((↑(L*L):ℝ)⁻¹)^2)) atTop
      (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using
      (hn.inv_tendsto_atTop.add (hn.inv_tendsto_atTop.pow 2)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => by unfold tv; positivity
  · filter_upwards [eventually_ge_atTop 1, logWindow_short hA, rate_at_size hA]
      with L hL hw hg
    let γ := admissibleRate A (L*L)
    refine (h.depolarized hL hw γ.property.1 γ.property.2).2.trans ?_
    rw [show (γ:ℝ) = logRate A (L*L) by rw [logRate,mul_div_assoc]; exact hg]
    exact mul_le_mul_of_nonneg_left (log_bound h.pos ha hL) (zero_le_one.trans h.large)

theorem comparison (hd : 550 ≤ d) (hσ : Cyclic σ) (T j : ℕ) (ha : 0 < a) :
    ∃ (K B q : ℕ) (A₀ : ℝ), 0 < K ∧ 0 < A₀ ∧ ∀ A ≥ A₀,
      Tendsto (fun n => (admissibleRate A n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ L : ℕ in atTop, (admissibleRate A (L*L) : ℝ) = A * (log (↑(L*L):ℝ) / ↑(L*L))) ∧
      Tendsto (fun L => SquareFar.Scheduled.meanTV σ L d (admissibleRate A (L*L)))
        atTop (𝓝 1) ∧
      Tendsto (ideal_error σ d A) atTop (𝓝 0) ∧
      ∀ᶠ L : ℕ in atTop, ∀ o : Queries σ L d,
        let N := channel A (L*L)
        let ε := (↑(L*L):ℝ)^(-a)
        Access T j N o ε → Sampled K B q N o ε := by
  obtain ⟨C,c,_,hc,h⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,B,q,A₁,hK,hA₁,H⟩ := inverse_power hd hσ T j ha
  refine ⟨K,B,q,max A₁ (2/c),hK,hA₁.trans_le (le_max_left _ _),?_⟩
  intro A hA
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hA
  have hp := hA₁.le.trans h₁
  refine ⟨rate_vanishes hp,rate_at_size hp,?_,ideal_error_zero (h hσ) h₂,?_⟩
  · simpa only [sq] using SquareFar.Scheduled.far_uniform_limit σ d
      (fun n => (admissibleRate A n : ℝ))
      (Eventually.of_forall fun n => (admissibleRate A n).property.1) (rate_vanishes hp)
  filter_upwards [eventually_ge_atTop 1,rate_at_size hp] with L hL hg
  intro o N ε ho
  apply H L N o hL ho
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  rw [channel_rate, hg]
  exact mul_le_mul_of_nonneg_right h₁ (div_nonneg (log_nonneg hn) (zero_le_one.trans hn))

end
end Paper.ReviewS8square
