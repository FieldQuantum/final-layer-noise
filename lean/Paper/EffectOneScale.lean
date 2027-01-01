import Paper.EffectOne
import Paper.EffectMean
import Paper.EffectTableSamplerPolynomial

/-!
# One-site accuracy at the common scale

The one-site case uses the same word count and inverse accuracy as the
product-basis routine for larger lattices. The pointwise estimate requires
no lower bound on a channel parameter. The mean statement allows the
answers to depend on the input gates, since there are no gate coordinates.
-/

set_option autoImplicit false
namespace Paper.EffectOne
open MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CycleColumns Paper.EffectPrecision
open Paper.ReadoutSeeds (Seed)
open Paper.OracleInput (bits Valid)
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (productHaar embed)

variable {σ : ℕ → Fin 4} {d A b p m : ℕ} {ε : ℝ}
  {M : Site 1 → QubitChannel} {H : Site 1 → RawEffect}

theorem answers_mono {N : QubitChannel} {z : RawEffect} (h : RawEffect.Answers p N z)
    (hle : b ≤ p) : RawEffect.Answers b N z := by
  have hh {x : OracleInput.Dyad} {y : ℝ} (hy : Valid p y x) : Valid b y x :=
    hy.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle))
  exact ⟨hh h.1,hh h.2.1,hh h.2.2.1,hh h.2.2.2⟩

theorem machine_accuracy (U : Gates σ 1 d) (hE : ∀ i, RawEffect.Encodes A (H i))
    (hH : ∀ i, RawEffect.Answers (bits 1 (512*m)+1) (M i) (H i))
    (he : 0 < ε) (hm : 1 ≤ ε*m) :
    tv (hybridNoisyBorn M (state σ 1 d U)) (law A (bits 1 (512*m)) H) ≤ ε/2 :=
  (machine_tv U hE hH).trans (by simpa using EffectSampler.finite_budget 1 he hm)

theorem machine_mean {Z : Ensemble σ 1 d → Site 1 → RawEffect}
    (hE : ∀ S i, RawEffect.Encodes A (Z S i))
    (hH : ∀ S i, RawEffect.Answers (bits 1 (512*m)+1) (M i) (Z S i))
    (he : 0 < ε) (hm : 1 ≤ ε*m) :
    let err := fun S : Ensemble σ 1 d =>
      tv (EffectSampler.target M S) (law A (bits 1 (512*m)) (Z S))
    Integrable err (productHaar (Index σ 1 d)) ∧
      (∫ S, err S ∂productHaar (Index σ 1 d)) ≤ ε/2 := by
  intro err
  have hs (S : Ensemble σ 1 d) : S = 1 := by
    funext i
    have hi := i.isLt
    simp only [empty_edges, List.length_nil, Nat.not_lt_zero] at hi
  rw [show err = fun _ => err 1 from funext fun S => congrArg err (hs S)]
  refine ⟨integrable_const _, ?_⟩
  rw [integral_const]
  simpa using machine_accuracy (embed (1 : Ensemble σ 1 d)) (hE 1) (hH 1) he hm

theorem cost_polynomial {P : ℕ → ℕ → ℕ} (hP : PolynomialIn P) :
    PolynomialIn (fun n m => budget (P n m) (bits n (512*m))) :=
  budget_polynomial hP (EffectTableSampler.scale_polynomial PolynomialIn.bitLength 512)

/-- Every input and every seed use the same runtime bound. -/
theorem uniform_program {P : ℕ → ℕ → ℕ} (hP : PolynomialIn P) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4) (d m : ℕ) (U : Gates σ 1 d)
      (M : Site 1 → QubitChannel) (H : Site 1 → RawEffect),
      (∀ i, RawEffect.Encodes (P 1 m) (H i)) →
      (∀ i, RawEffect.Answers (bits 1 (512*m)+1) (M i) (H i)) →
      tv (hybridNoisyBorn M (state σ 1 d U)) (law (P 1 m) (bits 1 (512*m)) H) ≤
        1 / (2:ℝ)^bits 1 (512*m) ∧
      ∀ seed : Seed 1 (bits 1 (512*m)),
        (machine (P 1 m) (bits 1 (512*m)) H seed).2 ≤ C*(1+m+1)^k := by
  obtain ⟨C,k,h⟩ := cost_polynomial hP
  exact ⟨C,k,fun _ _ m U _ _ hE hH => ⟨machine_tv_sharp U hE hH,
    fun seed => (machine_cost hE hH seed).trans (h 1 m)⟩⟩

end Paper.EffectOne
