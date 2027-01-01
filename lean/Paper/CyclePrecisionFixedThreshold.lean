import Paper.LiteralScale
import Paper.CyclePrecisionFixedResult
import Paper.DepthProofThreshold

/-!
# Fixed-size erasure sampling at the explicit matching depth

The width coefficient and sufficient loss coefficient are shared
between all cyclic schedules and their phases. The confidence version
needs only the integer ceiling of the sum of the two exponents as an
additional parameter of the program.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Real Paper.OracleInput Paper.LossCount
open Paper.DepthGeometry (Cyclic)
open Paper.CycleCircuit (standard standard_cyclic)
variable {d : ℕ}

theorem fixed_threshold (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
        FixedGuarantee σ d K Z ∧ ∀ a b : ℝ, 0 < a → 0 < b →
          ConfidenceGuarantee σ d K (Z*(a+b+1)) a b := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := absorb_factor hc hC
  refine ⟨K,Z,hk,hZ,fun {_} hσ => ?_⟩
  exact ⟨fixed_of_scale (H hσ) hK hz,
    fun _ _ ha hb => high_of_scale (H hσ) hK hz hZ ha hb⟩

/-- Supplementary fixed-count mean and main-text high-probability
corollary, both with the counted Service.drawFixed implementation. -/
theorem fixed_article (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ FixedGuarantee standard d K Z ∧
    ∀ a b : ℝ, 0 < a → 0 < b →
      ∃ D : ℝ, 0 < D ∧ ConfidenceGuarantee standard d K D a b := by
  obtain ⟨K,Z,hk,hZ,H⟩ := fixed_threshold hd
  obtain ⟨hm,hp⟩ := H standard_cyclic
  exact ⟨K,Z,hk,hZ,hm,fun a b ha hb => ⟨Z*(a+b+1),by positivity,hp a b ha hb⟩⟩

end Paper.CyclePrecision
