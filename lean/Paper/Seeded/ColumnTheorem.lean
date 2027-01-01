import Paper.Seeded.ColumnTime

/-!
# Theorem 2, uniform polynomial cost and average total variation

ArXiv main Theorem 2 and SM S2. The circuit order is H0, H1, V1, V0.
The depth threshold is existential. E is an arbitrary measurable answer
function for additive dyadic gate queries, y the signed noise answer.
See 'ColumnTime.queryBill' for the per-entry oracle tariff and
'ColumnSchedule' for the charged scan and control operations.

The same seed program occurs in the time and error clauses. The time
bound is worst case in the seeds and gates. Only TV is averaged over
the independent Haar SU(4) gates.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnTheorem
open Real Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.FinitePrecision Paper.Seeded.ChannelsConcrete Paper.Seeded.SpecialHaar
open Paper.Seeded.ColumnReadout Paper.Seeded.ColumnParameters Paper.Seeded.ColumnPrecision
open Paper.Seeded.ColumnBudget Paper.Seeded.ColumnOracle Paper.Seeded.ColumnTime

noncomputable section
variable {L d m t : ℕ} {E : Encoder} {y : ℤ} {ε γ : ℝ}

/-- The target is the exact channel applied to the original quantum state. -/
def error (t L d m : ℕ) (E : Encoder) (y : ℤ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (U : Gates L d) : ℝ :=
  tv (noisyBorn (depolarizingChannel γ hg hg') (circuitState L d U))
    (ColumnProgram.law t d m (coded E U) y)

theorem mean (hK : ColumnMean.Ready d (t/log 2))
    (hL : 2 ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : (t:ℝ)/log 2 * log (2/tolerance L m) ≤ ↑(L*L) * γ)
    (hm : Measurable E) (hE : Accurate (precision L d (bitsInt L m)) E)
    (hy : |(y:ℝ)/2^(bitsInt L m+1) - γ| ≤ 1/2^(bitsInt L m+1)) :
    let μ := circuitSU (Fin (circuitEdges L d).length)
    let f := error t L d m E y hg hg'
    Integrable f μ ∧ (∫ U, f U ∂μ) ≤ tolerance L m := by
  obtain ⟨hδ,hδ',_,_,hw,hb⟩ := align t L m hL
  have hs := ColumnAccuracy.accuracy hK hL hδ hδ' hg hg' hr (measurable_convert hm)
    hb.symm (close hE) (round_error hy)
  have eq : error t L d m E y hg hg' =
      ColumnAccuracy.error L d (windowInt t L m) (bitsInt L m) (convert E)
        (ColumnOracle.round y) hg hg' := by
    funext U
    unfold error ColumnAccuracy.error
    rw [ColumnProgram.law_eq t m hE hg hg' hy U]
  rw [eq]
  rw [← hw]
  exact hs

/-- An integer schedule exists for every tolerance. The polynomial's
coefficient and exponent precede the tolerance, size and input functions.
The rate is sufficient, and need not be tight. The extra factor three
absorbs rounding the request to a binary exponent. -/
theorem polynomial_time :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ t : ℕ, 0 < (t:ℝ)/log 2 ∧
      ∀ A r : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ m : ℕ, ε/2 ≤ 1/2^m ∧ 1/2^m ≤ ε ∧
      ∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      3 * ((t:ℝ)/log 2) * log (2/ε) ≤ ↑(L*L) * γ →
      let b := bitsInt L m
      let p := precision L d b
      Fintype.card (Seeds L b) = 2^(3*(L*L)*b) ∧
      (∃ (E : Encoder) (y : ℤ), Measurable E ∧ Accurate p E ∧
        |(y:ℝ)/2^(b+1) - γ| ≤ 1/2^(b+1)) ∧
      ∀ (E : Encoder) (y : ℤ), Measurable E → Accurate p E →
        |(y:ℝ)/2^(b+1) - γ| ≤ 1/2^(b+1) →
        (∀ (U : Gates L d) (a : Seeds L b),
          (time A r t d m (coded E U) y a : ℝ) ≤ C * (↑(L*L)/ε)^q) ∧
        let μ := circuitSU (Fin (circuitEdges L d).length)
        let f := error t L d m E y hg hg'
        Integrable f μ ∧ (∫ U, f U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := ColumnMean.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨t,ht,hK⟩ := h d hd
  refine ⟨t,ht,?_⟩
  intro A r
  obtain ⟨C,hC,q,hq⟩ := ColumnTime.polynomial d A r ht
  refine ⟨C * 8^q,by positivity,q,?_⟩
  intro ε he he'
  obtain ⟨m,hl,hu⟩ := ColumnParameters.choose he he'
  refine ⟨m,hl,hu,?_⟩
  intro L hL γ hg hg' hr b p
  obtain ⟨hδ,hδ',_,_,hw,hb⟩ := align t L m hL
  obtain ⟨ha,ha',hμ⟩ := align_rate hL he he' hl hu ht hr
  refine ⟨seed_count L b, inhabited_inputs p b γ, ?_⟩
  intro E y hm hE hy
  constructor
  · intro U a
    have hcost := hq L (tolerance L m) hL hδ hδ'
    dsimp only at hcost
    rw [hw,hb] at hcost
    exact (Nat.cast_le.mpr (per_seed A r t m hE hg hg' hy U a)).trans
      (hcost.trans (scale_rate hC he ha))
  · obtain ⟨hi,hle⟩ := mean hK hL hg hg' hμ hm hE hy
    exact ⟨hi,hle.trans ha'⟩

end
end Paper.Seeded.ColumnTheorem
