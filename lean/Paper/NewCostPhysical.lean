import Paper.NewCostKept

/-!
# S2 time and error for the same supplied integers

Here the parameters supplied are the integer reciprocal and the printed
ceiling with its full-history switch. Each tape of the actual operational
loop is bounded separately. No exact accuracy or circuit oracle is used
inside that loop beyond the specified dyadic services.
-/
set_option autoImplicit false
namespace Paper.NewCost
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.Sampler
open Paper.CycleCircuit Paper.CyclePrecision Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (allowance request rows rows_le digitFactor randomBits)
open Paper.NewMethods (printed)
noncomputable section

variable {d L T j : ℕ} {Z C c γ ε : ℝ}

/-- From the time charged on each tape to a polynomial with fixed degree.
The loss threshold plays no role in this scalar implication. -/
theorem charge {B q time : ℕ} (hL : 1 ≤ L) (hZ : 0 ≤ Z)
    (he : 0 < ε) (he' : ε ≤ 1)
    (ht : time ≤ B * (L*L+1)^q * 2^(24*d*(printed L Z ε + d))) :
    let n := L*L
    let a := 24 * log 2 * d
    (time : ℝ) ≤ ↑B * (↑n+1)^q * (exp (a * (5 + 2*d)) *
      (2 * ↑n / ε)^⌈a * (4 * Z)⌉₊) := by
  intro n a
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_ofNat] using strip hL hZ he he' d 24

/-- One choice of constants covers all orders and phases. The error uses
the distribution of each seeded program whose costs are bounded. -/
theorem physical (hd : 550 ≤ d) :
    ∃ C c Z : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < Z ∧ 2 ≤ Z * log 2 ∧
      ∀ T j : ℕ, ∃ B q B₀ q₀ : ℕ,
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1), Z * log (2/ε) ≤ ↑(L*L)*γ →
      ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ X, (o X).Model (embed X) γ T j) →
      let M := ⌈1/ε⌉₊
      let n := L*L
      let u := printed L Z ε
      let μ := productHaar (Index σ L d)
      let F := fun X => ∑ S : Finset (Site L), maskWeight γ S *
        tv (marginalDist (born σ L d (embed X)) (univ \ S))
          (LabelWords.empirical (fun s : KeptTape (univ \ S) M =>
            (keep (o X) ⌈2*Z⌉₊ M u (univ \ S) s).1))
      let G := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
        (state σ L d (embed X))) (LabelWords.empirical (fun s : Tape L M =>
          (OperationalCost.run (o X) 0 M (some u) s).1))
      let a := 24 * log 2 * d
      ArticleWindow.cutoff L C c ε ≤ u ∧ u ≤ rows L ⌈2*Z⌉₊ M ∧
      request d n M ≤ digitFactor d (1/c) * n ∧
      randomBits n M ≤ 2 * digitFactor 0 (1/c) * n^2 ∧
      (Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε) ∧
      (Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε) ∧
      (∀ X, ∀ R : Finset (Site L), ∀ s : KeptTape R M,
        ((keep (o X) ⌈2*Z⌉₊ M u R s).2 : ℝ) ≤ B₀ * (↑n + 2/ε + 1)^q₀) ∧
      ∀ X, ∀ s : Tape L M,
        let t := (OperationalCost.run (o X) 0 M (some u) s).2
        t ≤ B*(n+1)^q*2^(24*d*(u+d)) ∧
        (t : ℝ) ≤ ↑B * (↑n+1)^q * (exp (a * (5 + 2*d)) *
          (2 * ↑n / ε)^⌈a * (4 * Z)⌉₊) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨Z,hZ,h₂,hz⟩ := NewMethods.multiplier hC hc
  refine ⟨C,c,Z,hC,hc,hZ,h₂,?_⟩
  intro T j
  obtain ⟨B,q,h⟩ := OperationalCost.service_bound hC hc (show 1 ≤ d by omega) 0 T j
  obtain ⟨_,_,hb⟩ := RouteCostModel.service_budget hC hc (show 1 ≤ d by omega) 0 T j
  obtain ⟨B₀,q₀,hk⟩ := every_kept d T j hZ
  refine ⟨B,q,B₀,q₀,?_⟩
  intro σ hσ L γ ε hL he he' h₀ h₁ hr o ho hs M n u μ F G a
  have hm : 1 ≤ ε*M := (inverse_parameter he he').1
  have hrate := (hz ε he he').trans hr
  obtain ⟨lo,hi,sw⟩ := NewMethods.sandwich hZ hz hL he he' hm
  have hg := ArticleWindow.admissible (H hσ) hL he hm h₀ h₁ hrate lo sw hi
  obtain ⟨hf,hf',hiG,hmG⟩ := hg.service_mean ho hs
  obtain ⟨_,hp,hbits,_⟩ := hb σ L γ ε hL he he' h₀ h₁ hrate
  refine ⟨lo,hi,hp,hbits,?_,?_,?_,?_⟩
  · unfold F
    simp only [fun X => keep_law (hs X).entries ⌈2*Z⌉₊ M u]
    exact ⟨hf,hf'⟩
  · unfold G
    simp only [fun X => (OperationalCost.laws (o X) 0 M).2.2 u,
      fun X => RouteCostModel.supplied_law (hs X) h₀ h₁ u M]
    exact ⟨hiG,hmG⟩
  · intro X R s
    exact (hk _ _ (hs X).entries hL he he' hm (inverse_parameter he he').2 R).2 s
  · intro X s t
    have ht := ((h σ L γ ε hL he he' h₀ h₁ hrate).2 _ _ (hs X) s).2 u
      (hi.trans (rows_le _ _ _))
    exact ⟨ht, charge hL hZ.le he he' ht⟩

end
end Paper.NewCost
