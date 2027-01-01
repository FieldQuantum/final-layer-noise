import Paper.RouteSwapTensor
import Paper.RouteSwapTensorSupremum

/-!
# The conditional Haar moment and the rectangular retained-history estimate

These inequalities use the same joint support test and terminal gates as
the projected first-moment bound. All rectangles can be gate-free.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.ShellCut
open Paper.DepthGeometry Paper.DepthProof.Conditional Transport
open scoped Classical ComplexOrder
noncomputable section

variable {L d ℓ r : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop)

/-- An exact pre-twirl identity on any joint normalized pure state. -/
theorem pure_tensor (h : Nonempty (F.cut σ hw).Wire)
    {ψ : State (Site L)} (hn : normSqState ψ = 1) :
    pureCost (F.cut σ hw) M (F.Accept allow) ψ =
      ∑ a, patternMoment F σ hw M allow h
        (jointDensity (vector (F.cut σ hw) ψ)) a := by
  rw [pure_transport _ _ _ hn,value_eq _ _ _ h,pairedCost_eq]

/-- Exact tensor comparison for a mixed input. Its density is formed once,
before the summation over patterns and words. -/
theorem mixed_tensor (h : Nonempty (F.cut σ hw).Wire) (ρ : Ensemble L) :
    mixedCost (F.cut σ hw) M (F.Accept allow) ρ =
      ∑ a, patternMoment F σ hw M allow h (density (F.cut σ hw) ρ) a := by
  rw [mixed_transport,value_eq _ _ _ h,pairedCost_eq]

theorem mixed_retained (h : Nonempty (F.cut σ hw).Wire) (ρ : Ensemble L) :
    mixedCost (F.cut σ hw) M (F.Accept allow) ρ ≤
      ∏ i, ∑ D, cost F σ hw M allow h i D := by
  rw [mixed_tensor F σ hw M allow h ρ,← pairedCost_eq]
  exact joint_input F σ hw M allow h (density_pos _ ρ) (density_trace _ ρ)

/-- The sharp local sum bounds the physical supremum over joint input
ensembles before the geometric enlargement. -/
theorem supremum_retained (h : Nonempty (F.cut σ hw).Wire) :
    sSup (Set.range (mixedCost (F.cut σ hw) M (F.Accept allow))) ≤
      ∏ i, ∑ D, cost F σ hw M allow h i D := by
  rw [supremum_eq]
  refine csSup_le (value_range_nonempty _ _ _) ?_
  rintro _ ⟨ρ,⟨hρ,ht⟩,rfl⟩
  rw [value_eq _ _ _ h]
  exact joint_input F σ hw M allow h hρ ht

theorem all_inputs (hσ : Cyclic σ) (hs : ∀ i X, allow i X → X ⊆ F.A i)
    {ρ : Mat (Register (F.cut σ hw).Wire (F.cut σ hw).Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    value (F.cut σ hw) M (F.Accept allow) ρ ≤
      ∏ i, ((2 : ℝ) ^ (F.J σ i).card * mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i)) := by
  by_cases h : Nonempty (F.cut σ hw).Wire
  · rw [value_eq _ _ _ h,pairedCost_eq]
    exact joint_moment F σ hw M allow h hσ hρ ht
  by_cases hf : ∀ i, ∃ X, allow i X
  · refine (empty_bound _ _ _ h hρ ht).trans ((F.count σ hw M).trans ?_)
    exact prod_le_prod (fun _ _ => by positivity) fun i _ =>
      le_mul_of_one_le_right (by positivity) (F.no_wire_mass σ hw allow h i hs (hf i))
  have hn : ∀ S : Finset ↥((F.cut σ hw).allowed ∩ M), ¬ F.Accept allow S :=
    fun _ hu => hf (fun i => ⟨_,hu i⟩)
  rw [impossible _ _ _ h hn]
  exact prod_nonneg fun _ _ => mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _)

/-- The inequality of SM 2956–2963 followed by the mass bound of SM 2984.
The supremum contains the actual retained Haar integral, with each finite
ensemble average taken inside the observable square. -/
theorem conditional_comparison (hσ : Cyclic σ) (hs : ∀ i X, allow i X → X ⊆ F.A i) :
    (avgNorm (flipMeasure σ L d M)
      (scaleCoeff (table σ L d M) (fun S => if F.Accept allow S then 1 else 0))) ^ 2 ≤
      sSup (Set.range (mixedCost (F.cut σ hw) M (F.Accept allow))) ∧
    sSup (Set.range (mixedCost (F.cut σ hw) M (F.Accept allow))) ≤
      ∏ i, ((2 : ℝ) ^ (F.J σ i).card * mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i)) := by
  rw [← F.selector_eq σ hw M allow hs]
  refine ⟨conditional_sup _ _ _,?_⟩
  rw [supremum_eq]
  refine csSup_le (value_range_nonempty _ _ _) ?_
  rintro _ ⟨ρ,⟨hρ,ht⟩,rfl⟩
  exact all_inputs F σ hw M allow hσ hs hρ ht

end
end Paper.RouteSwapTensor
