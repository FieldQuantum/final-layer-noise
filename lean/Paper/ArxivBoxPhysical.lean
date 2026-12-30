import Paper.ArxivBox
import Paper.ReviewSlideCyclicLocal

/-!
# SM S3, a rectangle at a defect in the physical circuit

The choice depends only on the two local cell masks. The cyclic schedule,
measured subset and output rotations are quantified after the witnesses.
The integrability assertions rule out a vacuous bound from a zero-valued
integral of a nonintegrable function.
-/

set_option autoImplicit false
namespace Paper.ArxivBox
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.HaarMeasure Paper.CoarseGrid Paper.SpecialUnitary
open Paper.CycleCircuit.Local (threshold)
open Paper.ReviewSlide (Box boxL1 boxL1_eq)
noncomputable section

variable {L d K : ℕ} {S₁ S₂ : Labels} {v : Point} {σ : ℕ → Fin 4}

/-- Single-box form of the V2 cyclic special-unitary projection bound. -/
theorem physical_bound (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hm : d ≤ K^4) (hs : 9*K^2 ≤ d) (hN : 1 ≤ ReviewSlide.count L d K)
    (B : Box L d K) (hr : ArxivRectangle.Regime K B.k B.b)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => boxL1 B M (measurement σ L d W S)) (productHaar (Index σ L d)) ∧
    (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      exp (-(1/46080:ℝ)*d*B.k) := by
  have hK : 1 ≤ K := le_trans (by decide) (width_large hd hm).1
  obtain ⟨hi,he⟩ := ReviewSlideCyclic.family_suppression hσ hd hK hs hN
    (fun _ : Fin 1 => B) (fun i j hij => (hij (Subsingleton.elim i j)).elim) M W
  simp only [prod_const,card_univ,Fintype.card_fin,pow_one] at he
  simp only [boxL1_eq]
  exact ⟨hi,he.trans (cost_le hd hm B hr)⟩

/-- The unitary form uses the same selected rectangle and the same constant. -/
theorem unitary_bound (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hm : d ≤ K^4) (hs : 9*K^2 ≤ d) (hN : 1 ≤ ReviewSlide.count L d K)
    (B : Box L d K) (hr : ArxivRectangle.Regime K B.k B.b) (M : Finset (Site L)) :
    Integrable (fun U => boxL1 B M (CycleCircuit.born σ L d U)) (circuitHaar (Index σ L d)) ∧
    (∫ U, boxL1 B M (CycleCircuit.born σ L d U) ∂circuitHaar (Index σ L d)) ≤
      exp (-(1/46080:ℝ)*d*B.k) := by
  have hK : 1 ≤ K := le_trans (by decide) (width_large hd hm).1
  obtain ⟨hi,he⟩ := ReviewSlideCyclic.family_unitary hσ hd hK hs hN
    (fun _ : Fin 1 => B) (fun i j hij => (hij (Subsingleton.elim i j)).elim) M
  simp only [prod_const,card_univ,Fintype.card_fin,pow_one] at he
  simp only [boxL1_eq]
  exact ⟨hi,he.trans (cost_le hd hm B hr)⟩

/-- SM auxiliary lemma `aux:defect-rectangle`. The same witnesses work
for all extensions and all choices of the physical parameters. -/
theorem select_physical (hd : threshold ≤ d) (hm : d ≤ K^4)
    (hs : 9*K^2 ≤ d) (hN : 1 ≤ ReviewSlide.count L d K)
    (hv : v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K S₁ S₂) :
    ∃ (copy : Bool) (B : Box L d K),
      B.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
      ArxivRectangle.Branch (ReviewSlide.count L d K) K S₁ S₂ v copy B.cells B.k B.b ∧
      (∀ T₁ T₂ : Labels,
        T₁ ∩ nhbdCells (ReviewSlide.count L d K) K v =
          S₁ ∩ nhbdCells (ReviewSlide.count L d K) K v →
        T₂ ∩ nhbdCells (ReviewSlide.count L d K) K v =
          S₂ ∩ nhbdCells (ReviewSlide.count L d K) K v →
        B.occupied = (if copy then T₂ else T₁) ∩ B.cells ∧
        ArxivRectangle.Branch (ReviewSlide.count L d K) K T₁ T₂ v copy B.cells B.k B.b) ∧
      ∀ σ, DepthGeometry.Cyclic σ → ∀ (M : Finset (Site L)) (W : Site L → Gate Qubit),
        Integrable (fun S => boxL1 B M (measurement σ L d W S)) (productHaar (Index σ L d)) ∧
        (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
          exp (-(1/46080:ℝ)*d*B.k) ∧
        exp (-(1/46080:ℝ)*d*B.k) ≤ exp (-(1/46080:ℝ)*d) := by
  obtain ⟨copy,B,hV,hr,_,hl⟩ := select_local hd hm hv
  refine ⟨copy,B,hV,hr,hl,?_⟩
  intro σ hσ M W
  obtain ⟨hi,he⟩ := physical_bound hσ hd hm hs hN B hr.regime M W
  exact ⟨hi,he,cost_le_depth B⟩

open Filter

/-- Uniform arXiv statement. Choose the depth threshold before the lattice,
width, masks and center, then the witnesses before the circuit and measurement. -/
theorem auxiliary (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ L K : ℕ, d ≤ K^4 → 9*K^2 ≤ d → 1 ≤ ReviewSlide.count L d K →
      ∀ (S₁ S₂ : Labels) (v : Point),
        v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K S₁ S₂ →
        ∃ (copy : Bool) (B : Box L d K),
          B.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
          B.occupied = (if copy then S₂ else S₁) ∩ B.cells ∧
          ArxivRectangle.Branch (ReviewSlide.count L d K) K S₁ S₂ v copy B.cells B.k B.b ∧
          (B.b:ℝ)*log d / B.k ≤ ε ∧
          ∀ σ, DepthGeometry.Cyclic σ → ∀ (M : Finset (Site L)) (W : Site L → Gate Qubit),
            Integrable (fun S => boxL1 B M (measurement σ L d W S)) (productHaar (Index σ L d)) ∧
            (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
              exp (-(1/46080:ℝ)*d) := by
  filter_upwards [eventually_ge_atTop threshold, uniform ε he]
    with d hd hrate L K hm hs hn S₁ S₂ v hv
  obtain ⟨copy,B,hV,hr,hl,hp⟩ := select_physical hd hm hs hn hv
  refine ⟨copy,B,hV,(hl S₁ S₂ rfl rfl).1,hr,hrate K B.k B.b hm B.positive hr.regime,?_⟩
  intro σ hσ M W
  obtain ⟨hi,h₁,h₂⟩ := hp σ hσ M W
  exact ⟨hi,h₁.trans h₂⟩

end
end Paper.ArxivBox
