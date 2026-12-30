import Paper.CycleCircuitLocalGeometry
import Paper.ShellCutFlow

/-!
# Product estimate for projected Pauli moments with unequal local costs

The state at the cut may be entangled across all the rectangles.
A bound on the sum of the allowed swap weights is applied only after
the two copies have been contracted against that common state.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Local
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

variable {L d r : ℕ}

open Paper.ShellCut (imagePart localList localList_inside)

variable {W : Type} [DecidableEq W] [Fintype W]

theorem good_mem {H : Fin r → Type} [∀ i, Fintype (H i)]
    (R : ∀ i, Finset (H i)) (h : ∀ i, H i) (hh : ∀ i, h i ∈ R i) :
    h ∈ goodChoices R := by
  exact mem_filter.mpr ⟨mem_univ _, hh⟩

theorem marked_product {A Ξ D : Type} [Fintype A] [Fintype D]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config W → A → ℂ) (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
    (z : D → A → ℝ) (hz : ∀ a b, |z a b| ≤ 1)
    (hi : ∀ a p, Integrable (measuredSquare ψ (z a) p) μ₀)
    (tag : W → Fin r) (U : Finset W) (marks : Fin r → Set (Set W))
    (hm : ∀ i, ∀ A ∈ marks i, ∀ x ∈ A, tag x = i)
    (family : D → Finset (Finset W)) (e : ℕ → W × W) (t : ℕ)
    (proper : ∀ j < t, (e j).1 ≠ (e j).2)
    (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (f : D → ℕ → Word W → ℝ)
    (passes : ∀ a j, j < t → HaarPass {e j} (f a j) (f a (j + 1)))
    (endValue : ∀ a p, f a t p = ∫ u, measuredSquare ψ (z a) p u ∂μ₀)
    (idle : Fin r → ℕ)
    (count : (Fintype.card D : ℝ) ≤ ∏ i, (2 : ℝ) ^ (idle i)) :
    (∑ a, ∑ p, selected U marks (family a) p * f a 0 p) ≤
      ∏ i, ((2 : ℝ) ^ (idle i) *
        ∑ H ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i H) := by
  let E := fun j => ({e j} : Matching W)
  let c := fun a => selected U marks (family a)
  let w := localWeight tag U e t
  let allowed := permitted tag E t marks
  have edges : ∀ j < t, (e j).1 ≠ (e j).2 ∧ E j = {e j} :=
    fun j hj => ⟨proper j hj,rfl⟩
  have internal : ∀ j < t, ∀ a ∈ E j, tag a.1 = tag a.2 := by
    intro j hj a ha
    rw [mem_singleton.mp ha]
    exact inside j hj
  have expand := separated_expansion tag U e E t edges inside
  have hsum (a : D) : (∑ p, selected U marks (family a) p * f a 0 p) ≤
      ∑ h ∈ goodChoices allowed, ∏ i, w i (h i) := by
    rw [sweep_transport E t (selected U marks (family a)) (f a) (passes a)]
    simp_rw [endValue]
    refine marked_comparison (evolve E (c a) t)
      (fun p => ∫ u, measuredSquare ψ (z a) p u ∂μ₀)
      (fun h => ∏ i, w i (h i)) (fun h => swapCoeff (assemble tag h)) (goodChoices allowed)
      (evolve_nonneg E (fun p => (selected_bound U marks (family a) p).1) t)
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => prod_nonneg fun i _ => local_nonneg tag U e t i _)
      ?_ ?_ ?_ (fun h _ => integrated_swap ψ hn (z a) (hz a) (hi a) (assemble tag h))
    · intro h q
      dsimp only [swapCoeff]
      split <;> positivity
    · intro q
      exact (evolve_mono E (fun p => (selected_bound U marks (family a) p).2)
        t q).trans (expand q).le
    · intro q hq h hs
      refine good_mem allowed h (fun i => permitted_of_hits tag E t internal marks hm h i ?_)
      intro A hA
      exact hit_from_coeff E (c a) A
        (fun p hp => selected_hits U marks (family a) p hp i A hA)
        t q hq (assemble tag h) hs
  have htot := sum_le_sum (s := univ) (fun a _ => hsum a)
  rw [sum_const, card_univ, nsmul_eq_mul, choices_product] at htot
  rw [prod_mul_distrib]
  exact htot.trans (mul_le_mul_of_nonneg_right count (prod_nonneg fun i _ =>
    sum_nonneg fun _ _ => local_nonneg tag U e t i _))

/-- Transfer each active-register sum to the corresponding physical box.
The full rectangle may contain sites absent from the active register. -/
theorem local_mass (B : Box L d) (tag : W → Fin r) (φ : W → Point)
    (hφ : Function.Injective φ) (U : Finset W)
    (e : ℕ → W × W) (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (marks : Fin r → Set (Set W)) (i : Fin r)
    (hV : imagePart tag φ univ i ⊆ B.points)
    (hes : localList tag φ e t i = B.sequence)
    (hr : ∀ H ∈ permitted tag (fun j => {e j}) t marks i, B.reaches (H.val.image φ)) :
    (∑ H ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i H) ≤
      B.restricted (imagePart tag φ U i) := by
  let V := imagePart tag φ univ i
  let X := imagePart tag φ U i
  let R := permitted tag (fun j => {e j}) t marks i
  have hU : X ⊆ V := image_subset_image (filter_subset_filter _ (subset_univ _))
  let g : Piece tag i → Labels := fun H => H.val.image φ
  have hinj : Function.Injective g := fun _ _ heq => Subtype.ext (image_injective hφ heq)
  have hsub : R.image g ⊆ B.points.powerset.filter B.reaches := by
    intro S hS
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr
      ((image_subset_image (mem_powerset.mp H.2)).trans hV),hr _ hH⟩
  let w := flowList B.points B.sequence (seedPts B.points X)
  have heq (H : Piece tag i) : localWeight tag U e t i H = w (g H) := by
    rw [localWeight_eq_flowList tag U e t inside i φ (fun _ _ _ _ => @hφ _ _)]
    change flowList V (localList tag φ e t i) (seedPts V X) (g H) = _
    rw [flowList_subset_eq hU hV _ (localList_inside tag φ e t inside i), hes]
  calc
    _ = ∑ H ∈ R.image g, w H := by
      rw [sum_image hinj.injOn]
      exact sum_congr rfl (fun H _ => heq H)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun H hH _ =>
      flowList_nonneg _ (fun S _ => seedPts_nonneg _ _ S) H (mem_filter.mp hH).1

end
end Paper.CycleCircuit.Local
