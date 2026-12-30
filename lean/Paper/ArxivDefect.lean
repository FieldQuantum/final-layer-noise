import Paper.ArxivJoint
import Paper.ArxivScales
import Paper.ArxivPlanarHole

/-!
# SM S3, joint defect cost and the two-point estimate

The three entry points are the fourth-root defect bound, the two-point
bound on every lattice and the enlarged-width result. They require no
local suppression, joint cost, planar or entropy premise from the caller
at the fourth-root scale. The one-block convention is used for the
two-point bound, as in the paragraph introducing the tiling in SM S3.
-/

set_option autoImplicit false
namespace Paper.ArxivDefect
open Finset MeasureTheory Real Filter FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.ReviewWhole.Variable (Width width)
open Paper.RouteRectangles (Lcost bitSum bit_normalization location)
open Paper.ArxivJoint (q prescribed fourth_entropy enlarged_width)
open scoped Classical
noncomputable section

variable {L d K : ℕ} {σ : ℕ → Fin 4} {M : Finset (Site L)}

theorem activity (hd : threshold ≤ d) :
    0 < q d ∧ q d ≤ exp (-49) ∧
    ReviewWhole.beta (√(2*q d)) = ((1/4608000:ℝ)*d - log 2)/24 ∧
    2 ≤ ReviewWhole.beta (√(2*q d)) :=
  ⟨exp_pos _, ArxivPlanar.rate (c := 1/4608000) (d := d)
    (by linarith only [Exposed.large hd])⟩

/-- The two normalizations of the joint estimate, for arbitrary width
in the stated regime. In particular every expectation is integrable. -/
theorem estimate (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (hn : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels) :
    let g := prescribed d K W (M := M)
    let B := bitSum σ d R M i j g
    let C := Lcost σ d R M i j g
    let E := ∫ S, B S ∂productHaar (Index σ L d)
    Integrable B (productHaar (Index σ L d)) ∧ E = C / 4 ∧
      C ≤ 8 * exp (-(1/4608000:ℝ)*d*W.card) ∧ E ≤ 2 * exp (-(1/4608000:ℝ)*d*W.card) := by
  intro g B C E
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  obtain ⟨hi,hE⟩ := bit_normalization hσ hL hd R hij g
  refine ⟨hi,hE.trans (by change 1/4 * C = C/4; ring),?_⟩
  rw [mul_comm _ (W.card:ℝ),exp_nat_mul]
  exact ⟨ArxivJoint.physical_joint hσ H he hn R hij W, ArxivJoint.physical_bits hσ H he hn R hij W⟩

/-- SM Lemma S3 and the Methods defect cost for the original grid.
The set W need not be nonempty or separated. -/
theorem fourth_root_joint (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hn : 1 ≤ N_of_Ld L d) (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels) :
    let g := fun p : SupportPair ↥M => ∏ v ∈ W,
      ShellJoint.flag (v ∈ ArxivPlanar.marks d (K_of_d d) (occupied p))
    let B := bitSum σ d R M i j g
    let C := Lcost σ d R M i j g
    let E := ∫ S, B S ∂productHaar (Index σ L d)
    Integrable B (productHaar (Index σ L d)) ∧ E = C / 4 ∧
      C ≤ 8 * exp (-(1/4608000:ℝ)*d*W.card) ∧ E ≤ 2 * exp (-(1/4608000:ℝ)*d*W.card) :=
  estimate hσ (ReviewWhole.quarter_regime hd) (fourth_entropy hd) hn R hij W

/-- The full transfer from the dense/sparse cost to an unread-row or
unread-column estimate, including the small-lattice case. -/
theorem hole (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100)
    (R : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (RouteRectangles.count L d K))
    (hu : unread (location L d K) (insert i (insert j F)) P) (hs : separate P) :
    let r := blockGap (location L d K i) (location L d K j)
    let A := (RouteRectangles.count L d K:ℝ)^2 * exp (-log 2 * r) +
      exp (-(((1/4608000:ℝ)*d-log 2)/24) * P.card)
    specialCov σ L d R F i j ≤ 32 * A ∧ specialDelta σ L d R F i j ≤ 16 * A := by
  obtain ⟨hq,hsmall,hβ,_⟩ := activity H.deep
  have hd : 4 ≤ d := le_trans (by decide) (depth_large H.deep)
  have h := ArxivPlanar.all_sizes hσ hd H.positive hq hsmall
    (fun hn _ _ _ hij' => ArxivJoint.joint hσ H he (le_trans (by decide) hn) hij')
    R F i j P hij hi hj hp hu hs
  simp only [ReviewWhole.factor,hβ] at h
  exact h

/-- SM Eq. (S8), both spin and bit units, all square lattice sizes. -/
theorem fourth_root_hole (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (R : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (coarseCount L d))
    (hu : unread (coarseBlock L d) (insert i (insert j F)) P) (hs : separate P) :
    let r := blockGap (coarseBlock L d i) (coarseBlock L d j)
    let A := (coarseCount L d:ℝ)^2 * exp (-log 2 * r) +
      exp (-(((1/4608000:ℝ)*d-log 2)/24) * P.card)
    specialCov σ L d R F i j ≤ 32 * A ∧ specialDelta σ L d R F i j ≤ 16 * A :=
  hole hσ (ReviewWhole.quarter_regime hd) (fourth_entropy hd) R F i j P hij hi hj hp hu hs

/-- SM 1474–1496. The threshold depends on δ only, with no lattice size,
schedule, basis or pattern fixed in advance. -/
theorem enlarged {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 9*δ^2*log 8 ≤ (1/46080:ℝ)/100) :
    ∀ᶠ d : ℕ in atTop, let K := width δ d
      ∀ {σ : ℕ → Fin 4} {L : ℕ}, DepthGeometry.Cyclic σ →
        1 ≤ ReviewSlide.count L d K → ∀ (R : Site L → Gate Qubit)
          {M : Finset (Site L)} {i j : ↥M}, i ≠ j → ∀ W : Labels,
          Lcost σ d R M i j (prescribed d K W) ≤ 8 * exp (-(1/4608000:ℝ)*d*W.card) := by
  filter_upwards [enlarged_width hδ hu hc] with d h
  intro K σ L hσ hn R M i j hij W
  exact (estimate hσ h.1 h.2 hn R hij W).2.2.1

theorem enlarged_hole {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 9*δ^2*log 8 ≤ (1/46080:ℝ)/100) :
    ∀ᶠ d : ℕ in atTop, let K := width δ d
      ∀ {σ : ℕ → Fin 4} {L : ℕ}, DepthGeometry.Cyclic σ →
        ∀ (R : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels),
          i ≠ j → i ∉ F → j ∉ F → P ⊆ grid (RouteRectangles.count L d K) →
          unread (location L d K) (insert i (insert j F)) P → separate P →
          let r := blockGap (location L d K i) (location L d K j)
          let A := (RouteRectangles.count L d K:ℝ)^2 * exp (-log 2 * r) +
            exp (-(((1/4608000:ℝ)*d-log 2)/24) * P.card)
          specialCov σ L d R F i j ≤ 32 * A ∧ specialDelta σ L d R F i j ≤ 16 * A := by
  filter_upwards [enlarged_width hδ hu hc] with d h
  intro K σ L hσ
  exact hole hσ h.1 h.2

end
end Paper.ArxivDefect
