import Paper.NewPlanar
import Paper.ArticleComplete

/-!
# From the two block widths of S3 to the binary sampler

The same depth-dependent constants control retained and refilled
outcomes. The finite-precision service is the one used in S1 and S2.
The width of a block in cells (K) is separate from the coefficient
of the logarithmic window (A).
-/

set_option autoImplicit false
namespace Paper.NewPlanar
open Real Filter
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewWhole (beta)
open Paper.ReviewWhole.Variable (Width width)
open Paper.ArxivJoint (q)
noncomputable section

/-- Every schedule has the same C, c, A and Z. The coefficient Z multiplies
log (2 / ε), and the time estimate holds separately on every random tape. -/
def Sampling (d K : ℕ) : Prop :=
  ∃ (P : BandClosure.Parameters) (C c : ℝ) (A : ℕ) (Z : ℝ),
    LiteralScale.Rates P (40*d*K) (((1/4608000:ℝ)*d - log 2)/24) ∧
    P.v = exp (-|log (√(2*q d))|/36) ∧
    1 ≤ C ∧ 0 < c ∧ 0 < A ∧ 0 < Z ∧
    OracleInput.WidthConstant C c A ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) ∧
    Article.BinaryGuarantee d A Z ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      Article.AverageBounds σ d C c ∧ CyclePrecision.OracleGuarantee σ d A Z

theorem sampling {d K : ℕ} (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) : Sampling d K := by
  obtain ⟨P,C,c,hP,hv,hC,hc,hs⟩ := uniform_scale H he
  obtain ⟨A,hA,hW⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  have h : ∀ {σ : ℕ → Fin 4}, Cyclic σ → CyclePrecision.Simulation σ d A Z :=
    fun {_} hσ => CyclePrecision.simulation_with_constants (hs hσ) hW hA hZ hz
  rw [(ArxivDefect.activity H.deep).2.2.1] at hP
  exact ⟨P,C,c,A,Z,hP,hv,hC,hc,hA,hZ,hW,hz,Article.binary_of_simulation h,
    fun {_} hσ => ⟨Article.average_of_scale (hs hσ), (h hσ).service⟩⟩

/-- Original fourth-root partition with dense and sparse marks. -/
theorem fourth_root {d : ℕ} (hd : CycleCircuit.Local.threshold ≤ d) :
    Sampling d (CoarseGrid.K_of_d d) :=
  sampling (ReviewWhole.quarter_regime hd) (ArxivJoint.fourth_entropy hd)

/-- The enlarged widths of SM 1474–1497 give the same sampling conclusions
at a common threshold depending only on the chosen δ. -/
theorem enlarged {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 9*δ^2*log 8 ≤ (1/46080:ℝ)/100) :
    ∃ D : ℕ, ∀ d ≥ D, Sampling d ⌊δ * √(d:ℝ)⌋₊ := by
  apply eventually_atTop.1
  filter_upwards [ArxivJoint.enlarged_width hδ hu hc] with d h
  exact sampling h.1 h.2

end
end Paper.NewPlanar
