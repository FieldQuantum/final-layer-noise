import Paper.RouteRectanglesCorners
import Paper.RouteRectanglesRecords
import Paper.RouteRectanglesHole
import Paper.RouteRectanglesBand
import Paper.OracleInputRunnable

/-!
# Endpoints for the S3 stopping-rectangle proof

The ordinary and enlarged block sizes give the same conclusions on every
cyclic schedule. First the unread-block estimate is stated for the larger
of the row and column families. The sampler uses the original physical
row width and its oracle charges. The block width enters only the proof.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.CoarseGrid
open Paper.ReviewWhole (factor quarter_regime)
open Paper.ReviewWhole.Variable (Width q eventually_width)
open Paper.DepthGeometry (Cyclic)
open Paper.GroupAssembly (Scale)
open Paper.CyclePrecision (OracleGuarantee)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

/-- If both axes give witnesses they can overlap, since only the
larger family is used. The endpoint sites are always excluded. -/
theorem both_directions (hσ : Cyclic σ) (H : Width d K) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) (P Q : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F)
    (hp : P ⊆ grid (count L d K)) (hq : Q ⊆ grid (count L d K))
    (hu : unread (location L d K) (insert i (insert j F)) P)
    (hv : unread (location L d K) (insert i (insert j F)) Q)
    (hr : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1)
    (hc : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a.2 ≠ b.2) :
    let R := blockGap (location L d K i) (location L d K j)
    let A := factor (q d) (count L d K) R (max P.card Q.card)
    specialCov σ L d W F i j ≤ 32 * A ∧ specialDelta σ L d W F i j ≤ 16 * A := by
  rcases max_choice P.card Q.card with he|he
  · rw [he]
    exact hole_all_sizes hσ H W F i j P hij hi hj hp hu (Or.inl hr)
  · rw [he]
    exact hole_all_sizes hσ H W F i j Q hij hi hj hq hv (Or.inr hc)

/-- The exact Haar error and the finite binary program share one set
of depth-dependent constants, before both the permutation and phase. -/
theorem sampling (H : Width d K) :
    ∃ (C c : ℝ) (B : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < B ∧ 0 < Z ∧
      OracleInput.WidthConstant C c B ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c ∧ OracleGuarantee σ d B Z := by
  obtain ⟨C,c,hC,hc,h⟩ := uniform_scale H
  obtain ⟨B,hb,hB⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := (h standard_cyclic).sampling_constant
  exact ⟨C,c,B,Z,hC,hc,hb,hZ,hB,hz,fun hσ =>
    ⟨h hσ,(CyclePrecision.simulation_with_constants (h hσ) hB hb hZ hz).service⟩⟩

/-- The ordinary choice K = ceiling of the fourth root. -/
theorem fourth_root_program (hd : Local.threshold ≤ d) :
    ∃ (B : ℕ) (Z : ℝ), 0 < B ∧ 0 < Z ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → OracleGuarantee σ d B Z := by
  obtain ⟨_,_,B,Z,_,_,hb,hZ,_,_,h⟩ := sampling (quarter_regime hd)
  exact ⟨B,Z,hb,hZ,fun hσ => (h hσ).2⟩

/-- The same binary program theorem after the change to square-root
blocks. The larger proof width is independent of the number of sites. -/
theorem enlarged_program {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 3*δ^2*log 2 ≤ (1/23040)/8) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, let K := ⌊δ * √(d:ℝ)⌋₊
      ∃ (P : BandClosure.Parameters) (B : ℕ) (Z : ℝ),
        P.D = 40*d*K ∧ P.v = exp (-|log (√(2*q d))|/36) ∧ 0 < B ∧ 0 < Z ∧
        ∀ {σ : ℕ → Fin 4}, Cyclic σ →
          GroupAssembly.Physical σ P d ∧ OracleGuarantee σ d B Z := by
  obtain ⟨d₀,h⟩ := eventually_width hδ hu (by linarith)
  refine ⟨d₀,?_⟩
  intro d hd K
  have H : Width d K := (h d hd).1
  obtain ⟨P,hP,hv,hg⟩ := band_parameters H
  obtain ⟨_,_,B,Z,_,_,hb,hZ,_,_,hs⟩ := sampling H
  exact ⟨P,B,Z,hP,hv,hb,hZ,fun hσ => ⟨hg hσ,(hs hσ).2⟩⟩

end
end Paper.RouteRectangles
