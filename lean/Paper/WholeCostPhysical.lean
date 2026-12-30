import Paper.WholeCostBit
import Paper.WholeCostBound

/-!
# Methods, whole blocks and the single-loss comparison for the signed bit table

Both sides of each comparison use the same prescribed measurement axes,
conditioning set and target. The conversion from the spin comparison is exact.
-/
set_option autoImplicit false
namespace Paper.WholeCost
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure Paper.BlockOrder
open Paper.DepthGeometry (Cyclic)
noncomputable section

/-- Eq. whole-blocks. The standard four-layer order, arbitrary fixed
product bases and SU(4) gates. The two witness families may overlap. -/
theorem physical_whole :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4*w ≤ L → 12*side d ≤ L →
      ∀ (R : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L) (P Q : Labels),
      let B := blockWindow T d w i
      let Y := oldRegion L d w (blockOf L d i).1
      Holes d (insert i (B ∪ (Y \ E))) P Prod.fst →
      Holes d (insert i (B ∪ (Y \ E))) Q Prod.snd →
      lossNorm CycleCircuit.standard d R B Y i E ≤ bound d / 2 *
        (sites L * exp (-rate d*w) + exp (-(1:ℝ)/3 * ((P.card:ℝ) + Q.card))) := by
  obtain ⟨d₀,hd₀,hh⟩ := whole
  refine ⟨d₀,hd₀,?_⟩
  intro d hd L w hw hbig R T E i P Q B Y hp hq
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hBY : Disjoint B Y := blockWindow_disjoint_old hd1 hN T w i
  rw [(lossNorm_eq CycleCircuit.standard_cyclic hL (by omega : 4 ≤ d) R hBY i E).2,
    CycleCircuit.standard_meanResidual]
  have h := hh d hd L w hw hbig T (Y \ E) i P Q sdiff_subset hp hq
  rw [discount_pow,Nat.cast_add] at h
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Eq. single-loss. The common rate is chosen before the history, bases,
schedule and mask. In particular, the comparison allows earlier losses in Y. -/
theorem physical_single {M : ℕ} {r : ℝ} (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (σ : ℕ → Fin 4) (L d : ℕ) (R : Site L → Gate Qubit)
      (B Y E V : Finset (Site L)) (i : Site L),
    Cyclic σ → 2 ≤ L → 4 ≤ d → Disjoint B Y → i ∉ Y →
    V ⊆ Y \ E → 0 < V.card → V.card ≤ M →
    (∑ v ∈ V, lossNorm σ d R B Y i (insert v E)) / (V.card : ℝ) ≤
      (1-η) * lossNorm σ d R B Y i E +
      η/r * lossNorm σ d R B Y i (E ∪ V) := by
  obtain ⟨η,hη,hη',h⟩ := CycleCircuit.uniform_special_prior_loss hM hr hr'
  refine ⟨η,hη,hη',?_⟩
  intro σ L d R B Y E V i hσ hL hd hBY hi hV hpos hVM
  have he (D : Finset (Site L)) : lossNorm σ d R B Y i D =
      CycleCircuit.specialSpin σ L d R B (Y \ D) i / 2 := by
    rw [(lossNorm_eq hσ hL hd R hBY i D).2,
      (CycleCircuit.specialSpin_transfer hσ hL hd R (hBY.mono_right sdiff_subset) i).2]
  simp_rw [he]
  rw [← sum_div, div_right_comm]
  exact (div_le_div_of_nonneg_right (h σ L d R B Y E V i hσ hL hd hBY.symm hi hV hpos hVM)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end Paper.WholeCost
