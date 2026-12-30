import Paper.ReviewWholeJoint
import Paper.ReviewWholeBit

/-! # SM S3, the enlarged partition for special-unitary gates -/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid
open Paper.CycleCircuit Paper.CycleCircuit.WalshCost
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.ReviewSlide (block block_in_grid)
open scoped Classical
noncomputable section

variable {L d K : ℕ} {M : Finset (Site L)}

theorem size (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) :
    2 ≤ L ∧ 4 ≤ d := by
  have hd₀ := depth_large H.deep
  have hk := H.positive
  unfold ReviewSlide.count at hN
  rw [Nat.le_div_iff_mul_le (by positivity)] at hN
  exact ⟨le_trans (by nlinarith : 2 ≤ 1 * (20*d*K)) hN,by omega⟩

theorem physical_sides (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v)) :
    L1 d R M (fun S => ∏ v ∈ W, ShellJoint.flag (v ∈ active d K S ∧ U v ∉ active d K S)) ≤
      exp (-(d:ℝ)/92160 * W.card) := by
  obtain ⟨hL,hd₄⟩ := size H hN
  rw [L1_eq hL hd₄,mul_comm _ (W.card:ℝ),exp_nat_mul]
  have he (S : Finset ↥M) :
      (∏ v ∈ W, ShellJoint.flag (v ∈ active d K S ∧ U v ∉ active d K S)) =
      ShellJoint.flag (∀ v ∈ W, Exposed.selected K v (U v) (pattern d K S)) := by
    rw [ShellJoint.flag_all]
    exact prod_congr rfl fun v _ => by
      rw [selected_iff_active (by omega) H.positive hN]
  simp_rw [he]
  exact one_copy H hN M W U hw hsep hu hs

theorem physical_joint (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (R : Site L → Gate Qubit) (i j : ↥M) (W : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K)) :
    Lcost d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) ≤
      8 * exp (-(d:ℝ)/9216000 * W.card) := by
  obtain ⟨hL,hd₄⟩ := size H hN
  have he : (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) =
      unionWeight (fun S : Finset ↥M => mark W (defects d K S)) := by
    funext p
    unfold unionWeight
    dsimp only
    rw [←ShellJoint.flag_all,mark,ShellJoint.flag]
    by_cases h : W ⊆ defects d K (occupied p)
    · rw [if_pos h,if_pos (Finset.subset_iff.mp h)]
    · rw [if_neg h,if_neg (fun hh => h (Finset.subset_iff.mpr hh))]
  rw [he,Lcost_eq hL hd₄,cost_union,mul_comm _ (W.card:ℝ),exp_nat_mul]
  exact defect_cost H hN i j W hw

theorem physical_hole (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : unread (block L d K) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (block L d K i) (block L d K j)
    let A := factor (q d) (ReviewSlide.count L d K) R P.card
    specialCov standard L d W F i j ≤ 32 * A ∧
    specialDelta standard L d W F i j ≤ 16 * A := by
  intro R A
  obtain ⟨hL,hd₄⟩ := size H hN
  have hspin : specialCov standard L d W F i j ≤ 32 * A := by
    rw [(specialCov_transfer standard_cyclic hL hd₄ W hj i).2,
      standard_meanResidual, SlidingCost.meanResidual_singleton_eq_pairMean hij hi hj]
    let S := insert i (insert j F)
    let a : ↥S := ⟨i,mem_insert_self _ _⟩
    let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    rw [unread_iff] at hu
    have hpun : ∀ x : ↥S, block L d K x.val ∉ P := fun x => hu x.val x.property
    have hspan := blockGap_span (block L d K a.val) (block L d K b.val)
    exact measured_pair (block := fun x : ↥S => block L d K x.val)
      (fun x => block_in_grid (by omega) H.positive hN x.val) hp hpun hs hspan
      (fun _ _ hx y hy h => mem_filter.mpr ⟨hx,y,(mem_sdiff.mp hy).1,h,(mem_sdiff.mp hy).2⟩)
      (local_moments (by omega) H.positive hN S) (joint H hN a b) (exp_pos _) (q_small H)
  exact ⟨hspin,by rw [specialCov_eq_delta] at hspin; linarith⟩

/-- Fix any admissible δ before choosing the lattice. A single depth
threshold suffices for all sizes, unread sets, endpoints and bases. -/
theorem enlarged {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 3*δ^2*log 2 ≤ (1/23040)/8) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      let K := ⌊δ * √(d:ℝ)⌋₊
      9*K^2 ≤ d ∧ δ * √(d:ℝ) / 2 ≤ K ∧
      Exposed.tolerance K * log (d:ℝ) ≤ 32/δ * (log (d:ℝ))^2 / √(d:ℝ) ∧
      ∀ L, 1 ≤ ReviewSlide.count L d K →
        ∀ (R : Site L → Gate Qubit) (M : Finset (Site L)) (i j : ↥M)
          (W : Labels), W ⊆ grid (ReviewSlide.count L d K) →
        Lcost d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ defects d K (occupied p))) ≤
          8 * exp (-(d:ℝ)/9216000 * W.card) := by
  obtain ⟨d₀,h⟩ := eventually_width hδ hu (by linarith)
  refine ⟨d₀,?_⟩
  intro d hd K
  obtain ⟨H,hl⟩ := h d hd
  exact ⟨H.small,hl,H.tolerance_scale hδ hl,
    fun _ hN R _ i j W hw => physical_joint H hN R i j W hw⟩

end
end Paper.ReviewWhole.Variable
