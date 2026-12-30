import Paper.RouteRectanglesLattice

/-!
# Both S3 widths on all physical grids

The constants in the two-point estimate are explicit. The lower depth
threshold in the enlarged regime depends only on the choice of δ. In
particular the gate order, basis rotations and conditioning set do not
enter the choice of threshold.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.ReviewWhole.Variable (Width q eventually_width)
open Paper.ReviewWhole (factor quarter_regime)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

theorem bits_all_sizes (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (W : Labels) (hw : W ⊆ grid (count L d K)) :
    let g := fun p : SupportPair ↥M => ∏ v ∈ W, ShellJoint.flag (v ∈ boundary d K (occupied p))
    Integrable (bitSum σ d R M i j g) (productHaar (Index σ L d)) ∧
    (∫ S, bitSum σ d R M i j g S ∂productHaar (Index σ L d)) ≤
      2 * exp (-(d:ℝ)/9216000 * W.card) := by
  intro g
  have hL := size_of_endpoints (show i.val ≠ j.val from fun e => hij (Subtype.ext e))
  have hd : 4 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  obtain ⟨hi,he⟩ := bit_normalization hσ hL hd R hij g
  refine ⟨hi,?_⟩
  rw [he]
  exact (mul_le_mul_of_nonneg_left (joint_all_sizes hσ H R hij W hw)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

theorem hole_all_sizes (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (count L d K))
    (hu : unread (location L d K) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (location L d K i) (location L d K j)
    let A := factor (q d) (count L d K) R P.card
    specialCov σ L d W F i j ≤ 32 * A ∧ specialDelta σ L d W F i j ≤ 16 * A := by
  by_cases h : 2 ≤ ReviewSlide.count L d K
  · have hn : 1 ≤ ReviewSlide.count L d K := by omega
    have he : location L d K = ReviewSlide.block L d K := funext fun _ => if_pos h
    rw [he] at hu
    rw [count,max_eq_right hn] at hp
    simp only [he,count,max_eq_right hn]
    exact physical_hole hσ H hn W F i j P hij hi hj hp hu hs
  intro R A
  have hspin : specialCov σ L d W F i j ≤ 32 * A := by
    have hd : 4 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
    refine (specialCov_le_one hσ (size_of_endpoints hij) hd W hj i).trans ?_
    simp only [A,R,factor,count,max_eq_left (show ReviewSlide.count L d K ≤ 1 by omega),
      location,if_neg h,blockGap,natDist,Nat.sub_self,Nat.add_zero,max_self,
      Nat.cast_zero,Nat.cast_one,mul_zero,exp_zero,one_pow,one_mul]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (le_add_of_nonneg_right (exp_pos _).le)
  exact ⟨hspin,by rw [specialCov_eq_delta] at hspin; linarith⟩

/-- The high-depth auxiliary lemma with the original fourth-root count,
one block on small lattices and an arbitrary final phase. -/
theorem fourth_root_joint (hσ : DepthGeometry.Cyclic σ) (hd : Local.threshold ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (W : Labels) (hw : W ⊆ grid (coarseCount L d)) :
    Lcost σ d R M i j
      (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ boundary d (K_of_d d) (occupied p))) ≤
      8 * exp (-(d:ℝ)/9216000 * W.card) :=
  joint_all_sizes hσ (quarter_regime hd) R hij W hw

theorem fourth_root_hole (hσ : DepthGeometry.Cyclic σ) (hd : Local.threshold ≤ d)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (coarseCount L d))
    (hu : unread (coarseBlock L d) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (coarseBlock L d i) (coarseBlock L d j)
    let A := (coarseCount L d:ℝ)^2 * exp (-log 2 * R) +
      exp (-(((d:ℝ)/9216000-log 2)/24) * P.card)
    specialCov σ L d W F i j ≤ 32 * A ∧ specialDelta σ L d W F i j ≤ 16 * A := by
  have ht := hole_all_sizes hσ (quarter_regime hd) W F i j P hij hi hj hp hu hs
  simp only [factor,(hole_rate (quarter_regime hd)).1] at ht
  exact ht

/-- The stopping, assignment and signed-boundary estimates all use the
same enlarged grid. The displayed width restrictions are sufficient. -/
theorem enlarged {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 3*δ^2*log 2 ≤ (1/23040)/8) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, let K := ⌊δ * √(d:ℝ)⌋₊
      9*K^2 ≤ d ∧ δ * √(d:ℝ) / 2 ≤ K ∧
      Exposed.tolerance K * log (d:ℝ) ≤ 32/δ * (log (d:ℝ))^2 / √(d:ℝ) ∧
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ L (R : Site L → Gate Qubit),
      (∀ (M : Finset (Site L)) (W : Labels) (U : Point → Point),
        W ⊆ grid (count L d K) → separated 5 W →
        (∀ v ∈ W, U v ∈ grid (count L d K)) → (∀ v ∈ W, side v (U v)) →
        L1 σ d R M (fun S => ∏ v ∈ W,
          ShellJoint.flag (v ∈ occupiedBlocks d K S ∧ U v ∉ occupiedBlocks d K S)) ≤
            exp (-(d:ℝ)/92160 * W.card)) ∧
      (∀ (M : Finset (Site L)) (i j : ↥M), i ≠ j →
        ∀ W ⊆ grid (count L d K),
        Lcost σ d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ boundary d K (occupied p))) ≤
          8 * exp (-(d:ℝ)/9216000 * W.card)) ∧
      (∀ (F : Finset (Site L)) (i j : Site L) (P : Labels),
        i ≠ j → i ∉ F → j ∉ F → P ⊆ grid (count L d K) →
        unread (location L d K) (insert i (insert j F)) P → separate P →
        let r := blockGap (location L d K i) (location L d K j)
        let A := factor (q d) (count L d K) r P.card
        specialCov σ L d R F i j ≤ 32 * A ∧ specialDelta σ L d R F i j ≤ 16 * A) := by
  obtain ⟨d₀,h⟩ := eventually_width hδ hu (by linarith)
  refine ⟨d₀,?_⟩
  intro d hd K
  obtain ⟨H,hl⟩ := h d hd
  exact ⟨H.small,hl,H.tolerance_scale hδ hl,fun hσ _ R =>
    ⟨sides_all_sizes hσ H R,fun _ _ _ hij => joint_all_sizes hσ H R hij,
      hole_all_sizes hσ H R⟩⟩

end
end Paper.RouteRectangles
