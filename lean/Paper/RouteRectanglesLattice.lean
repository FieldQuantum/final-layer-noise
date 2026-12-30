import Paper.RouteRectanglesPair
import Paper.ReviewSlideCyclicFourth

/-!
# The S3 single-block convention, at both widths

Use the floor quotient for the physical partition when it is at least
two and one whole-lattice block otherwise. No two-point hypothesis is
required in the small-grid branch.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid Paper.CycleCircuit
open Paper.SpecialUnitary
open Paper.ReviewWhole.Variable (Width)
open Paper.CycleCircuit.WalshCost (value lawMean productWeight)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

def count (L d K : ℕ) := max 1 (ReviewSlide.count L d K)

def location (L d K : ℕ) (x : Site L) :=
  if 2 ≤ ReviewSlide.count L d K then ReviewSlide.block L d K x else (0,0)

def occupiedBlocks (d K : ℕ) (S : Finset ↥M) : Labels :=
  S.image fun x => location L d K x.val

def boundary (d K : ℕ) (S : Finset ↥M) : Labels :=
  (occupiedBlocks d K S).filter fun v =>
    ∃ u ∈ grid (count L d K), side v u ∧ u ∉ occupiedBlocks d K S

theorem location_mem (H : Width d K) (x : Site L) :
    location L d K x ∈ grid (count L d K) := by
  unfold location count
  split_ifs with h
  · rw [max_eq_right (by omega : 1 ≤ ReviewSlide.count L d K)]
    exact ReviewSlide.block_in_grid (le_trans (by decide) (Local.depth_large H.deep))
      H.positive (by omega) x
  · exact grid_mem.mpr ⟨by simp,by simp⟩

theorem fourth_root_geometry (L d : ℕ) :
    count L d (K_of_d d) = coarseCount L d ∧
    location L d (K_of_d d) = coarseBlock L d := ⟨rfl,rfl⟩

theorem occupies (h : 2 ≤ ReviewSlide.count L d K) (S : Finset ↥M) :
    occupiedBlocks d K S = ReviewWhole.Variable.active d K S := by
  simp only [occupiedBlocks,location,if_pos h,ReviewWhole.Variable.active]

theorem boundary_eq (h : 2 ≤ ReviewSlide.count L d K) (S : Finset ↥M) :
    boundary d K S = ReviewWhole.Variable.defects d K S := by
  simp only [boundary,count,max_eq_right (show 1 ≤ ReviewSlide.count L d K by omega),
    occupies h,ReviewWhole.Variable.defects]

theorem singleton_point (h : ¬ 2 ≤ ReviewSlide.count L d K)
    {u : Point} (hu : u ∈ grid (count L d K)) : u = (0,0) := by
  rw [count,max_eq_left (show ReviewSlide.count L d K ≤ 1 by omega),grid_mem] at hu
  exact Prod.ext (show u.1 = 0 by omega) (show u.2 = 0 by omega)

theorem boundary_empty (h : ¬ 2 ≤ ReviewSlide.count L d K) (S : Finset ↥M) :
    boundary d K S = ∅ := by
  refine eq_empty_iff_forall_not_mem.mpr ?_
  intro v hv
  obtain ⟨hv,u,hu,_,hn⟩ := mem_filter.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact hn (mem_image.mpr ⟨x,hx,(if_neg h : location L d K x.val = (0,0)).trans
    (singleton_point h hu).symm⟩)

/-- An empty product selects the full density, including at a single
physical site without a final two-qubit gate. -/
theorem full_density (σ : ℕ → Fin 4) (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L)) :
    L1 σ d R M (fun _ => 1) = 1 := by
  have he (S : Index σ L d → SU4) :
      lawMean M (fun m z => |value m (fun _ => 1) z|) (measurement σ L d R S) = 1 := by
    have hh := ReviewSlideCyclic.empty_physical σ
      (Fin.elim0 : Fin 0 → ReviewSlide.Box L d 1) M R S
    simp only [ReviewSlide.familyL1,IsEmpty.forall_iff,if_true] at hh
    simp only [lawMean,WalshCost.value,mul_one]
    exact hh
  unfold L1
  simp_rw [he]
  simp

theorem sides_all_sizes (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (R : Site L → Gate Qubit) (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (count L d K)) (hs : ∀ v ∈ W, side v (U v)) :
    L1 σ d R M (fun S => ∏ v ∈ W,
      ShellJoint.flag (v ∈ occupiedBlocks d K S ∧ U v ∉ occupiedBlocks d K S)) ≤
        exp (-(d:ℝ)/92160 * W.card) := by
  by_cases h : 2 ≤ ReviewSlide.count L d K
  · have hn : 1 ≤ ReviewSlide.count L d K := by omega
    rw [count,max_eq_right hn] at hw hu
    simp_rw [occupies h]
    exact physical_sides hσ H hn R M W U hw hsep hu hs
  rcases W.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simp only [prod_empty,full_density,card_empty,Nat.cast_zero,mul_zero,exp_zero,le_refl]
  have he : U v = v := (singleton_point h (hu v hv)).trans (singleton_point h (hw hv)).symm
  have hh (S : Finset ↥M) :
      (∏ w ∈ W, ShellJoint.flag (w ∈ occupiedBlocks d K S ∧ U w ∉ occupiedBlocks d K S)) = 0 :=
    prod_eq_zero hv (by simp [ShellJoint.flag,he])
  simp_rw [hh]
  simpa [L1,lawMean,WalshCost.value] using (exp_pos (-(d:ℝ)/92160 * W.card)).le

theorem joint_all_sizes (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (W : Labels) (hw : W ⊆ grid (count L d K)) :
    Lcost σ d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag (v ∈ boundary d K (occupied p))) ≤
      8 * exp (-(d:ℝ)/9216000 * W.card) := by
  by_cases h : 2 ≤ ReviewSlide.count L d K
  · have hn : 1 ≤ ReviewSlide.count L d K := by omega
    rw [count,max_eq_right hn] at hw
    simp_rw [boundary_eq h]
    exact physical_joint hσ H hn R i j W hw
  rcases W.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · have hL := size_of_endpoints (show i.val ≠ j.val from fun e => hij (Subtype.ext e))
    have hd : 4 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
    have he : productWeight (fun _ : Finset ↥M => 1) (fun _ => 1) = fun _ => 1 := by
      funext p
      simp [productWeight]
    simpa only [he,full_density,mul_one,sqrt_one,prod_empty,card_empty,Nat.cast_zero,
      mul_zero,exp_zero] using physical_product hσ hL hd R hij (fun _ => 1) (fun _ => 1)
  have he (p : SupportPair ↥M) :
      (∏ w ∈ W, ShellJoint.flag (w ∈ boundary d K (occupied p))) = 0 :=
    prod_eq_zero hv (by simp [boundary_empty h,ShellJoint.flag])
  simp_rw [he]
  simp only [Lcost,lawMean,WalshCost.D,zero_mul,sum_const_zero,abs_zero,sqrt_zero,integral_zero]
  positivity

end
end Paper.RouteRectangles
