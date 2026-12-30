import Paper.RouteRectanglesChoices
import Paper.ReviewWholeConstants

/-!
# Two-copy S3 estimate on the same cyclic circuit

Fix the residue class before expanding any neighbor choices. Resolve
each hit there in favor of the first copy whenever possible. Elsewhere
use a signed difference of two restrictions. The marks, extra averages
and their products act on the original measured set.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (depth_large)
open Paper.ReviewSlide (block_in_grid)
open Paper.ReviewWhole.Variable (Width assign assign_iff assign_unique assign_factor region
  active defects mem_active not_mem_active defects_iff q)
open Paper.ShellCut (table flipMeasure table_flipLaw)
open Paper.ShellJoint (charge charge_tensor charge_signed charge_mark neighbors)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

theorem assigned_cost (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) (f : Point → Bool) :
    charge (flipMeasure σ L d M) (table σ L d M) i j
      (fun p => Disjoint D (occupied p) ∧ ∀ v ∈ W, assign d K v (f v) p) ≤
      8 * exp (W.card * (-(d:ℝ)/184320)) := by
  let A := W.filter fun v => f v = true
  let B := W.filter fun v => ¬f v = true
  have hA : A ⊆ W := filter_subset _ _
  have hB : B ⊆ W := filter_subset _ _
  have hc : A.card+B.card = W.card := filter_card_add_filter_neg_card_eq_card _
  have h₁ := one_copy_extra hσ H hN A U (D ∪ B.biUnion (region M d K)) (hA.trans hw)
    (fun v hv w hw => hsep _ (hA hv) _ (hA hw)) (fun v hv => hu v (hA hv))
    (fun v hv => hs v (hA hv)) (fun v hv => (hD v (hA hv)).trans subset_union_left)
  have h₂ := one_copy_extra hσ H hN B U D (hB.trans hw)
    (fun v hv w hw => hsep _ (hB hv) _ (hB hw)) (fun v hv => hu v (hB hv))
    (fun v hv => hs v (hB hv)) (fun v hv => hD v (hB hv))
  have he := funext fun p => propext (assign_factor (d := d) (K := K) W D f p)
  rw [he]
  refine (charge_tensor (table_flipLaw σ L d M) i j h₁ h₂).trans_eq ?_
  rw [←hc,Nat.cast_add]
  congr 2
  ring

theorem selected_cost (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) :
    charge (flipMeasure σ L d M) (table σ L d M) i j
      (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/184320))) := by
  have he : (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) =
      (fun p => Disjoint D (occupied p) ∧
        ∀ v ∈ W, ∃ b ∈ (univ : Finset Bool), assign d K v b p) := by
    funext p
    simp only [assign_iff,Finset.subset_iff,and_comm]
  rw [he,show (2:ℝ) = ((univ : Finset Bool).card:ℝ) by simp]
  apply (charge_signed (table_flipLaw σ L d M) i j).assign W univ _ (assign d K)
    (fun _ _ _ _ _ _ p => assign_unique p)
  exact fun f _ => assigned_cost hσ H hN i j W U D hw hsep hu hs hD f

open ShellJoint (hits test extra_hits test_iff)

theorem extra_centers (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W T : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hT : T ⊆ W) (hsep : separated 5 T)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) :
    charge (flipMeasure σ L d M) (table σ L d M) i j
      (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^W.card * (8 * exp (T.card * (-(d:ℝ)/184320))) := by
  let Q := fun v (_ : ℕ) => region M d K v
  let F := hits (W \ T) (fun _ => {0})
  let G := fun p : SupportPair ↥M => T ⊆ active d K (occupied p)
  have he (p : SupportPair ↥M) :
      (W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) ↔
        G p ∧ Disjoint D (occupied p) ∧ test Q F (occupied p) := by
    rw [test_iff]
    simp only [Q,mem_singleton,forall_eq,←mem_active]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨hT.trans h,h',fun _ hv => h (mem_sdiff.mp hv).1⟩
    · rintro ⟨h,h',h''⟩
      refine ⟨fun v hv => ?_,h'⟩
      by_cases ht : v ∈ T
      · exact h ht
      exact h'' v (mem_sdiff.mpr ⟨hv,ht⟩)
  have hb (D' : Finset ↥M) (h : D ⊆ D') :
      charge (flipMeasure σ L d M) (table σ L d M) i j
        (fun p => G p ∧ Disjoint D' (occupied p)) ≤
        2^T.card * (8 * exp (T.card * (-(d:ℝ)/184320))) :=
    selected_cost hσ H hN i j T U D' (hT.trans hw) hsep (fun v hv => hu v (hT hv))
      (fun v hv => hs v (hT hv)) (fun v hv => (hD v (hT hv)).trans h)
  have hF : F.card = (W \ T).card := by simp [F,hits,card_sigma]
  rw [show (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) =
    (fun p => G p ∧ Disjoint D (occupied p) ∧ test Q F (occupied p))
    from funext fun p => propext (he p)]
  refine (extra_hits (charge_signed (table_flipLaw σ L d M) i j) Q F G D hb).trans ?_
  rw [hF,←mul_assoc,←pow_add,card_sdiff_add_card_eq_card hT]

theorem neighbor_term (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W T : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K))
    (hT : T ⊆ W) (hsep : separated 5 T) (I : Point → Labels)
    (hI : ∀ v ∈ W, I v ⊆ neighbors (ReviewSlide.count L d K) v ∧ (I v).Nonempty) :
    charge (flipMeasure σ L d M) (table σ L d M) i j
      (fun p => W ⊆ active d K (occupied p) ∧
        ∀ v ∈ W, ∀ u ∈ I v, u ∉ active d K (occupied p)) ≤
      2^W.card * (8 * exp (T.card * (-(d:ℝ)/184320))) := by
  obtain ⟨U,hU⟩ := first_neighbor hI
  let D := W.biUnion fun v => (I v).biUnion (region M d K)
  have hD (v : Point) (hv : v ∈ W) : region M d K (U v) ⊆ D :=
    (subset_biUnion_of_mem (region M d K) (hU v hv).1).trans
      (subset_biUnion_of_mem (fun w => (I w).biUnion (region M d K)) hv)
  have he (S : Finset ↥M) : (∀ v ∈ W, ∀ u ∈ I v, u ∉ active d K S) ↔ Disjoint D S := by
    simp only [not_mem_active,D,disjoint_biUnion_left]
  simp_rw [he]
  exact extra_centers hσ H hN i j W T U D hw hT hsep
    (fun v hv => (hU v hv).2.1) (fun v hv => (hU v hv).2.2.1) hD

/-- The two factors per center and the nonempty subsets of the actual
physical neighbors are counted separately before absorption. -/
theorem defect_expansion (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W T : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K))
    (hT : T ⊆ W) (hsep : separated 5 T) :
    (∫ u, rootCost (table σ L d M) i j (fun S => mark W (defects d K S)) u
      ∂flipMeasure σ L d M) ≤
      (∏ v ∈ W, ((2:ℝ)^(neighbors (ReviewSlide.count L d K) v).card - 1)) *
        (2^W.card * (8 * exp (T.card * (-(d:ℝ)/184320)))) := by
  have he (p : SupportPair ↥M) :
      W ⊆ defects d K (occupied p) ↔ W ⊆ active d K (occupied p) ∧
        ∀ v ∈ W, ∃ u ∈ neighbors (ReviewSlide.count L d K) v, u ∉ active d K (occupied p) := by
    rw [defects_iff]
    simp [ShellJoint.pending]
  rw [charge_mark,funext fun p => propext (he p)]
  exact neighbor_branches (charge_signed (table_flipLaw σ L d M) i j)
    (fun p => active d K (occupied p)) W (fun p => W ⊆ active d K (occupied p))
    (neighbor_term hσ H hN i j W T hw hT hsep)

/-- The displayed chain in S3. The first exponential still uses the
actual cardinality of the selected class. -/
theorem defect_series (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W T : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K))
    (hT : T ⊆ W) (hsep : separated 5 T) (ht : W.card ≤ 25*T.card) :
    let a := (d:ℝ)/92160
    let x := 8 * 30^W.card * exp (-a*T.card/2)
    let y := 8 * exp (-(a/50-log 30)*W.card)
    (∫ u, rootCost (table σ L d M) i j (fun S => mark W (defects d K S)) u
      ∂flipMeasure σ L d M) ≤ x ∧ x ≤ y ∧ y ≤ 8 * (q d)^W.card := by
  obtain ⟨he,hu,hq⟩ := ReviewWhole.thirty (c := (d:ℝ)/9216000) ht
    (ReviewWhole.log_thirty H.deep).2 (by linarith)
  rw [←neg_div] at hq
  refine ⟨?_,hu,hq⟩
  rw [← he,show -((d:ℝ)/92160)*T.card/2 = T.card * (-(d:ℝ)/184320) by ring]
  exact (defect_expansion hσ H hN i j W T hw hT hsep).trans
    (mul_le_mul_of_nonneg_right (choices_le _ W) (by positivity))

theorem defect_cost (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K)) :
    (∫ u, rootCost (table σ L d M) i j (fun S => mark W (defects d K S)) u
      ∂flipMeasure σ L d M) ≤ 8 * (q d)^W.card := by
  obtain ⟨c,_,_,hT,hs,ht⟩ := largest W
  obtain ⟨ha,hb,hc⟩ := defect_series hσ H hN i j W _ hw hT hs ht
  exact ha.trans (hb.trans hc)

theorem joint (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M) :
    Joint (flipMeasure σ L d M) (table σ L d M) i j
      (grid (ReviewSlide.count L d K)) (defects d K) (q d) := by
  refine ⟨?_,cost_integrable (table_flipLaw σ L d M).bounded i j,
    defect_cost hσ H hN i j⟩
  intro S v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  exact block_in_grid (le_trans (by decide) (depth_large H.deep)) H.positive hN x.1

end
end Paper.RouteRectangles
