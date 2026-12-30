import Paper.ReviewWholeBlocks

/-! # SM S3, assigning hits at the quarter-rate threshold -/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.CycleCircuit.Exposed
open Paper.ReviewSlide (siteCell block block_in_grid siteCell_in_grid Box boxCost)
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}

open ShellJoint (charge charge_tensor charge_signed)

variable {M : Finset (Site L)}

def assign (d K : ℕ) (v : Point) (b : Bool) (p : SupportPair ↥M) :=
  if b then v ∈ active d K p.1 else v ∉ active d K p.1 ∧ v ∈ active d K p.2

theorem assign_iff (v : Point) (p : SupportPair ↥M) :
    (∃ b ∈ (univ : Finset Bool), assign d K v b p) ↔ v ∈ active d K (occupied p) := by
  simp only [assign,mem_univ,true_and,Bool.exists_bool,Bool.false_eq_true,if_false,if_true,
    active,occupied,image_union,mem_union]
  tauto

theorem assign_unique {a b : Bool} (p : SupportPair ↥M)
    (ha : assign d K v a p) (hb : assign d K v b p) : a = b := by
  cases a <;> cases b <;> simp_all [assign]

theorem assign_factor (W : Labels) (D : Finset ↥M) (f : Point → Bool)
    (p : SupportPair ↥M) :
    (Disjoint D (occupied p) ∧ ∀ v ∈ W, assign d K v (f v) p) ↔
      ((W.filter fun v => f v = true) ⊆ active d K p.1 ∧
        Disjoint (D ∪ (W.filter fun v => ¬f v = true).biUnion (region M d K)) p.1) ∧
      ((W.filter fun v => ¬f v = true) ⊆ active d K p.2 ∧ Disjoint D p.2) := by
  rw [occupied,disjoint_union_right,disjoint_union_left,disjoint_biUnion_left]
  constructor
  · rintro ⟨⟨hd₁,hd₂⟩,ha⟩
    refine ⟨⟨?_,hd₁,?_⟩,?_,hd₂⟩
    · intro v hv
      obtain ⟨hv,hf⟩ := mem_filter.mp hv
      simpa only [assign,if_pos hf] using ha v hv
    · intro v hv
      obtain ⟨hv,hf⟩ := mem_filter.mp hv
      have h := ha v hv
      rw [assign,if_neg hf] at h
      exact (not_mem_active p.1 v).mp h.1
    · intro v hv
      obtain ⟨hv,hf⟩ := mem_filter.mp hv
      have h := ha v hv
      rw [assign,if_neg hf] at h
      exact h.2
  · rintro ⟨⟨hl,hd₁,hm⟩,hr,hd₂⟩
    refine ⟨⟨hd₁,hd₂⟩,?_⟩
    intro v hv
    by_cases hf : f v = true
    · rw [assign,if_pos hf]
      exact hl (mem_filter.mpr ⟨hv,hf⟩)
    rw [assign,if_neg hf]
    have h : v ∈ W.filter fun w => ¬f w = true := mem_filter.mpr ⟨hv,hf⟩
    exact ⟨(not_mem_active p.1 v).mpr (hm v h),hr h⟩

theorem assigned_cost (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) (f : Point → Bool) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => Disjoint D (occupied p) ∧ ∀ v ∈ W, assign d K v (f v) p) ≤
      8 * exp (W.card * (-(d:ℝ)/184320)) := by
  let A := W.filter fun v => f v = true
  let B := W.filter fun v => ¬f v = true
  have hA : A ⊆ W := filter_subset _ _
  have hB : B ⊆ W := filter_subset _ _
  have hc : A.card+B.card = W.card := filter_card_add_filter_neg_card_eq_card _
  have h₁ := one_copy_extra H hN A U (D ∪ B.biUnion (region M d K)) (hA.trans hw)
    (fun v hv w hw => hsep _ (hA hv) _ (hA hw)) (fun v hv => hu v (hA hv))
    (fun v hv => hs v (hA hv)) (fun v hv => (hD v (hA hv)).trans subset_union_left)
  have h₂ := one_copy_extra H hN B U D (hB.trans hw)
    (fun v hv w hw => hsep _ (hB hv) _ (hB hw)) (fun v hv => hu v (hB hv))
    (fun v hv => hs v (hB hv)) (fun v hv => hD v (hB hv))
  have he := funext fun p => propext (assign_factor (d := d) (K := K) W D f p)
  rw [he]
  refine (charge_tensor (circuitSignedWalsh_flipLaw L d M) i j h₁ h₂).trans_eq ?_
  rw [←hc,Nat.cast_add]
  congr 2
  ring

theorem selected_cost (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/184320))) := by
  have he : (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) =
      (fun p => Disjoint D (occupied p) ∧
        ∀ v ∈ W, ∃ b ∈ (univ : Finset Bool), assign d K v b p) := by
    funext p
    simp only [assign_iff,Finset.subset_iff,and_comm]
  rw [he,show (2:ℝ) = ((univ : Finset Bool).card:ℝ) by simp]
  apply (charge_signed (circuitSignedWalsh_flipLaw L d M) i j).assign W univ _ (assign d K)
    (fun _ _ _ _ _ _ p => assign_unique p)
  exact fun f _ => assigned_cost H hN i j W U D hw hsep hu hs hD f

open ShellJoint (hits test extra_hits test_iff)

theorem all_hits (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (ReviewSlide.count L d K))
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d K (U v) ⊆ D) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/4608000))) := by
  obtain ⟨T,hT,hsep,hsize⟩ := choose_residue W 5 (by decide)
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
      charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
        (fun p => G p ∧ Disjoint D' (occupied p)) ≤
        2^T.card * (8 * exp (T.card * (-(d:ℝ)/184320))) :=
    selected_cost H hN i j T U D' (hT.trans hw) hsep (fun v hv => hu v (hT hv))
      (fun v hv => hs v (hT hv)) (fun v hv => (hD v (hT hv)).trans h)
  have hF : F.card = (W \ T).card := by simp [F,hits,card_sigma]
  rw [show (fun p => W ⊆ active d K (occupied p) ∧ Disjoint D (occupied p)) =
    (fun p => G p ∧ Disjoint D (occupied p) ∧ test Q F (occupied p))
    from funext fun p => propext (he p)]
  refine (extra_hits (charge_signed (circuitSignedWalsh_flipLaw L d M) i j) Q F G D hb).trans ?_
  rw [hF,←mul_assoc,←pow_add,card_sdiff_add_card_eq_card hT]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by norm_num)) (by positivity)
  have h : (W.card:ℝ) ≤ 5^2 * (T.card:ℝ) := by exact_mod_cast hsize
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (d:ℝ) by positivity)]

theorem prescribed_cost (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W Z : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K)) (hz : Z ⊆ grid (ReviewSlide.count L d K))
    (hs : ∀ v ∈ W, ∃ u ∈ Z, side v u) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => W ⊆ active d K (occupied p) ∧ ∀ v ∈ Z, v ∉ active d K (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/4608000))) := by
  let U (v : Point) := if h : v ∈ W then (hs v h).choose else v
  have hU (v : Point) (hv : v ∈ W) : U v ∈ Z ∧ side v (U v) := by
    unfold U
    rw [dif_pos hv]
    exact (hs v hv).choose_spec
  let D := Z.biUnion (region M d K)
  have hD (v : Point) (hv : v ∈ W) : region M d K (U v) ⊆ D :=
    subset_biUnion_of_mem (region M d K) (hU v hv).1
  have he (S : Finset ↥M) : (∀ v ∈ Z, v ∉ active d K S) ↔ Disjoint D S := by
    simp only [not_mem_active,D,disjoint_biUnion_left]
  simp_rw [he]
  exact all_hits H hN i j W U D hw (fun v hv => hz (hU v hv).1)
    (fun v hv => (hU v hv).2) hD

end
end Paper.ReviewWhole.Variable
