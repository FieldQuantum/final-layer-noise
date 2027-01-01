import Paper.CycleCircuitExposedBlocks

/-!
# Disjoint assignment of exposed-side hits to the two Walsh copies

If both copies hit the block, the hit belongs to the first. All extra
misses are retained, even when they coincide with other constraints.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


open ShellJoint (charge charge_tensor charge_signed)

variable {M : Finset (Site L)}

def assign (d : ℕ) (v : Point) (b : Bool) (p : SupportPair ↥M) :=
  if b then v ∈ active d p.1 else v ∉ active d p.1 ∧ v ∈ active d p.2

theorem assign_iff (v : Point) (p : SupportPair ↥M) :
    (∃ b ∈ (univ : Finset Bool), assign d v b p) ↔ v ∈ active d (occupied p) := by
  simp only [assign,mem_univ,true_and,Bool.exists_bool,Bool.false_eq_true,if_false,if_true,
    active,occupied,image_union,mem_union]
  tauto

theorem assign_unique {a b : Bool} (p : SupportPair ↥M)
    (ha : assign d v a p) (hb : assign d v b p) : a = b := by
  cases a <;> cases b <;> simp_all [assign]

theorem assign_factor (W : Labels) (D : Finset ↥M) (f : Point → Bool)
    (p : SupportPair ↥M) :
    (Disjoint D (occupied p) ∧ ∀ v ∈ W, assign d v (f v) p) ↔
      ((W.filter fun v => f v = true) ⊆ active d p.1 ∧
        Disjoint (D ∪ (W.filter fun v => ¬f v = true).biUnion (region M d)) p.1) ∧
      ((W.filter fun v => ¬f v = true) ⊆ active d p.2 ∧ Disjoint D p.2) := by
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

theorem assigned_cost (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (N_of_Ld L d)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d (U v) ⊆ D) (f : Point → Bool) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => Disjoint D (occupied p) ∧ ∀ v ∈ W, assign d v (f v) p) ≤
      8 * exp (W.card * (-(d:ℝ)/200000)) := by
  let A := W.filter fun v => f v = true
  let B := W.filter fun v => ¬f v = true
  have hA : A ⊆ W := filter_subset _ _
  have hB : B ⊆ W := filter_subset _ _
  have hc : A.card+B.card = W.card := filter_card_add_filter_neg_card_eq_card _
  have h₁ := one_copy_extra hd hN A U (D ∪ B.biUnion (region M d)) (hA.trans hw)
    (fun v hv w hw => hsep _ (hA hv) _ (hA hw)) (fun v hv => hu v (hA hv))
    (fun v hv => hs v (hA hv)) (fun v hv => (hD v (hA hv)).trans subset_union_left)
  have h₂ := one_copy_extra hd hN B U D (hB.trans hw)
    (fun v hv w hw => hsep _ (hB hv) _ (hB hw)) (fun v hv => hu v (hB hv))
    (fun v hv => hs v (hB hv)) (fun v hv => hD v (hB hv))
  have he := funext fun p => propext (assign_factor (d := d) W D f p)
  rw [he]
  refine (charge_tensor (circuitSignedWalsh_flipLaw L d M) i j h₁ h₂).trans_eq ?_
  rw [←hc,Nat.cast_add]
  congr 2
  ring

theorem selected_cost (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (N_of_Ld L d)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d (U v) ⊆ D) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => W ⊆ active d (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/200000))) := by
  have he : (fun p => W ⊆ active d (occupied p) ∧ Disjoint D (occupied p)) =
      (fun p => Disjoint D (occupied p) ∧
        ∀ v ∈ W, ∃ b ∈ (univ : Finset Bool), assign d v b p) := by
    funext p
    simp only [assign_iff,Finset.subset_iff,and_comm]
  rw [he,show (2:ℝ) = ((univ : Finset Bool).card:ℝ) by simp]
  apply (charge_signed (circuitSignedWalsh_flipLaw L d M) i j).assign W univ _ (assign d)
    (fun _ _ _ _ _ _ p => assign_unique p)
  exact fun f _ => assigned_cost hd hN i j W U D hw hsep hu hs hD f

end
end Paper.CycleCircuit.Exposed
