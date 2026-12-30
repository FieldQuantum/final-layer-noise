import Paper.ShellCutLink

/-!
# Projected first moment for a joint shell record

The projection fixes the entire stopping record in each spatial
rectangle. Each box may use its own support test. The expectation is
over the actual independent two-qubit Haar gates, with the Walsh
density measured against the uniform output law.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.LocalGeometry
open Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L d ℓ r : ℕ} {σ : ℕ → Fin 4}

theorem Family.joint (F : Family L d ℓ (Fin r)) (M : Finset (Site L))
    (allow : Fin r → Labels → Prop)
    (hσ : Cyclic σ) (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)
    (hs : ∀ i X, allow i X → X ⊆ F.A i) :
    (avgNorm (flipMeasure σ L d M)
      (scaleCoeff (table σ L d M) (fun S => if F.Accept allow S then 1 else 0))) ^ 2 ≤
    ∏ i, ((2 : ℝ) ^ (F.J σ i).card *
      mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i)) := by
  by_cases hf : ∀ i, ∃ X, allow i X
  · rw [← F.selector_eq σ hw M allow hs]
    let C := F.cut σ hw
    by_cases he : Nonempty C.Wire
    · have hb := C.conditional_bound M (F.Accept allow) he
        (F.tag σ hw) (F.J σ) allow (F.witness σ hw M allow)
        (F.edge_inside σ hw he) (C.cone_speed he hσ) (F.count σ hw M)
      refine hb.trans (prod_le_prod ?_ ?_)
      · intro i _
        exact mul_nonneg (by positivity) (sum_nonneg fun H _ =>
          local_nonneg _ _ _ _ _ H)
      · intro i _
        exact mul_le_mul_of_nonneg_left (F.active_mass σ hw allow he i) (by positivity)
    · refine (C.no_wire_bound M (F.Accept allow) he).trans ((F.count σ hw M).trans ?_)
      exact prod_le_prod (fun _ _ => by positivity) fun i _ =>
        le_mul_of_one_le_right (by positivity) (F.no_wire_mass σ hw allow he i hs (hf i))
  · have hn : ∀ S : Finset ↥M, ¬ F.Accept allow S := fun _ h => hf fun i => ⟨_,h i⟩
    have hz : (avgNorm (flipMeasure σ L d M)
        (scaleCoeff (table σ L d M) (fun S => if F.Accept allow S then 1 else 0))) ^ 2 = 0 := by
      simp [avgNorm, series, scaleCoeff, hn]
    rw [hz]
    exact prod_nonneg fun i _ => mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _)

/-- Joint shell-record bound, indexed by the actual selected centers.
There are no nonemptiness assumptions on the center set or gate list. -/
theorem record_bound {ι : Type} [DecidableEq ι] (C : Finset ι) (M : Finset (Site L))
    (V : ι → Box) (A : ι → Labels) (I : ι → Finset Incidence)
    (allow : ι → Labels → Prop)
    (hσ : Cyclic σ) (hd : 550 ≤ d) (hℓ : 12*d ≤ 5*ℓ)
    (hV : ∀ i ∈ C, (V i).sites ⊆ grid L) (hA : ∀ i ∈ C, A i ⊆ (V i).sites)
    (hc : ∀ i ∈ C, Covers L ℓ (V i) (A i) (I i))
    (sep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ x ∈ (V i).sites, ∀ y ∈ (V j).sites,
      ∃ b, d < Nat.dist (coord b x) (coord b y))
    (hs : ∀ i ∈ C, ∀ X, allow i X → X ⊆ A i) :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M)
      (fun S => if ∀ i ∈ C, allow i ((S.image (fun x => siteToPoint x.1)) ∩ (V i).sites)
        then 1 else 0))) ^ 2 ≤
    ∏ i ∈ C, ((2:ℝ) ^ (idle σ L d (V i) (I i) (A i)).card *
      mass d (V i).sites (A i) (idle σ L d (V i) (I i) (A i))
        (backward σ L d (V i) (I i)) (allow i)) := by
  let e : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let F : Family L d ℓ (Fin C.card) := {
    V := fun i => V (e i)
    A := fun i => A (e i)
    I := fun i => I (e i)
    hV := fun i => hV _ (e i).2
    hA := fun i => hA _ (e i).2
    hc := fun i => hc _ (e i).2
    sep := fun i j hij => sep _ (e i).2 _ (e j).2
      (fun h => hij (e.injective (Subtype.ext h)))
  }
  let a : Fin C.card → Labels → Prop := fun i => allow (e i)
  let f : ι → ℝ := fun i => (2 : ℝ) ^ (idle σ L d (V i) (I i) (A i)).card *
    mass d (V i).sites (A i) (idle σ L d (V i) (I i) (A i))
      (backward σ L d (V i) (I i)) (allow i)
  have h := F.joint M a hσ (hσ.remaining_clearance hd hℓ) (fun i => hs _ (e i).2)
  have hpred : (fun S : Finset ↥M =>
      if ∀ i ∈ C, allow i ((S.image (fun x => siteToPoint x.1)) ∩ (V i).sites)
        then (1 : ℝ) else 0) =
      (fun S => if F.Accept a S then 1 else 0) := by
    funext S
    refine if_congr ⟨fun H i => H _ (e i).2, ?_⟩ rfl rfl
    intro H i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have hh := H j
    simp only [F,a,hj] at hh
    exact hh
  rw [hpred]
  refine h.trans_eq ?_
  change (∏ i : Fin C.card, f (e i)) = ∏ i ∈ C, f i
  rw [Equiv.prod_comp e (fun i => f i.1), Finset.prod_coe_sort]

end
end Paper.ShellCut
