import Paper.ReviewSlideCyclicVector

/-!
# The selected Walsh series at an individual physical record
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

open Paper.ReviewSlide.Cut (weight joint weight_born joint_born bit_match)

namespace Record
variable (P : Plan L d K r) (M : Finset (Site L))

def exterior (z : ↥M → Bool) : ↥(M \ P.region) → Bool :=
  fun v => z ⟨v.1,(mem_sdiff.mp v.2).1⟩

def inside (z : ↥M → Bool) : ↥(P.kept M) → Bool :=
  fun v => z ⟨v.1,(mem_inter.mp v.2).2⟩

theorem disjoint_parts : Disjoint (P.kept M) (M \ P.region) := by
  exact disjoint_left.mpr fun _ ha he => (mem_sdiff.mp he).2
    (P.allowed_sub (mem_inter.mp ha).1)

theorem character_split (φ : State (Site L)) (z : ↥M → Bool) :
    series (scaleCoeff (signedWalsh (Plan.subLaw M (bornProb φ))) (P.selector M)) z =
      ∑ SA ∈ univ.filter (P.keep M), ∑ SE : Finset ↥(M \ P.region),
        walsh (bornProb φ) ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
          character (exterior P M z) SE * character (inside P M z) SA := by
  let E_sites := M \ P.region
  let A_kept := P.kept M
  let keep := P.keep M
  have hdisj_AE := disjoint_parts P M
  have hwalsh (T : Finset ↥M) :
      walsh (Plan.subLaw M (bornProb φ)) T = walsh (bornProb φ) (T.image Subtype.val) := by
    rw [walsh_bornProb_eq_expectZ,← Projector.walsh_weight]
    have hw : Plan.subLaw M (bornProb φ) = fun z => weight M z φ := funext fun z => by
      rw [weight_born]
      rfl
    rw [hw]
  let embedEA : (Finset {x : Site L // x ∈ E_sites} × Finset {x : Site L // x ∈ A_kept}) →
      Finset {x : Site L // x ∈ M} := fun ⟨SE, SA⟩ =>
    (SE.image fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩) ∪ (SA.image fun v => ⟨v.1, (mem_inter.mp v.2).2⟩)
  unfold series scaleCoeff Plan.selector
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter (p := fun S : Finset {x : Site L // x ∈ M} =>
    (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
    keep (univ.filter fun a : {x : Site L // x ∈ A_kept} => ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S))]
  rw [Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => embedEA p) ?_ ?_ ?_ ?_
  · rintro ⟨SE, SA⟩ hp
    have hSA : keep SA := (mem_filter.mp (mem_product.mp hp).2).2
    have himg_sub : (embedEA (SE, SA)).image Subtype.val ⊆ E_sites ∪ A_kept := by
      intro x hx
      rcases mem_image.mp hx with ⟨v, hv, rfl⟩
      rcases mem_union.mp hv with hvE | hvA
      · rcases mem_image.mp hvE with ⟨w, _, heq⟩; exact mem_union_left _ (heq ▸ w.2)
      · rcases mem_image.mp hvA with ⟨w, _, heq⟩; exact mem_union_right _ (heq ▸ w.2)
    have hfiltA : (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
        ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ embedEA (SE, SA)) = SA := by
      ext a
      simp only [mem_filter, mem_univ, true_and, embedEA, mem_union, mem_image, Subtype.mk.injEq]
      constructor
      · rintro (⟨w, _, hw⟩ | ⟨w, hw, heq⟩)
        · exact absurd (hw ▸ w.2) (Finset.disjoint_left.mp hdisj_AE a.2)
        · exact (Subtype.ext heq) ▸ hw
      · intro ha; exact Or.inr ⟨a, ha, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, himg_sub, hfiltA.symm ▸ hSA⟩
  · rintro ⟨SE₁, SA₁⟩ _ ⟨SE₂, SA₂⟩ _ heq
    dsimp only at heq
    apply Prod.ext
    · ext e
      have hm : (⟨e.1, (mem_sdiff.mp e.2).1⟩ : {x : Site L // x ∈ M}) ∈ embedEA (SE₁, SA₁) ↔
          ⟨e.1, (mem_sdiff.mp e.2).1⟩ ∈ embedEA (SE₂, SA₂) := by rw [heq]
      simp only [embedEA, mem_union, mem_image, Subtype.mk.injEq] at hm
      have hnoA : ∀ (SA : Finset {x : Site L // x ∈ A_kept}),
          ¬ ∃ w ∈ SA, w.1 = e.1 := fun SA ⟨w, _, hw⟩ =>
        Finset.disjoint_left.mp hdisj_AE w.2 (hw ▸ e.2)
      simp only [hnoA, or_false] at hm
      exact ⟨fun h => by rcases hm.mp ⟨e, h, rfl⟩ with ⟨w, hw, hwe⟩; exact (Subtype.ext hwe) ▸ hw,
             fun h => by rcases hm.mpr ⟨e, h, rfl⟩ with ⟨w, hw, hwe⟩; exact (Subtype.ext hwe) ▸ hw⟩
    · ext a
      have hm : (⟨a.1, (mem_inter.mp a.2).2⟩ : {x : Site L // x ∈ M}) ∈ embedEA (SE₁, SA₁) ↔
          ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ embedEA (SE₂, SA₂) := by rw [heq]
      simp only [embedEA, mem_union, mem_image, Subtype.mk.injEq] at hm
      have hnoE : ∀ (SE : Finset {x : Site L // x ∈ E_sites}),
          ¬ ∃ w ∈ SE, w.1 = a.1 := fun SE ⟨w, _, hw⟩ =>
        Finset.disjoint_left.mp hdisj_AE a.2 (hw ▸ w.2)
      simp only [hnoE, false_or] at hm
      exact ⟨fun h => by rcases hm.mp ⟨a, h, rfl⟩ with ⟨w, hw, hwa⟩; exact (Subtype.ext hwa) ▸ hw,
             fun h => by rcases hm.mpr ⟨a, h, rfl⟩ with ⟨w, hw, hwa⟩; exact (Subtype.ext hwa) ▸ hw⟩
  · intro S hS
    have ⟨hsub, hkeep⟩ := (mem_filter.mp hS).2
    let SE : Finset {x : Site L // x ∈ E_sites} := univ.filter fun e => ⟨e.1, (mem_sdiff.mp e.2).1⟩ ∈ S
    let SA : Finset {x : Site L // x ∈ A_kept} := univ.filter fun a => ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S
    refine ⟨(SE, SA), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hkeep⟩⟩, ?_⟩
    ext v
    simp only [embedEA, SE, SA, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩) <;> assumption
    · intro hv
      rcases mem_union.mp (hsub (mem_image_of_mem _ hv)) with hvE | hvA
      · exact Or.inl ⟨⟨v.1, hvE⟩, hv, rfl⟩
      · exact Or.inr ⟨⟨v.1, hvA⟩, hv, rfl⟩
  · rintro ⟨SE, SA⟩ _
    unfold signedWalsh
    rw [hwalsh]
    have himg : (embedEA (SE, SA)).image Subtype.val = (SE.image Subtype.val) ∪ (SA.image Subtype.val) := by
      ext x
      simp only [embedEA, mem_image, mem_union]
      constructor
      · rintro ⟨v, ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
        · exact Or.inl ⟨e, he, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨⟨e.1, (mem_sdiff.mp e.2).1⟩, Or.inl ⟨e, he, rfl⟩, rfl⟩
        · exact ⟨⟨a.1, (mem_inter.mp a.2).2⟩, Or.inr ⟨a, ha, rfl⟩, rfl⟩
    rw [himg]
    have hdisj_img : Disjoint (SE.image fun v : {x : Site L // x ∈ E_sites} =>
          (⟨v.1, (mem_sdiff.mp v.2).1⟩ : {x : Site L // x ∈ M}))
        (SA.image fun v : {x : Site L // x ∈ A_kept} =>
          (⟨v.1, (mem_inter.mp v.2).2⟩ : {x : Site L // x ∈ M})) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases mem_image.mp hv1 with ⟨e, _, rfl⟩
      rcases mem_image.mp hv2 with ⟨a, _, ha⟩
      exact Finset.disjoint_left.mp hdisj_AE a.2 ((congrArg Subtype.val ha) ▸ e.2)
    have hch : character z (embedEA (SE, SA)) = character (exterior P M z) SE * character (inside P M z) SA := by
      unfold embedEA character
      rw [Finset.prod_union hdisj_img]
      congr 1
      · exact Finset.prod_image (f := fun x : {x : Site L // x ∈ M} => signBit (z x))
          fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∈ M} → Site L) h)
      · exact Finset.prod_image (f := fun x : {x : Site L // x ∈ M} => signBit (z x))
          fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∈ M} → Site L) h)
    rw [hch, mul_assoc]

end Record

end
end Paper.ReviewSlideCyclic
