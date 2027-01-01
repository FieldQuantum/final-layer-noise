import Paper.ReviewS8squareCyclicLaboratory

/-!
# Exact removal of the untouched occupied sites in the Pauli comparison
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {L d K : ℕ} (B : Box L d K)


variable (σ : ℕ → Fin 4)

/-- The register in the relaxed swap expansion is the rectangle with the
untouched occupied wires removed. Untouched empty wires can stay in it. -/
def scheduledRegister := (B.sites \ B.scheduledJ σ).image siteToPoint

theorem scheduledRegister_sub : B.scheduledRegister σ ⊆ B.points :=
  image_subset_image sdiff_subset

theorem scheduledSupport_register (h : Regime L d K) :
    B.scheduledSupport σ ⊆ B.scheduledRegister σ := by
  refine image_subset_image fun x hx => ?_
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨B.allowed_sub h ha,fun hj => hn (mem_inter.mp hj).2⟩

theorem inside_register (e : Edge) (he : e ∈ B.scheduledSequence σ) :
    e.1 ∈ B.scheduledRegister σ ∧ e.2 ∈ B.scheduledRegister σ := by
  obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp (List.mem_reverse.mp he)
  obtain ⟨g,hg,hmap⟩ := List.mem_filterMap.mp ht'
  split_ifs at hmap with hG
  injection hmap with heq
  subst e
  have hn (x : Site L) (hx : x ∈ B.scheduledJ σ) : x ≠ g.1 ∧ x ≠ g.2 :=
    ((B.scheduledIdle_mem σ).mp (mem_inter.mp hx).2).2 (0+t)
      (by simpa only [Nat.zero_add] using List.mem_range.mp ht) g hg hG
  exact ⟨mem_image_of_mem _ (mem_sdiff.mpr ⟨hG.1,fun hx => (hn _ hx).1 rfl⟩),
    mem_image_of_mem _ (mem_sdiff.mpr ⟨hG.2.1,fun hx => (hn _ hx).2 rfl⟩)⟩

theorem register_flow (h : Regime L d K) :
    flowList B.points (B.scheduledSequence σ) (seedPts B.points (B.scheduledSupport σ)) =
      flowList (B.scheduledRegister σ) (B.scheduledSequence σ)
        (seedPts (B.scheduledRegister σ) (B.scheduledSupport σ)) :=
  (flowList_subset_eq (B.scheduledSupport_register σ h) (B.scheduledRegister_sub σ)
    _ (B.inside_register σ)).symm

theorem outside_weight_zero (h : Regime L d K)
    (H : Labels) (hn : ¬ H ⊆ B.scheduledRegister σ) :
    flowList B.points (B.scheduledSequence σ) (seedPts B.points (B.scheduledSupport σ)) H = 0 := by
  rw [B.register_flow σ h]
  refine flow_supported _ _ (B.inside_register σ) _ ?_ H hn
  intro S hs
  exact if_neg (fun hh => hs (hh.trans (B.scheduledSupport_register σ h)))

/-- Exact restricted mass on the register prescribed in S3B. -/
theorem restricted_without_idle (h : Regime L d K) :
    B.scheduledRestricted σ (B.scheduledSupport σ) =
    ∑ H ∈ (B.scheduledRegister σ).powerset.filter B.reaches,
      flowList (B.scheduledRegister σ) (B.scheduledSequence σ)
        (seedPts (B.scheduledRegister σ) (B.scheduledSupport σ)) H := by
  unfold scheduledRestricted
  rw [← B.register_flow σ h]
  symm
  refine sum_subset (filter_subset_filter _ (powerset_mono.mpr (B.scheduledRegister_sub σ)))
    (fun H hH hn => B.outside_weight_zero σ h H ?_)
  exact fun hh => hn (mem_filter.mpr ⟨mem_powerset.mpr hh,(mem_filter.mp hH).2⟩)


end
end Paper.ReviewSlide.Box
