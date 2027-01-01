import Paper.ReviewSlideCyclicMarks

/-!
# A joint conditional moment and sharp product of restricted masses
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

variable {W : Type} [DecidableEq W] [Fintype W]
/-- Transfer each active-register sum to the corresponding physical box.
The full rectangle may contain sites absent from the active register. -/
theorem local_mass (B : Box L d K) (tag : W → Fin r) (φ : W → Point)
    (hφ : Function.Injective φ) (U : Finset W)
    (e : ℕ → W × W) (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (marks : Fin r → Set (Set W)) (i : Fin r)
    (hV : imagePart tag φ univ i ⊆ B.points)
    (hes : localList tag φ e t i = (B.scheduledSequence σ))
    (hr : ∀ H ∈ permitted tag (fun j => {e j}) t marks i, B.reaches (H.val.image φ)) :
    (∑ H ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i H) ≤
      B.scheduledRestricted σ (imagePart tag φ U i) := by
  let V := imagePart tag φ univ i
  let X := imagePart tag φ U i
  let R := permitted tag (fun j => {e j}) t marks i
  have hU : X ⊆ V := image_subset_image (filter_subset_filter _ (subset_univ _))
  let g : Piece tag i → Labels := fun H => H.val.image φ
  have hinj : Function.Injective g := fun _ _ heq => Subtype.ext (image_injective hφ heq)
  have hsub : R.image g ⊆ B.points.powerset.filter B.reaches := by
    intro S hS
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr
      ((image_subset_image (mem_powerset.mp H.2)).trans hV),hr _ hH⟩
  let w := flowList B.points (B.scheduledSequence σ) (seedPts B.points X)
  have heq (H : Piece tag i) : localWeight tag U e t i H = w (g H) := by
    rw [localWeight_eq_flowList tag U e t inside i φ (fun _ _ _ _ => @hφ _ _)]
    change flowList V (localList tag φ e t i) (seedPts V X) (g H) = _
    rw [flowList_subset_eq hU hV _ (localList_inside tag φ e t inside i), hes]
  calc
    _ = ∑ H ∈ R.image g, w H := by
      rw [sum_image hinj.injOn]
      exact sum_congr rfl (fun H _ => heq H)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun H hH _ =>
      flowList_nonneg _ (fun S _ => seedPts_nonneg _ _ S) H (mem_filter.mp hH).1


theorem restricted_nonneg (B : Box L d K) (σ : ℕ → Fin 4) (U : Labels) :
    0 ≤ B.scheduledRestricted σ U :=
  sum_nonneg fun H hH => flowList_nonneg _ (fun _ _ => seedPts_nonneg _ _ _) H (mem_filter.mp hH).1

theorem amplitude_nonneg (B : Box L d K) (σ : ℕ → Fin 4) : 0 ≤ B.scheduledAmplitude σ :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem amplitude_sq (B : Box L d K) (σ : ℕ → Fin 4) :
    (B.scheduledAmplitude σ)^2 =
      (2:ℝ)^(B.scheduledJ σ).card * B.scheduledRestricted σ (B.scheduledSupport σ) := by
  rw [Box.scheduledAmplitude,mul_pow,sq_sqrt (by positivity),sq_sqrt (restricted_nonneg _ _ _)]

namespace Setup

variable (S : Setup σ L d K r) (M : Finset (Site L))

def projectedNorm : ℝ :=
  avgNorm (ShellCut.flipMeasure σ L d M)
    (scaleCoeff (ShellCut.table σ L d M) (S.plan.selector M))

/-- The selected-support predicate is unchanged by the idle-wire split.
All boxes share both the conditional state and the exterior outcome. -/
theorem moment_product (h : Nonempty S.cut.Wire) :
    (S.projectedNorm M)^2 ≤
      ∏ i, ((2:ℝ) ^ ((S.plan.box i).scheduledJ σ).card *
        ∑ H ∈ permitted S.tag (fun j => {S.cut.edge h j}) S.cut.activeList.length S.marks i,
          localWeight S.tag S.cut.relaxedSites (S.cut.edge h) S.cut.activeList.length i H) := by
  obtain ⟨Ξ,_,μ₀,_,ψ,hn,hm,hb⟩ := S.cut.conditional_twirl M (S.plan.keep M) r
  simp_rw [S.selected_eq M] at hb
  refine hb.trans (Paper.CycleCircuit.Local.marked_product μ₀ ψ hn (S.cut.sign M) (S.cut.sign_bound M)
    (fun a => measuredSquare_integrable μ₀ ψ hn hm _ (S.cut.sign_bound M a))
    S.tag S.cut.relaxedSites S.marks S.marks_tag (S.cut.family M (S.plan.keep M))
    (S.cut.edge h) _ (S.cut.edge_proper h) (S.inside h)
    (fun a => heisAvg μ₀ ψ (S.cut.sign M a) S.cut.activeList)
    ?_ (fun a => heisAvg_end μ₀ ψ _ _) (fun i => ((S.plan.box i).scheduledJ σ).card)
    (S.pattern_count M))
  intro a j hj
  rw [Cut.edge,dif_pos hj]
  exact heisAvg_haarPass μ₀ ψ hn hm _ (S.cut.sign_bound M a)
    S.cut.activeList S.cut.active_proper j hj

theorem empty_norm (hr : r = 0) : S.projectedNorm M = 1 := by
  subst r
  have hs (T : Finset ↥M) : S.plan.selector M T = 1 := by
    have hsub : T.image Subtype.val ⊆ M := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.2
    simp [Plan.selector, Plan.region, Plan.kept, Plan.allowed, Plan.keep, hsub]
  unfold projectedNorm
  have he : scaleCoeff (ShellCut.table σ L d M) (S.plan.selector M) =
      ShellCut.table σ L d M := by
    funext u T
    simp only [scaleCoeff, hs, one_mul, mul_one]
  rw [he, ShellCut.table_avgNorm_eq_one]

/-- Each factor is the restricted mass on the full physical box, with
only the active part of its allowed output support used as the seed. -/
theorem square :
    (S.projectedNorm M)^2 ≤
      ∏ i, ((2:ℝ)^((S.plan.box i).scheduledJ σ).card *
        (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ)) := by
  by_cases hr : r = 0
  · rw [S.empty_norm M hr]
    subst r
    simp
  have h := S.wire_nonempty ⟨0,Nat.pos_of_ne_zero hr⟩
  refine (S.moment_product M h).trans (prod_le_prod ?_ ?_)
  · exact fun i _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _)
  · intro i _
    have hM := local_mass (σ := σ) (S.plan.box i) S.tag S.cut.point S.cut.point_injective
      S.cut.relaxedSites (S.cut.edge h) S.cut.activeList.length (S.inside h)
      S.marks i (S.tagged_image i) (S.ordered h i) (S.permitted_reach h i)
    rw [S.relaxed_eq] at hM
    exact mul_le_mul_of_nonneg_left hM (by positivity)

theorem amplitude_product :
    S.projectedNorm M ≤ ∏ i, (S.plan.box i).scheduledAmplitude σ := by
  apply le_of_sq_le_sq _ (prod_nonneg fun i _ => amplitude_nonneg _ _)
  rw [← prod_pow]
  simp only [amplitude_sq]
  exact S.square M

end Setup

end
end Paper.ReviewSlideCyclic
