import Paper.ReviewS8squareCyclicLaw

/-!
# Remaining layers and the last strip of the scheduled terminal cone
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


/-- At most five distance levels are still outside the previously grown region. -/
theorem terminal_strip (h : Regime L d K) {s : ℕ} (hs : d - s ≤ 4) :
    (B.points \ B.region s).card ≤ 960*B.b*d := by
  have hd := h.hd
  obtain ⟨Is,hc,he,hi,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  have hsub : B.points \ B.region s ⊆
      (B.sites.filter fun x => (∀ p ∈ B.wall, 0 ≤ gridDist x p) ∧
        (∃ p ∈ B.wall, gridDist x p ≤ 4)).image siteToPoint := by
    intro q hq
    obtain ⟨hx0,hnot⟩ := mem_sdiff.mp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx0
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hx,fun _ _ => Nat.zero_le _,?_⟩)
    by_contra hn
    exact hnot (mem_image_of_mem _ (mem_filter.mpr ⟨hx,fun p hp =>
      Classical.byContradiction fun hle => hn ⟨p,hp,by omega⟩⟩))
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  unfold sites
  rw [physRect_eq_boxSites (by omega) h.hK h.hN]
  refine (dist_band_card_le (by omega : 1 ≤ d) B.wall Is he hi hl
    (lo := 0) (hi := 4) (by omega)).trans ?_
  change Is.card ≤ 4*B.b at hc
  have hmul := Nat.mul_le_mul_right (48*d) hc
  change 5*(Is.card*(48*d)) ≤ 960*B.b*d
  nlinarith

theorem scheduledSub_points (s : ℕ) : B.region s ⊆ B.points :=
  image_subset_image (filter_subset _ _)

theorem scheduledTerminal (σ : ℕ → Fin 4) (h : Regime L d K) {s : ℕ}
    (hs : d/2 ≤ s) (ht : s ≤ d) (hrem : d - s ≤ 4)
    (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.scheduledMidpoint σ U ≤ exp ((1060 * B.b * d : ℝ) * log (4/3)) *
      B.scheduledMass σ s := by
  have hg : ∀ e ∈ B.scheduledUpper σ d, e.1 ∈ B.points ∧ e.2 ∈ B.points ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hp,hq,hne⟩ := B.scheduledInside σ d e he
    exact ⟨B.scheduledSub_points d hp,B.scheduledSub_points d hq,hne⟩
  refine (swap_duality_bound (V := B.points) (hu.trans (image_subset_image (B.allowed_sub h)))
    (B.scheduledUpper σ d) hg).trans ?_
  have hsp := B.scheduledUpper_split σ (t := d-s) hs
  rw [Nat.add_sub_of_le ht] at hsp
  rw [hsp,delayed (B.scheduledSub_points s) _ _
    (fun e he => ⟨(B.scheduledInside σ s e he).1,(B.scheduledInside σ s e he).2.1⟩)]
  change B.scheduledLaw σ s _ ≤ _
  obtain ⟨a,hp,ha⟩ := generated_rep (B.scheduledGenerated σ s)
  rw [scheduledMass,ha,ha,mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [mul_one,mul_comm (exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (hp S hS)
  refine (grow_mono _ (fun T => evalList_le_one _ (fun _ => le_rfl) T) S).trans ?_
  rw [addition_mass,length_toList]
  have hL : (B.points \ B.region s).card ≤ 1060*B.b*d :=
    (B.terminal_strip h hrem).trans (by gcongr; norm_num)
  have he : (4/3:ℝ)^(B.points \ B.region s).card =
      exp (((B.points \ B.region s).card:ℝ) * log (4/3)) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [he]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hL)
    (log_nonneg (by norm_num)))


end
end Paper.ReviewSlide.Box
