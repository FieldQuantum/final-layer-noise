import Paper.ReviewS8squareCyclicRound

/-!
# Mass on the growing slice for a scheduled sequence of matchings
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

def scheduledUpper (s : ℕ) :=
  ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d (d/2) (s-d/2)

def scheduledLaw (s : ℕ) : SwapLaw :=
  fun f => grow (B.region s).toList (evalList (B.scheduledUpper σ s) f) ∅

def scheduledMass (s : ℕ) := B.scheduledLaw σ s (fun _ => 1)

theorem scheduledInside (s : ℕ) :
    ∀ e ∈ B.scheduledUpper σ s, e.1 ∈ B.region s ∧ e.2 ∈ B.region s ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨k,hk,he'⟩ := List.mem_flatMap.mp he
  have h := List.mem_range.mp hk
  exact ReviewS8squareCyclic.layerEdgesPts_in_growRegion (by omega) he'

theorem scheduledGenerated (s : ℕ) :
    Generated (B.region s) (B.scheduledLaw σ s) :=
  generated_evalList (grow_generated _) _ (B.scheduledInside σ s)

theorem scheduledMass_sum (s : ℕ) :
    B.scheduledMass σ s = ∑ S ∈ (B.region s).powerset,
      forwardCoeff (B.region s) (B.scheduledUpper σ s) S := by
  have he := forward_test _ (B.scheduledInside σ s) (fun _ => 1)
  simp only [mul_one] at he
  exact he.symm

theorem scheduledMass_pos (s : ℕ) : 0 < B.scheduledMass σ s := by
  rw [scheduledMass,scheduledLaw,grow_toList_eq_sum]
  exact sum_pos (fun S _ => mul_pos (by positivity) (gate_mass_positive _ S))
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩

theorem scheduledInitial : B.scheduledMass σ (d/2) = (4/3:ℝ)^(B.region (d/2)).card := by
  rw [B.scheduledMass_sum,scheduledUpper,Nat.sub_self]
  exact start_mass _

theorem scheduledInitial_log :
    log (B.scheduledMass σ (d/2)) = (B.region (d/2)).card * log (4/3) := by
  rw [B.scheduledInitial,log_pow]

theorem scheduledInitial_le :
    log (B.scheduledMass σ (d/2)) ≤ (B.sites.card:ℝ)*log (4/3) := by
  rw [B.scheduledInitial_log]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B.region_size _) (log_nonneg (by norm_num))

theorem scheduledUpper_split {s t : ℕ} (hs : d/2 ≤ s) :
    B.scheduledUpper σ (s+t) = B.scheduledUpper σ s ++
      ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d s t := by
  rw [scheduledUpper,scheduledUpper,show s+t-d/2 = (s-d/2)+t by omega,
    ReviewS8squareCyclic.forwardLayersPts_add,show d/2+(s-d/2) = s by omega]

theorem scheduledLaw_step {s t : ℕ} (hs : d/2 ≤ s) (f : TestFn) :
    B.scheduledLaw σ (s+t) f = B.scheduledLaw σ s
      (grow (B.region (s+t) \ B.region s).toList
        (evalList (ReviewS8squareCyclic.forwardLayersPts σ B.sites B.wall d s t) f)) := by
  rw [scheduledLaw,scheduledLaw,B.scheduledUpper_split σ hs]
  exact delayed (B.region_mono (by omega)) _ _
    (fun e h => ⟨(B.scheduledInside σ _ e h).1,(B.scheduledInside σ _ e h).2.1⟩) _

theorem scheduledRemainder (h : Regime L d K) {s t : ℕ} (hs : d/2 ≤ s) (ht : t ≤ 4) :
    B.scheduledMass σ (s+t) ≤ B.scheduledMass σ s * (4/3:ℝ)^(768*B.b*d) := by
  have hc := card_le_card (sdiff_subset_sdiff (B.region_mono (Nat.add_le_add_left ht s))
    (Subset.rfl : B.region s ⊆ B.region s))
  have hh := hc.trans (B.new_sites h s)
  obtain ⟨a,hp,ha⟩ := generated_rep (B.scheduledGenerated σ s)
  rw [scheduledMass,B.scheduledLaw_step σ hs,scheduledMass,ha,ha,sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (hp S hS)
  refine (grow_mono _ (fun T => evalList_le_one _ (fun _ => le_rfl) T) S).trans ?_
  rw [addition_mass,length_toList]
  exact pow_le_pow_right₀ (by norm_num) hh

theorem scheduledRemainder_log (h : Regime L d K) {s t : ℕ} (hs : d/2 ≤ s) (ht : t ≤ 4) :
    log (B.scheduledMass σ (s+t)) ≤ log (B.scheduledMass σ s) + (768*B.b*d:ℝ) := by
  have hl := log_le_log (B.scheduledMass_pos σ _) (B.scheduledRemainder σ h hs ht)
  rw [log_mul (B.scheduledMass_pos σ _).ne' (by positivity),log_pow] at hl
  refine hl.trans (add_le_add le_rfl ?_)
  push_cast
  exact mul_le_of_le_one_right (by positivity) Paper.CycleCircuit.Local.log_upper


end
end Paper.ReviewSlide.Box
