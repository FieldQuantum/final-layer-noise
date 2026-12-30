import Paper.ReviewSlideRecurrence

/-!
# Full cycles, the last incomplete cycle and the geometric series in the logarithmic bound
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

theorem geom_iterate {α β : ℝ} (_ha : 0 < α) (ha' : α ≤ 1)
    (z : ℕ → ℝ) (n : ℕ) (hs : ∀ j < n, z (j+1) ≤ (1-α)*z j + β) :
    z n ≤ (1-α)^n*z 0 + β * (∑ j ∈ range n, (1-α)^j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun j hj => hs j (by omega))
    refine (hs n (by omega)).trans ((add_le_add (mul_le_mul_of_nonneg_left hi
      (sub_nonneg.mpr ha')) le_rfl).trans_eq ?_)
    rw [pow_succ',sum_range_succ']
    simp_rw [pow_succ']
    rw [←mul_sum,pow_zero]
    ring

theorem geom_closed {α : ℝ} (ha : 0 < α) (n : ℕ) :
    ∑ j ∈ range n, (1-α)^j = (1-(1-α)^n)/α := by
  rw [geom_sum_eq (by linarith : 1-α ≠ 1),show (1-α)-1 = -α by ring,div_neg,
    ← neg_div,neg_sub]

theorem log_iterate {α β : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 ≤ β)
    (z : ℕ → ℝ) (h₀ : 0 ≤ z 0) (n : ℕ) (hs : ∀ j < n, z (j+1) ≤ (1-α)*z j + β) :
    z n ≤ exp (-α*n)*z 0 + β/α := by
  refine (geom_iterate ha ha' z n hs).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ h₀) ?_)
  · rw [mul_comm (-α),exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ha') (by linarith [add_one_le_exp (-α)]) _
  rw [geom_closed ha,mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hb
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr ha') _))) ha.le

theorem addition_mass (xs : List Point) (S : Labels) :
    grow xs (fun _ => 1) S = (4/3:ℝ)^xs.length := by
  induction xs generalizing S with
  | nil => simp [grow]
  | cons x xs ih => rw [grow,newSite,ih,ih,List.length_cons,pow_succ']; ring

namespace Box
variable {L d K : ℕ} (B : Box L d K)

theorem new_sites (h : Regime L d K) (s : ℕ) :
    (B.region (s+4) \ B.region s).card ≤ 768 * B.b * d := by
  have hd := h.hd
  obtain ⟨Is,hc,he,hi,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  have hsub : B.region (s+4) \ B.region s ⊆
      (growRegion B.sites B.wall d (s+4) \ growRegion B.sites B.wall d s).image siteToPoint := by
    intro p hp
    obtain ⟨hp4,hp0⟩ := mem_sdiff.mp hp
    obtain ⟨x,hx4,rfl⟩ := mem_image.mp hp4
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx4,fun hx0 => hp0 (mem_image_of_mem _ hx0)⟩)
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  unfold sites
  rw [physRect_eq_boxSites (by omega) h.hK h.hN]
  exact forward_shell_card_le (by omega) B.wall Is hc he hi hl

theorem remainder (h : Regime L d K) {s t : ℕ} (hs : d/2 ≤ s) (ht : t ≤ 4) :
    B.mass (s+t) ≤ B.mass s * (4/3:ℝ)^(768*B.b*d) := by
  have hc := card_le_card (sdiff_subset_sdiff (B.region_mono (Nat.add_le_add_left ht s))
    (Subset.rfl : B.region s ⊆ B.region s))
  have hh := hc.trans (B.new_sites h s)
  obtain ⟨a,hp,ha⟩ := generated_rep (B.generated s)
  rw [mass,B.law_step hs,mass,ha,ha,sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (hp S hS)
  refine (grow_mono _ (fun T => evalList_le_one _ (fun _ => le_rfl) T) S).trans ?_
  rw [addition_mass,length_toList]
  exact pow_le_pow_right₀ (by norm_num) hh

theorem remainder_log (h : Regime L d K) {s t : ℕ} (hs : d/2 ≤ s) (ht : t ≤ 4) :
    log (B.mass (s+t)) ≤ log (B.mass s) + (768*B.b*d:ℝ) := by
  have hl := log_le_log (B.mass_pos _) (B.remainder h hs ht)
  rw [log_mul (B.mass_pos _).ne' (by positivity),log_pow] at hl
  refine hl.trans (add_le_add le_rfl ?_)
  push_cast
  exact mul_le_of_le_one_right (by positivity) Paper.CycleCircuit.Local.log_upper

theorem region_size (s : ℕ) : (B.region s).card ≤ B.sites.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem initial_log :
    log (B.mass (d/2)) = (B.region (d/2)).card * log (4/3) := by
  rw [B.initial,log_pow]

theorem initial_le : log (B.mass (d/2)) ≤ (B.sites.card:ℝ)*log (4/3) := by
  rw [B.initial_log]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B.region_size _) (log_nonneg (by norm_num))

end Box

end
end Paper.ReviewSlide
