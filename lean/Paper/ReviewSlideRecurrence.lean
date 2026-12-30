import Paper.ReviewSlideHolder

/-!
# Exact active sets and logarithmic recurrence along the actual growing slice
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

theorem gate_mass_positive (es : List Edge) (S : Labels) :
    0 < evalList es (fun _ => 1) S := by
  induction es generalizing S with
  | nil => exact zero_lt_one
  | cons e es ih =>
    rw [evalList,gateStep]
    split_ifs
    · exact ih _
    exact mul_pos (by norm_num) (add_pos (ih _) (ih _))

namespace Box
variable {L d K : ℕ} (B : Box L d K)

def law (s : ℕ) : SwapLaw :=
  fun f => grow (B.region s).toList (evalList (B.upper s) f) ∅

def mass (s : ℕ) := B.law s (fun _ => 1)

theorem generated (s : ℕ) : Generated (B.region s) (B.law s) :=
  generated_evalList (grow_generated _) _ (B.upper_inside s)

theorem mass_sum (s : ℕ) :
    B.mass s = ∑ S ∈ (B.region s).powerset, forwardCoeff (B.region s) (B.upper s) S := by
  have he := forward_test _ (B.upper_inside s) (fun _ => 1)
  simp only [mul_one] at he
  exact he.symm

theorem mass_pos (s : ℕ) : 0 < B.mass s := by
  rw [mass,law,grow_toList_eq_sum]
  exact sum_pos (fun S _ => mul_pos (by positivity) (gate_mass_positive _ S))
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩

theorem initial : B.mass (d/2) = (4/3:ℝ)^(B.region (d/2)).card := by
  rw [B.mass_sum,upper,Nat.sub_self]
  exact start_mass _

theorem final_bound (h : Regime L d K) : B.midpoint B.support ≤ B.mass d := by
  rw [B.dual_evaluation h,B.mass_sum]
  exact sum_le_sum fun S hs =>
    mul_le_of_le_one_right (B.slice_cap d S hs).1 (pow_le_one₀ (by norm_num) (by norm_num))

theorem region_mono {s t : ℕ} (hst : s ≤ t) : B.region s ⊆ B.region t := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_image_of_mem _ (mem_filter.mpr
    ⟨(mem_filter.mp hx).1,farFrom_mono (mem_filter.mp hx).2 (by omega)⟩)

theorem law_step {s t : ℕ} (hs : d/2 ≤ s) (f : TestFn) :
    B.law (s+t) f = B.law s
      (grow (B.region (s+t) \ B.region s).toList
        (evalList (forwardLayersPts B.sites B.wall d s t) f)) := by
  have he : B.upper (s+t) = B.upper s ++ forwardLayersPts B.sites B.wall d s t := by
    rw [upper,upper,show s+t-d/2 = (s-d/2)+t by omega,forwardLayersPts_add,
      show d/2+(s-d/2) = s by omega]
  rw [law,law,he]
  exact delayed (B.region_mono (by omega)) _ _
    (fun e h => ⟨(B.upper_inside _ e h).1,(B.upper_inside _ e h).2.1⟩) _

theorem data (h : Regime L d K) {s : ℕ} (hs : d/2 ≤ s) (ht : s+4 ≤ d) :
    ∃ r : StrictRound (B.region s),
      r.xs = (B.region (s+4) \ B.region s).toList ∧
      r.g = (forwardLayersPts B.sites B.wall d s 4).length ∧
      r.e = listEdgeFn (forwardLayersPts B.sites B.wall d s 4) ∧
      r.E = gridNNEdges (B.region s) ∧
      r.xs.length ≤ 768*B.b*d ∧ r.roots.card ≤ 1+192*B.b*d ∧ r.E.card ≤ 2*B.sites.card := by
  have hd := h.hd
  obtain ⟨hx,hxL⟩ := endpoints h B.hr B.hrM
  obtain ⟨hy,hyL⟩ := endpoints h B.hc B.hcM
  obtain ⟨Is,hc,he,hi,hl⟩ := Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d)
    h.hK h.hN B.hr B.hc B.hrM B.hcM B.occupied B.sub
  have hsize := B.sites_size h
  unfold region sites at *
  rw [physRect_eq_boxSites (by omega) h.hK h.hN] at hsize ⊢
  obtain ⟨r,hx,hg,_,hedge,hE,hxs,hr,hE',_⟩ :=
    concrete_forward_round_data (by omega : 2 ≤ d) (by omega : 1 ≤ s) ht
      (le_trans (Nat.le_succ _) hx) (le_trans (Nat.le_succ _) hy)
      hxL hyL hsize B.wall Is hc he hi hl
  refine ⟨r,hx,?_,?_,hE,hxs,hr,hE'⟩
  · rw [hg]
    unfold forwardLayersPts layerEdgesPts
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange, List.ofFn_succ,
      List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.append_assoc]
  rw [hedge]
  unfold forwardLayersPts layerEdgesPts
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange, List.ofFn_succ,
    List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.append_assoc]

theorem four_period (h : Regime L d K) {s : ℕ} (hs : d/2 ≤ s) (ht : s+4 ≤ d)
    (ha : 2*forwardAlpha d < 1) :
    log (B.mass (s+4)) ≤
      (1-2*forwardAlpha d)*log (B.mass s) + (768*B.b*d:ℝ)*log (4/3) +
        2*forwardAlpha d*((1+192*B.b*d:ℝ)*log 2 +
          (2*B.sites.card:ℝ)*log (1+((d:ℝ)^12)⁻¹)) := by
  obtain ⟨r,hxs,hg,he,_,h₁,h₂,h₃⟩ := B.data h hs ht
  have heq : B.mass (s+4) = strictExtendLaw r (B.law s) (fun _ => 1) := by
    rw [mass,B.law_step hs,strictExtendLaw,hxs,hg,he,propagate_eq_evalList]
  have ha' : 0 < 2*forwardAlpha d := mul_pos (by norm_num) h.pos
  have hv : 0 < strictExtendLaw r (B.law s) (fun _ => 1) := heq ▸ B.mass_pos (s+4)
  have hc := explicit_log (B.generated s) r ha' ha
    (show 2*forwardAlpha d*forwardT d = log (5/4)/4 by rw [mul_assoc,h.scale]; ring)
    (B.mass_pos s) hv
  rw [← heq,t_choice (le_trans (by decide) h.hd)] at hc
  refine hc.trans (add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) ha'.le))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (log_nonneg (by norm_num))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (log_nonneg (by norm_num))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₃)
    (log_nonneg (le_add_of_nonneg_right (by positivity)))

end Box

end
end Paper.ReviewSlide
