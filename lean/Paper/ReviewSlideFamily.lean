import Paper.ReviewSlideInput

/-!
# A common exterior record and the sharp product of restricted masses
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

open Paper.ShellCut Paper.SpecialUnitary

variable {L d K r : ℕ}

namespace Box
variable (B : Box L d K)

def amplitude := Real.sqrt ((2:ℝ)^B.J.card) * Real.sqrt (B.restricted B.support)

theorem amplitude_nonneg : 0 ≤ B.amplitude := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem amplitude_sq : B.amplitude^2 = (2:ℝ)^B.J.card * B.restricted B.support := by
  rw [amplitude,mul_pow,sq_sqrt (by positivity),sq_sqrt (B.nonnegative _)]

theorem amplitude_le (h : Regime L d K) (hd : threshold ≤ d) : B.amplitude ≤ boxCost B := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [amplitude_sq,sq (exp _),←exp_add]
  have hJ : ((B.J.card):ℝ) ≤ idleBound B.b d := by exact_mod_cast B.J_le h
  refine (mul_le_mul_of_nonneg_left (B.restricted_le h _ B.support_sub)
    (by positivity : (0:ℝ) ≤ 2^B.J.card)).trans ?_
  rw [show (2:ℝ)^B.J.card = exp ((B.J.card:ℝ)*log 2) by
    rw [exp_nat_mul,exp_log (by norm_num)],←exp_add,exp_le_exp]
  linarith [exponent_le hd h.small B.k B.b,
    mul_le_mul_of_nonneg_right hJ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end Box

namespace Plan
variable (P : Plan L d K r) (M : Finset (Site L)) (h : Nonempty P.Wire)

theorem fixed_pattern {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ψ : Ξ → Config P.Wire → P.Aux → ℂ)
    (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
    (hm : ∀ x a, Measurable (fun u => ψ u x a)) (a : P.Pattern M) :
    ∑ p, selected P.relaxedSites P.marks (P.family M a) p *
      heisAvg μ ψ (P.sign M a) P.activeList 0 p =
    ∫ ξ, ∑ q, P.restrictedCoeff M h a q *
      (jointDensity (ψ ξ) * jointPauli q (P.sign M a)).trace.re ^ 2 ∂μ := by
  have hi (q : Word P.Wire) :=
    measuredSquare_integrable μ ψ hn hm _ (P.sign_bound M a) q
  have hp : ∀ j < P.activeList.length, HaarPass {P.edge h j}
      (heisAvg μ ψ (P.sign M a) P.activeList j) (heisAvg μ ψ (P.sign M a) P.activeList (j+1)) := by
    intro j hj
    rw [edge,dif_pos hj]
    exact heisAvg_haarPass μ ψ hn hm _ (P.sign_bound M a) P.activeList P.active_proper j hj
  rw [sweep_transport (fun j => {P.edge h j}) _ _ _ hp]
  simp_rw [heisAvg_end, ← measuredSquare_trace ψ]
  rw [integral_finset_sum _ (fun q _ => (hi q).const_mul _)]
  simp only [integral_const_mul,restrictedCoeff]

include h in
theorem uniform_pattern {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ψ : Ξ → Config P.Wire → P.Aux → ℂ)
    (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
    (hm : ∀ x a, Measurable (fun u => ψ u x a)) (a : P.Pattern M) :
    (∑ p, selected P.relaxedSites P.marks (P.family M a) p *
      heisAvg μ ψ (P.sign M a) P.activeList 0 p) ≤
      ∏ i, (P.box i).restricted (P.box i).support := by
  rw [P.fixed_pattern M h μ ψ hn hm a]
  have hi : Integrable (fun ξ => ∑ q, P.restrictedCoeff M h a q *
      (jointDensity (ψ ξ) * jointPauli q (P.sign M a)).trace.re ^ 2) μ := by
    simp_rw [← measuredSquare_trace ψ]
    exact integrable_finset_sum _ fun q _ =>
      (measuredSquare_integrable μ ψ hn hm _ (P.sign_bound M a) q).const_mul _
  refine (integral_mono hi (integrable_const _) (fun u => P.mixed_pattern M h
    (jointDensity_pos (ψ u)) (jointDensity_trace (ψ u) (hn u)) a)).trans_eq ?_
  simp

theorem square :
    (P.projectedNorm M)^2 ≤
      ∏ i, ((2:ℝ)^(P.box i).J.card * (P.box i).restricted (P.box i).support) := by
  by_cases hr : r = 0
  · rw [P.empty_norm M hr]
    subst r
    simp
  let hw := P.wire_nonempty ⟨0,Nat.pos_of_ne_zero hr⟩
  obtain ⟨Ξ,_,μ,_,ψ,hn,hm,hb⟩ := P.cut_twirl M
  refine hb.trans (le_trans (sum_le_sum fun a _ => P.uniform_pattern M hw μ ψ hn hm a) ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (P.pattern_bound M)
    (prod_nonneg fun i _ => (P.box i).nonnegative _)

theorem amplitude_product :
    P.projectedNorm M ≤ ∏ i, (P.box i).amplitude := by
  apply le_of_sq_le_sq _ (prod_nonneg fun i _ => (P.box i).amplitude_nonneg)
  rw [← prod_pow]
  simp only [Box.amplitude_sq]
  exact P.square M

end Plan

theorem physical_family (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement standard L d W S))
      (productHaar (Index standard L d)) ∧
    (∫ S, familyL1 B M (measurement standard L d W S) ∂productHaar (Index standard L d)) ≤
      ∏ i, (B i).amplitude ∧
    (∏ i, (B i).amplitude) ≤ ∏ i, boxCost (B i) := by
  let P : Plan L d K r := ⟨regime hd hK hs hN,B,hsep⟩
  obtain ⟨hi,he⟩ := P.physical_projection M W
  simp only [P.projectionL1_eq] at hi he
  exact ⟨hi,he.le.trans (P.amplitude_product M),prod_le_prod
    (fun i _ => (B i).amplitude_nonneg) fun i _ => (B i).amplitude_le P.regime hd⟩

end
end Paper.ReviewSlide
