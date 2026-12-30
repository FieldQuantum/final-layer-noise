import Paper.CycleCircuitLocalMarks
import Paper.ShellCutConditional

/-!
# Projection onto an arbitrary prescribed family of occupied cells

The conditional state includes every idle wire and the measured exterior.
The probability of an exterior record is accounted for in the probability
measure of the cut. The proof does not assume a product state at the cut.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Local
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

variable {L d r : ℕ}

open Paper.ShellCut (imagePart localList)
namespace Plan

variable (P : Plan L d r)

def merge (x : Config P.Wire) (a : P.Aux) (v : Site L) : Qubit :=
  if hv : v ∈ P.touched then x ⟨v,hv⟩ else a ⟨v,hv⟩

def combineEquiv : (Config P.Wire × P.Aux) ≃ Config (Site L) where
  toFun p := P.merge p.1 p.2
  invFun x := (fun v => x v.1, fun w => x w.1)
  left_inv := fun ⟨x,a⟩ => Prod.ext (funext fun v => by simp [merge,v.2])
    (funext fun v => by simp [merge,v.2])
  right_inv := fun x => funext fun v => by
    by_cases hv : v ∈ P.touched <;> simp [merge,hv]

variable (M : Finset (Site L))

def sign (a : P.Pattern M) (x : P.Aux) : ℝ :=
  ∏ v ∈ a, if x ⟨v.1,v.2.2⟩ = 1 then (-1:ℝ) else 1

theorem sign_bound (a : P.Pattern M) (x : P.Aux) : |P.sign M a x| ≤ 1 := by
  unfold sign
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => by split_ifs <;> norm_num

def projectedNorm : ℝ :=
  avgNorm (circuitFlipMeasure L d M)
    (scaleCoeff (circuitSignedWalsh L d M) (P.selector M))

theorem cut_twirl :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ₀ : Measure Ξ) (_ : IsProbabilityMeasure μ₀)
      (ψ : Ξ → Config P.Wire → P.Aux → ℂ),
      (∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1) ∧
      (∀ x a, Measurable (fun ξ => ψ ξ x a)) ∧
      (P.projectedNorm M) ^ 2 ≤
        ∑ a : P.Pattern M, ∑ p : Word P.Wire,
          selected P.relaxedSites P.marks (P.family M a) p *
          heisAvg μ₀ ψ (P.sign M a) P.activeList 0 p := by
  obtain ⟨Ξ, _, μ₀, _, ψ₀, hn, hm, hb, havg, hs⟩ :=
    terminal_disintegration (d := d) M (fun i => (P.box i).sites)
      (fun i => (P.box i).allowed) (fun i => (P.box i).allowed_sub P.regime) P.sep (P.keep M)
  let ψ : Ξ → Config P.Wire → P.Aux → ℂ := fun ξ x a => ψ₀ ξ (P.merge x a)
  refine ⟨Ξ, inferInstance, μ₀, inferInstance, ψ, ?_, fun x a => hm _, ?_⟩
  · intro ξ
    rw [← Fintype.sum_prod_type']
    change ∑ p : Config P.Wire × P.Aux, ‖ψ₀ ξ (P.combineEquiv p)‖ ^ 2 = 1
    rw [Equiv.sum_comp P.combineEquiv (fun x => ‖ψ₀ ξ x‖ ^ 2)]
    exact hn ξ
  · have htw := ShellCut.layer_input_sum_eq (σ := standard) (L := L) (d := d)
      P.retained P.touched (P.kept M) P.relaxedSites
      (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hv).1⟩)
      P.endpoints (P.keep M) P.marks μ₀ ψ₀ hm P.active_touch (P.family_hits M)
    exact (congrArg (fun x : ℝ => x ^ 2) havg).le.trans
      ((ShellCut.avg_square hb).trans (hs.trans htw).le)

theorem moment_product (h : Nonempty P.Wire) :
    (P.projectedNorm M) ^ 2 ≤
      ∏ i, ((2:ℝ) ^ (P.idle i).card *
        ∑ H ∈ permitted P.tag (fun j => {P.edge h j}) P.activeList.length P.marks i,
          localWeight P.tag P.relaxedSites (P.edge h) P.activeList.length i H) := by
  obtain ⟨Ξ,_,μ₀,_,ψ,hn,hm,hb⟩ := P.cut_twirl M
  refine hb.trans (marked_product μ₀ ψ hn (P.sign M) (P.sign_bound M)
    (fun a => measuredSquare_integrable μ₀ ψ hn hm _ (P.sign_bound M a))
    P.tag P.relaxedSites P.marks P.marks_tag (P.family M) (P.edge h) _
    (P.edge_proper h) (P.inside h) (fun a => heisAvg μ₀ ψ (P.sign M a) P.activeList)
    ?_ (fun a => heisAvg_end μ₀ ψ _ _) (fun i => (P.idle i).card) (P.count M))
  intro a j hj
  rw [edge,dif_pos hj]
  exact heisAvg_haarPass μ₀ ψ hn hm _ (P.sign_bound M a) P.activeList P.active_proper j hj

theorem empty_norm (hr : r = 0) : P.projectedNorm M = 1 := by
  subst r
  have hs (S : Finset ↥M) : P.selector M S = 1 := by
    have hsub : S.image Subtype.val ⊆ M := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.2
    simp [selector, region, kept, allowed, keep, hsub]
  unfold projectedNorm
  have he : scaleCoeff (circuitSignedWalsh L d M) (P.selector M) =
      circuitSignedWalsh L d M := by
    funext u S
    simp only [scaleCoeff, hs, one_mul, mul_one]
  rw [he,circuitSignedWalsh_avgNorm_eq_one]

theorem exact_product :
    P.projectedNorm M ≤ ∏ i, exp (P.exponent i / 2) := by
  by_cases hr : r = 0
  · rw [P.empty_norm M hr]
    subst r
    simp
  have h := P.wire_nonempty ⟨0,Nat.pos_of_ne_zero hr⟩
  apply le_of_sq_le_sq _ (prod_nonneg fun i _ => (exp_pos _).le)
  rw [← prod_pow]
  refine (P.moment_product M h).trans (prod_le_prod ?_ ?_)
  · exact fun i _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _)
  · intro i _
    rw [sq, ← exp_add, add_halves]
    exact P.factor_bound h i

end Plan
end
end Paper.CycleCircuit.Local
