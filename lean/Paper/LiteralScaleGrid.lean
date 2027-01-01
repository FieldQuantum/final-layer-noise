import Paper.LiteralScaleMask
import Paper.RoutePriorFinish
import Paper.GroupAssemblyGrid
import Paper.GroupChain

/-!
# The two physical orders at the sharp group rate

The corner sum keeps the actual cardinality of each group until the
geometric series is bounded. Both window terms count the L² targets,
including the outermost partial groups.
-/
set_option autoImplicit false
namespace Paper.LiteralScale
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.GroupCost
open Paper.BandClosure Paper.RoutePrior
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewMaskavg (kappa rate_choice)
noncomputable section

variable {L d w N D : ℕ} {P : Parameters} {β γ : ℝ} {σ : ℕ → Fin 4}
variable {G : Partition L N D}

theorem site_count (G : Partition L N D) (g : ℕ → ℕ → ℝ) :
    (∑ i, g (future G i) (right G i)) = ∑ f ∈ range N, ∑ t ∈ range N,
      ((blockSites G (N-(f+1),N-(t+1))).card : ℝ) * g f t := by
  rw [GroupAssembly.reflected_blocks G]
  refine sum_congr rfl fun f hf => sum_congr rfl fun t ht => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  have he : blockOf G i = (N-(f+1),N-(t+1)) := (mem_filter.mp hi).2
  rw [future,right,he]
  have := mem_range.mp hf
  have := mem_range.mp ht
  dsimp only
  rw [show N-(N-(f+1)+1) = f by omega, show N-(N-(t+1)+1) = t by omega]

theorem edge_sum (G : Partition L N D) {τ : ℝ} (hτ : 0 < τ) :
    (∑ i, exp (-τ*((future G i:ℝ)+right G i)/2)) ≤ (D:ℝ)^2/(1-exp (-τ/2))^2 := by
  obtain ⟨he,hb⟩ := ReviewMaskavg.s22c N D hτ
  rw [site_count G (fun f t => exp (-τ*((f:ℝ)+t)/2))]
  refine le_trans ?_ (he.trans_le hb)
  refine sum_le_sum fun f _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  exact_mod_cast blockSites_card_le G (N-(f+1),N-(t+1))

/-- Both distances enter S22b before summing the corner factor. -/
theorem blocks_sum (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let τ := 1-alpha P
    (∑ i, GroupChain.blockCost σ G d w γ i) ≤
      2*P.B*(sites L*alpha P^w + (P.D:ℝ)^2/(1-exp (-τ/2))^2 * exp (-kappa P*min (sites L*γ) L)) := by
  refine sum_targets P N w γ (GroupChain.blockCost σ G d w γ)
    (future G) (right G) (fun i => (pastRows G w (blockOf G i).1).card) h₀ h₁ ?_ ?_ ?_ ?_
  · rw [hc.side_eq]
    exact (grid_bounds G).2
  · intro i
    have hk := (grid_mem.mp (blockOf_in_grid G i)).1
    have hm := complete_rows_lower G hk hw hbig
    rw [outsideRows_card,Nat.add_comm (pastRows _ _ _).card] at hm
    rw [hc.side_eq]
    exact hm
  · rw [hc.side_eq]
    exact edge_sum G (sub_pos.mpr (alpha_bounds P).2)
  · intro i
    obtain ⟨hx,hy⟩ := target hσ hd hp hb hc hw hbig hwin h₀ h₁ i
    exact hx.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) P.leaf_nn))

/-- The physical-order term uses the complete exterior rows as
permanent witnesses at every one of its reveals. -/
theorem rows_sum (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    (∑ i, cost σ G d w γ i) ≤ P.A * sites L * exp (-P.lam/2*w) := by
  calc
    _ ≤ ∑ _i : Site L, P.A * exp (-P.lam/2*w) := by
      refine sum_le_sum fun i _ => le_trans (RouteReveal.sliding_mean hp hb hw hbig h₀ h₁ i) ?_
      rw [← hc.row_eq,← hc.rate_eq]
      exact mul_le_mul_of_nonneg_left (ReviewMaskavg.window_absorb hwin) P.row_nn
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (Site L) = L^2 by simp [Site,sq]]
      unfold sites
      ring

/-- The decomposition into the two orders is taken for the original
sampler. Its circuit average uses the same pair estimate for each order. -/
theorem both (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    retainedError σ L d w γ ≤ P.A*sites L*exp (-P.lam/2*w) + P.B*(sites L*alpha P^w +
      (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2 * exp (-kappa P*min (sites L*γ) L)) := by
  refine combine_spin P L w γ (GroupChain.decomposition_twice σ G d w h₀ h₁) ?_
    (blocks_sum hσ hd hp hb hc hw hbig hwin h₀ h₁)
  refine (rows_sum hp hb hc hw hbig hwin h₀ h₁).trans ?_
  rw [mul_assoc 2,mul_assoc 2]
  exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg P.row_nn (Nat.cast_nonneg _))
    (exp_pos _).le) (by norm_num)

end
end Paper.LiteralScale
