import Paper.RoutePriorFinish
import Paper.RoutePriorGroupFlags

/-!
# S11. Close the physical comparison with the ordered prior

Use exactly the group side supplied by the local estimate. The minimum
lattice size needed for its construction enters only the prefactor on
small lattices. A single choice of constants applies to all cyclic orders.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.GroupCost
open Paper.DepthGeometry (Cyclic)
open Paper.DepthProof.Corner (future right)
open Paper.SpecialUnitary (productHaar embed)
open Paper.ReviewMaskavg (kappa rate_choice)
noncomputable section

variable {L d w N D : ℕ} {P : Parameters} {β γ : ℝ} {σ : ℕ → Fin 4}
variable {G : Partition L N D}

/-- Sum the actual, unpadded group costs from the ordered induction. -/
theorem group_block_total (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : GroupParameters P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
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
  · let q := exp (-(1-alpha P)/2)
    have hq : q < 1 := exp_lt_one_iff.mpr (by linarith [(alpha_bounds P).2])
    have he (u v : ℕ) : exp (-(1-alpha P)*((u:ℝ)+v)/2) = q^u*q^v := by
      unfold q
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
      congr 1
      ring
    rw [hc.side_eq]
    simp_rw [he]
    exact DepthProof.Corner.position_sum G (exp_pos _).le hq
  · intro i
    obtain ⟨hx,hy⟩ := group_s22a hσ hd hp hb hc hw hbig hwin h₀ h₁ i
    exact hx.trans (mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) P.leaf_nn))

/-- The same grid and exponent β control both physical orders. -/
theorem group_total (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : GroupParameters P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    retainedError σ L d w γ ≤ P.A*sites L*exp (-P.lam/2*w) + P.B*(sites L*alpha P^w +
      (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2 * exp (-kappa P*min (sites L*γ) L)) := by
  refine combine_spin P L w γ (GroupChain.decomposition_twice σ G d w h₀ h₁) ?_
    (group_block_total hσ hd hp hb hc hw hbig hwin h₀ h₁)
  calc
    _ ≤ ∑ _i : Site L, P.A * exp (-P.lam/2*w) := by
      refine sum_le_sum fun i _ => le_trans (hp.cost_le hb hw hbig h₀ h₁ hc.rate_eq.le hwin i) ?_
      rw [← hc.row_eq]
      exact mul_le_mul_of_nonneg_left (ReviewMaskavg.window_absorb hwin) P.row_nn
    _ = P.A*sites L*exp (-P.lam/2*w) := by
      rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (Site L) = L^2 by simp [Site,sq]]
      unfold sites
      ring
    _ ≤ _ := by
      rw [mul_assoc 2,mul_assoc 2]
      exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg P.row_nn (Nat.cast_nonneg _))
        (exp_pos _).le) (by norm_num)

/-- The tile construction may have a separate lower cutoff M. No
enlargement of the side length in the loss exponent is needed. -/
theorem group_scale (hb : 1 ≤ β) (hc : GroupParameters P D β) (M : ℕ) (hM : 12*D ≤ M) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ P.lam/2 ∧ c ≤ -log (alpha P) ∧ c ≤ kappa P ∧
      ∀ {σ : ℕ → Fin 4} {d : ℕ}, Cyclic σ → 4 ≤ d →
      (∀ L ≥ M, ∃ N, ∃ G : Partition L N D, SharpPairEstimate σ G d β) →
      GroupAssembly.Scale σ d C c := by
  obtain ⟨c,hc',hl,ha,hk⟩ := rate_choice P
  let K := (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2
  let X := max P.A (max P.B (P.B*K))
  have hx : 0 ≤ X := P.row_nn.trans (le_max_left _ _)
  refine ⟨max 1 (max (3*X) (exp (c*((M/4:ℕ):ℝ)))),c,le_max_left _ _,hc',hl,ha,hk,?_⟩
  intro σ d hσ hd hpair
  refine scale_from_three P σ d M hx hc' hl ha hk ?_
  intro L w γ hw hbig hwin h₀ h₁
  obtain ⟨N,G,hp⟩ := hpair L hbig
  exact three_terms (group_total hσ hd hp hb hc hw (hM.trans hbig) hwin h₀ h₁)

open Paper.ShellTransfer (groupSide cells groups ell beta beta_ge sharp_pairs_exist asPartition)

/-- The retained SU(4) error at the explicit sufficient depth, through
the first-block induction and the actual independent Bernoulli flags. -/
theorem shell_retained (hd : 550 ≤ d) :
    ∃ (P : Parameters) (C c : ℝ), P.D = groupSide d ∧
      P.v = exp (-|log (√(2*exp (-50*DepthProof.scale d)))|/36) ∧
      P.ξ = exp (-min (P.lam/2) (beta (DepthProof.scale d)/3)) ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧ 1 ≤ C ∧ 0 < c ∧
      c ≤ P.lam/2 ∧ c ≤ -log (alpha P) ∧ c ≤ kappa P ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L w : ℕ) (γ : ℝ),
      1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      let μ := productHaar (Index σ L d)
      let f := fun U => retainedTV σ L d w γ (embed U)
      Integrable f μ ∧ (∫ U, f U ∂μ) ≤ C*(sites L*exp (-c*w) + exp (-c*(sites L*γ))) := by
  obtain ⟨P,hc,hD,hv,hξ,ha,ha',_⟩ := shell_targets hd
  have hb : 1 ≤ beta (DepthProof.scale d) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  let M := max (12*groupSide d) (3*cells d*(ell d+1)*(ell d+1))
  obtain ⟨C,c,hC,hc',hl,hal,hk,h⟩ := group_scale hb hc M (le_max_left _ _)
  refine ⟨P,C,c,hD,hv,hξ,ha,ha',hC,hc',hl,hal,hk,?_⟩
  intro σ hσ L w γ hL hw h₀ h₁
  have hs : GroupAssembly.Scale σ d C c := by
    refine h hσ (by omega) ?_
    intro L' hL'
    obtain ⟨H,_,hp⟩ := sharp_pairs_exist hσ hd ((le_max_right _ _).trans hL')
    exact ⟨groups L' d,asPartition hd H,hp⟩
  simpa only [sites,sq] using hs.retained_ideal L w γ hL hw h₀ h₁

end
end Paper.RoutePrior
