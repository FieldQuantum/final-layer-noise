import Paper.LiteralScale

/-!
# The two per-target estimates in the arXiv Methods

The column and row offsets f and t survive the random-loss bound. When
nγ exceeds the side length, the saturated tail may be charged to the
window term, even before the geometric sum over target positions.
-/
set_option autoImplicit false
namespace Paper.NewMethods
open Real
open Paper.Circuit Paper.GroupOrder Paper.BandClosure
open Paper.DepthGeometry (Cyclic)
open Paper.LiteralScale (future right Rates)
open Paper.ReviewMaskavg (kappa kappa_positive)
open Paper.ShellTransfer (cells ell groups groupSide)
noncomputable section

variable {P : Parameters} {L d w N D : ℕ} {γ β c : ℝ}
variable {σ : ℕ → Fin 4} {G : Partition L N D}

/-- Keep both offsets in the exponent. The price of removing the minimum
from the loss exponent is at most one more copy of the window term. -/
theorem saturated {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : w ≤ L)
    (ha : c ≤ -log (alpha P)) (hk : c ≤ kappa P) (ht : c ≤ (1-alpha P)/2) :
    alpha P ^ w + exp (-(1-alpha P)*x/2) * exp (-kappa P*min z L) ≤
      2 * (exp (-c*w) + exp (-c*(x+z))) := by
  have hw' : alpha P ^ w ≤ exp (-c*w) := by
    rw [mul_comm (-c),exp_nat_mul]
    exact pow_le_pow_left₀ (alpha_bounds P).1.le
      ((log_le_iff_le_exp (alpha_bounds P).1).mp (by linarith)) _
  rw [← exp_add]
  have ht' : -(1-alpha P)*x/2 ≤ -c*x := by
    linarith only [mul_le_mul_of_nonneg_right ht hx]
  rcases le_total z (L:ℝ) with h|h
  · rw [min_eq_left h]
    have hb : exp (-(1-alpha P)*x/2 + -kappa P*z) ≤ exp (-c*(x+z)) := by
      rw [exp_le_exp,mul_add]
      exact add_le_add ht' (mul_le_mul_of_nonneg_right (neg_le_neg hk) hz)
    linarith only [hw',hb,exp_pos (-c*w),exp_pos (-c*(x+z))]
  · rw [min_eq_right h]
    have hb : exp (-(1-alpha P)*x/2 + -kappa P*L) ≤ exp (-c*w) := by
      rw [exp_le_exp]
      have ho := mul_nonneg (sub_nonneg.mpr (alpha_bounds P).2.le) hx
      have hs := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hw)
        (kappa_positive P).le
      linarith only [ho,hs,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) w)]
    linarith only [hw',hb,exp_pos (-c*(x+z))]

/-- Both contributions are spin shifts, hence the factor 1/2 for binary TV.
Missing targets contribute zero in the two mask averages. -/
theorem site (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : GroupCost.SharpPairEstimate σ G d β)
    (hb : 1 ≤ β) (hc : Rates P D β) (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hl : c ≤ P.lam/2) (ha : c ≤ -log (alpha P)) (hk : c ≤ kappa P)
    (ht : c ≤ (1-alpha P)/2) (i : Site L) :
    GroupChain.blockCost σ G d w γ i / 2 ≤
      2*P.B * (exp (-c*w) + exp (-c*((future G i:ℝ) + right G i + sites L*γ))) ∧
    GroupCost.cost σ G d w γ i / 2 ≤ P.A * exp (-c*w) := by
  constructor
  · let b := (pastRows G w (blockOf G i).1).card
    let p := 1-(1-γ)^N
    let f := future G i
    let t := right G i
    have wd : L ≤ P.D*N := by rw [hc.side_eq]; exact (grid_bounds G).2
    have hm : L ≤ 2*P.D*(f+b) := by
      have hv := complete_rows_lower G (FinalLayer.grid_mem.mp (blockOf_in_grid G i)).1 hw hbig
      rw [outsideRows_card,Nat.add_comm (pastRows _ _ _).card] at hv
      rw [hc.side_eq]
      exact hv
    obtain ⟨hx,hy⟩ := LiteralScale.target hσ hd hp hb hc hw hbig hwin h₀ h₁ i
    have hside : (1:ℝ) ≤ P.D := by exact_mod_cast P.side
    have htail : alpha P ^ (f+t) * (1-p+p*alpha P)^b ≤
        exp (-(1-alpha P)*((f:ℝ)+t)/2) * exp (-kappa P*min (sites L*γ) L) := by
      rw [sites,Nat.cast_pow]
      exact Methods.s22b (alpha_bounds P).1.le (alpha_bounds P).2.le h₀ h₁ hside
        (by exact_mod_cast wd) (by exact_mod_cast hm) t
    have hpoint := hy.trans ((add_le_add le_rfl htail).trans
      (saturated (by positivity) (mul_nonneg (Nat.cast_nonneg _) h₀) (by omega) ha hk ht))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine hx.trans ((mul_le_mul_of_nonneg_left hpoint
      (mul_nonneg (by norm_num) P.leaf_nn)).trans_eq ?_)
    unfold f t
    ring
  · have h := RouteReveal.sliding_mean hp hb hw hbig h₀ h₁ i
    rw [← hc.row_eq,← hc.rate_eq] at h
    have hw' : exp (-P.lam/2*w) ≤ exp (-c*w) := by
      rw [neg_div,exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _)
    have h' := h.trans (mul_le_mul_of_nonneg_left
      ((ReviewMaskavg.window_absorb hwin).trans hw') P.row_nn)
    linarith only [h',mul_nonneg P.row_nn (exp_pos (-c*w)).le]

/-- Main text, Methods, line 600. The positive constants and the size
threshold precede the circuit schedule. The partition is independent of
the mask, width, gate draw and target. The complementary short-window
regime is dealt with using unit TV in the total estimate. -/
theorem physical {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (L₀ : ℕ), 1 ≤ C ∧ 0 < c ∧ 1 ≤ L₀ ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L ≥ L₀,
      ∃ G : Partition L (groups L d) (groupSide d),
      ∀ (w : ℕ) (γ : ℝ), w ≤ L/4 → log (sites L) ≤ c*w → 0 ≤ γ → γ ≤ 1 →
      ∀ i : Site L,
        GroupChain.blockCost σ G d w γ i / 2 ≤
          C * (exp (-c*w) + exp (-c*((future G i:ℝ) + right G i + sites L*γ))) ∧
        GroupCost.cost σ G d w γ i / 2 ≤ C * exp (-c*w) := by
  obtain ⟨P,_,_,hc,_,_,_,_,_,_,_,_,_⟩ := LiteralScale.constants hd
  obtain ⟨r,hr,hLam,ha,hKappa⟩ := ReviewMaskavg.rate_choice P
  let C := max 1 (max (2*P.B) P.A)
  let c := min r ((1-alpha P)/2)
  let L₀ := max 1 (max (12*groupSide d) (3*cells d*(ell d+1)*(ell d+1)))
  have hc' : 0 < c := lt_min hr (half_pos (sub_pos.mpr (alpha_bounds P).2))
  refine ⟨C,c,L₀,le_max_left _ _,hc',le_max_left _ _,?_⟩
  intro σ hσ L hL
  have hside : 1 ≤ L := (le_max_left _ _).trans hL
  have hbig : 12*groupSide d ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨G,hp⟩ := LiteralScale.partitions hσ hd
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  refine ⟨G,?_⟩
  intro w γ hw hlog h₀ h₁ i
  have hl : c ≤ P.lam/2 := (min_le_left _ _).trans hLam
  have hwin : sites L * exp (-P.lam/2*w) ≤ 1 := by
    have hn : 0 < sites L := by unfold sites; positivity
    rw [neg_div,neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp hn]
    exact hlog.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
  have hb := (by norm_num : (1:ℝ) ≤ 2).trans (ShellTransfer.beta_ge (DepthProof.scale_ge hd))
  obtain ⟨hx,hy⟩ := site hσ (by omega) hp hb hc (by omega : 4*w ≤ L) hbig hwin h₀ h₁
    hl ((min_le_left _ _).trans ha) ((min_le_left _ _).trans hKappa) (min_le_right _ _) i
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
    hy.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (exp_pos _).le)⟩

end
end Paper.NewMethods
