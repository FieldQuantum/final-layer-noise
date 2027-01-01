import Paper.ReviewTensorlocalTarget
import Paper.GroupCostSharp

/-!
# The physical corner sum at the S11 constants

Count the actual sites at each pair of reflected group coordinates.
The representative loss probability uses the group side D, and the
position factor retains both the future rows and the columns to the right.
-/

set_option autoImplicit false
namespace Paper.DepthProof.Corner
open Finset Real BandAudit
open FinalLayer hiding side rate
open Paper.Circuit Paper.GroupOrder Paper.GroupAssembly Paper.GroupChain
open Paper.GroupCost Paper.BandClosure Paper.CycleCircuit Paper.ShellTransfer
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L N D d w : ℕ} {γ x : ℝ} {σ : ℕ → Fin 4}

def future (G : Partition L N D) (i : Site L) := N - ((blockOf G i).1 + 1)
def right (G : Partition L N D) (i : Site L) := N - ((blockOf G i).2 + 1)

/-- Both components of the position count occur before the loss event. -/
theorem position_sum (G : Partition L N D) (hx : 0 ≤ x) (hx' : x < 1) :
    (∑ i, x^(future G i) * x^(right G i)) ≤ (D:ℝ)^2/(1-x)^2 := by
  rw [reflected_blocks G]
  calc
    _ ≤ ∑ f ∈ range N, ∑ t ∈ range N, (D:ℝ)^2 * (x^f * x^t) := by
      refine sum_le_sum fun f hf => sum_le_sum fun t ht => ?_
      let C := blockSites G (N-(f+1),N-(t+1))
      have h : ∀ i ∈ C, future G i = f ∧ right G i = t := by
        intro i hi
        have he : blockOf G i = (N-(f+1),N-(t+1)) := (mem_filter.mp hi).2
        rw [future,right,he]
        dsimp only
        have := mem_range.mp hf
        have := mem_range.mp ht
        omega
      have hc : (C.card : ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast blockSites_card_le G _
      calc
        _ = ∑ _i ∈ C, x^f * x^t := by
          refine sum_congr rfl fun i hi => ?_
          rw [(h i hi).1,(h i hi).2]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (D:ℝ)^2 * (∑ f ∈ range N, ∑ t ∈ range N, x^f * x^t) := by
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (count_corner hx hx' N) (sq_nonneg (D:ℝ))).trans_eq ?_
      rw [div_pow,one_pow,mul_div_assoc',mul_one]

/-- The exact physical cover, including the cases of zero past or future rows. -/
theorem complete (G : Partition L N D) (i : Site L) (hw : 4*w ≤ L) (hbig : 12*D ≤ L) :
    let f := future G i
    let b := pastCount G w f
    (outsideRows G w (blockOf G i).1).card = f+b ∧
    (L:ℝ) ≤ 2 * D * (f+b : ℕ) := by
  intro f b
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have he : (outsideRows G w (blockOf G i).1).card = f+b := by
    have hf : N - (f+1) = (blockOf G i).1 := by unfold f future; omega
    unfold b pastCount
    rw [hf,outsideRows_card,Nat.add_comm]
    rfl
  refine ⟨he,?_⟩
  rw [← he]
  exact_mod_cast complete_rows_lower G hk hw hbig

/-- Lower bound on the effective number of successful rows. -/
theorem loss_rows (G : Partition L N D) (i : Site L)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    let f := future G i
    let b := pastCount G w f
    let p := 1-(1-γ)^N
    (1-exp (-1))/(2*(D:ℝ)^2) * min (sites L * γ) L ≤ p * (f+b : ℕ) := by
  intro f b p
  rw [sites,Nat.cast_pow]
  exact Methods.loss_rows hg hg' (by exact_mod_cast side_pos G)
    (by exact_mod_cast (grid_bounds G).2) (complete G i hw hbig).2

def exponent (P : Parameters) (D : ℕ) : ℝ :=
  (1-BandClosure.alpha P)*(1-exp (-1))/(4*(D:ℝ)^2)

theorem exponent_pos (P : Parameters) (hD : 1 ≤ D) : 0 < exponent P D := by
  have := sub_pos.mpr (alpha_bounds P).2
  have := sub_pos.mpr (exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num))
  unfold exponent
  positivity

/-- The capped moment and the loss exponent for one physical target. -/
theorem target (P : Parameters) (G : Partition L N D) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hu : ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r)
    (hleaf : Deleted σ G d P.B P.lam P.v) (i : Site L) :
    let f := future G i
    let t := right G i
    let b := pastCount G w f
    let p := 1-(1-γ)^N
    let a := BandClosure.alpha P
    let q := exp (-(1-a)/2)
    blockCost σ G d w γ i ≤ 2*P.B * capMean a p b f t w ∧
    capMean a p b f t w ≤ a^w + a^(f+t)*(1-p+p*a)^b ∧
    a^(f+t)*(1-p+p*a)^b ≤ q^f * q^t * exp (-exponent P D * min (sites L * γ) L) := by
  intro f t b p a q
  obtain ⟨z,hz,ht⟩ := block_error_trials P hσ hd hg hg' hu i hw hbig hwin hleaf
  obtain ⟨hp,hp'⟩ := success_bounds hg hg' N
  have ha := alpha_bounds P
  refine ⟨hz.trans (one_target z ht P.leaf_nn P.discount P.discount_le
    ((exp_pos _).trans_le P.window) P.mix P.mix_le P.gap P.strict
    (window_budget w hwin P.window) hp hp'),?_,?_⟩
  · rw [show 1-p+p*a = 1-(1-a)*p by ring]
    exact capped hp hp' ha.1.le b f t w
  · have h := Methods.s22b ha.1.le ha.2.le hg hg' (D := D)
      (by exact_mod_cast side_pos G) (N := N) (by exact_mod_cast (grid_bounds G).2)
      (complete G i hw hbig).2 t
    have he : q^f * q^t = exp (-(1-a)*((f:ℝ)+t)/2) := by
      rw [show q = exp (-(1-a)/2) from rfl,← exp_nat_mul,← exp_nat_mul,← exp_add]
      congr 1
      ring
    rw [he,sites,Nat.cast_pow]
    exact h

/-- The full population of sites is charged in the window term only. The
remaining loss term uses the exact D² corner factor from the grouped grid. -/
theorem grouped_sum (P : Parameters) (G : Partition L N D) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hu : ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r)
    (hleaf : Deleted σ G d P.B P.lam P.v) :
    let a := BandClosure.alpha P
    let q := exp (-(1-a)/2)
    (∑ i, blockCost σ G d w γ i) ≤
      2*P.B * (sites L * a^w + (D:ℝ)^2/(1-q)^2 * exp (-exponent P D * min (sites L * γ) L)) := by
  intro a q
  let e := exp (-exponent P D * min (sites L * γ) L)
  have hq : q < 1 := exp_lt_one_iff.mpr (by unfold a; linarith [(alpha_bounds P).2])
  have hB : 0 ≤ 2*P.B := mul_nonneg (by norm_num) P.leaf_nn
  calc
    _ ≤ ∑ i, 2*P.B * (a^w + q^(future G i) * q^(right G i) * e) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨h₁,h₂,h₃⟩ := target P G hσ hd hw hbig hg hg' hwin hu hleaf i
      exact h₁.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (add_le_add le_rfl h₃)) hB)
    _ = 2*P.B * (sites L * a^w + (∑ i, q^(future G i) * q^(right G i)) * e) := by
      rw [← Finset.mul_sum,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_univ]
      simp only [sites, Site, Fintype.card_prod, Fintype.card_fin, sq]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (position_sum G (exp_pos _).le hq) (exp_pos _).le)) hB

/-- Both physical band orders at their original group dimensions. The
decay parameter is fixed before selecting any size, schedule or loss rate. -/
theorem grouped_error (hd : 550 ≤ d) :
    ∃ P : Parameters, P.D = groupSide d ∧
      P.v = exp (-|log (√(2*exp (-50*scale d)))|/36) ∧ 0 < exponent P P.D ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ {L w : ℕ} {γ : ℝ}, 3*(ell d+1) ≤ blocks L d →
        4*w ≤ L → 12*P.D ≤ L → 0 ≤ γ → γ ≤ 1 →
        sites L * exp (-P.lam/2*w) ≤ 1 →
        let a := BandClosure.alpha P
        let q := exp (-(1-a)/2)
        retainedError σ L d w γ ≤
          sites L * P.A * (sites L * exp (-P.lam*w)) +
          2*P.B * (sites L * a^w +
            (P.D:ℝ)^2/(1-q)^2 * exp (-exponent P P.D * min (sites L * γ) L)) := by
  let D := groupSide d
  let β := beta (scale d)
  have hβ : 1 ≤ β := (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (scale_ge hd))
  have hD : 1 ≤ D := by
    have := cells_lower hd
    unfold D groupSide
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨P,hside,hA,hB,hl,hv,hu⟩ := GroupAssembly.parameters hD
    (by positivity : 0 ≤ 144 * exp 1 * (exp 1 + 1)) (bound_nonneg D)
    (GroupCost.rate_pos hD) (sharpDiscount_pos β).le (sharpDiscount_lt_one (zero_lt_one.trans_le hβ))
  refine ⟨P,hside,?_,exponent_pos P P.side,?_⟩
  · rw [hv,sharpDiscount]
    unfold β
    rw [beta_eq (scale_ge hd),weight_eq]
    congr 1
    ring
  intro σ hσ L w γ hN hw hbig hg hg' hwin a q
  rw [hside] at hbig ⊢
  obtain ⟨T,ht⟩ := partition_exists hd hN (σ (d-1))
  let G := asPartition hd T
  have hp : SharpPairEstimate σ G d β := sharp_cyclic hσ hd (by omega) T ht
  have hleaf : Deleted σ G d P.B P.lam P.v := by
    rw [hB,hv]
    exact hp.deleted_of_rate hβ hl.le
  refine (GroupChain.decomposition σ G d w hg hg').trans (add_le_add ?_
    (grouped_sum P G hσ (by omega) hw hbig hg hg' hwin hu hleaf))
  have h := sum_le_sum (s := (univ : Finset (Site L))) fun i _ =>
    hp.cost_le hβ hw hbig hg hg' hl.le hwin i
  rw [hA,mul_assoc (sites L) _ (sites L * _)]
  simpa only [sum_const,nsmul_eq_mul,card_univ,sites,Site,Fintype.card_prod,Fintype.card_fin,sq]
    using h

end
end Paper.DepthProof.Corner
