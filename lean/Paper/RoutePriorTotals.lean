import Paper.RoutePriorFlags

/-!
# S4. Sum the actual target costs after the conditional induction

At a fixed target, keep the two physical-row terms separate until the
exterior-row estimate is applied. In the block comparison, count the
window term once at each site and use the maximum block area only for
the term that depends on both distances to the edge.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.WholeCost Paper.SingleSiteConcrete Paper.Sampler
open Paper.AdaptiveWindow Paper.MainTheorems
noncomputable section

variable {L d w : ℕ} {P : Parameters} {γ τ : ℝ}

/-- The two successive physical-row inequalities for a fixed mask. -/
theorem row_terms (hd : 1 ≤ d) (hp : UnreadPair d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) (T : Finset (Site L)) (i : Site L) :
    let B := retainedWindow T w i
    let C := extendedWindow T d w i \ B
    let M := (outsideRows L d w (blockOf L d i).1).card
    let A := distanceCoefficient d + 16*exp 1
    let r := exp (-WholeCost.rate d*w)
    meanResidual L d B C i ≤ A*sites L*(r + exp (-(M:ℝ))) ∧
      A*sites L*(r + exp (-(M:ℝ))) ≤ 2*A*sites L*r := by
  intro B C M A r
  have hN := grid_nonempty hd hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  have hd0 := (coefficients_nonneg d).1
  have hn : 0 ≤ sites L := Nat.cast_nonneg _
  have hcard : (C.card:ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site,sq] using card_le_univ C
    exact_mod_cast hs
  have hgap (x : Site L) (hx : x ∈ C) : w < radius i x :=
    lt_of_lt_of_le (extendedWindow_gap hx) (le_max_left _ _)
  have hr : 0 ≤ r := (exp_pos _).le
  constructor
  · refine (Methods.row_reveals hd hp hN T i w).trans ?_
    calc
      _ = distanceSum d i C + 16*exp 1*(C.card*exp (-(M:ℝ))) := by
        unfold distanceSum C M B
        ring
      _ ≤ distanceCoefficient d*(sites L*r) + 16*exp 1*(sites L*exp (-(M:ℝ))) :=
        add_le_add (distance_sum hd hN hgap)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (exp_pos _).le)
            (by positivity))
      _ ≤ _ := by
        unfold A
        linarith only [mul_nonneg (mul_nonneg hd0 hn) (exp_pos (-(M:ℝ))).le,
          mul_nonneg (mul_nonneg (by positivity : 0 ≤ 16*exp 1) hn) hr]
  · have hexp : exp (-(M:ℝ)) ≤ r := by
      have hside : 0 < (side d : ℝ) := by exact_mod_cast side_pos hd
      rw [show r = exp (-WholeCost.rate d*w) from rfl,exp_le_exp,neg_mul]
      apply neg_le_neg
      rw [WholeCost.rate,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
      have hm : 2*w ≤ side d*M := Methods.exterior_width hd hk hw hbig
      have hm' : 2*(w:ℝ) ≤ (side d:ℝ)*M := by exact_mod_cast hm
      nlinarith
    have hA : 0 ≤ A := add_nonneg hd0 (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp)
      (mul_nonneg hA hn)).trans_eq (by ring)

/-- S22c for the actual sites, with both reflected distances retained. -/
theorem position_sum (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hτ : 0 < τ) :
    (∑ i : Site L, exp (-τ*((later d i:ℝ)+rightward d i)/2)) ≤
      (side d:ℝ)^2 / (1-exp (-τ/2))^2 := by
  let N := N_of_Ld L d
  obtain ⟨he,hb⟩ := ReviewMaskavg.s22c N (side d) hτ
  rw [BandAssembly.reflected_blocks hd hN]
  refine le_trans ?_ (he.trans_le hb)
  refine sum_le_sum fun f hf => sum_le_sum fun t ht => ?_
  have hf' := mem_range.mp hf
  have ht' := mem_range.mp ht
  let p := (N-(f+1),N-(t+1))
  calc
    _ = ∑ _i ∈ blockSites L d p, exp (-τ*((f:ℝ)+t)/2) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : blockOf L d i = p := (mem_filter.mp hi).2
      have hf'' : later d i = f := by
        unfold later
        rw [hi']
        change N - (N - (f+1) + 1) = f
        omega
      have ht'' : rightward d i = t := by
        unfold rightward
        rw [hi']
        change N - (N - (t+1) + 1) = t
        omega
      rw [hf'',ht'']
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast blockSites_card_le hd hN p)
        (exp_pos _).le

/-- Average the fixed-mask comparison, charging the row term at most
once per lattice site, and absorb the distance prefactor. -/
theorem row_total (hd : 1 ≤ d) (hp : UnreadPair d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-WholeCost.rate d/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    (∑ i : Site L, SlidingCost.cost L d w γ i) ≤
      2*(distanceCoefficient d + 16*exp 1)*sites L*exp (-WholeCost.rate d/2*w) := by
  let A := distanceCoefficient d + 16*exp 1
  let r := exp (-WholeCost.rate d/2*w)
  have hA : 0 ≤ A := add_nonneg (coefficients_nonneg d).1 (by positivity)
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  calc
    _ ≤ ∑ _i : Site L, 2*A*r := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans (b := ∑ S : Finset (Site L), maskWeight γ S * (2*A*r)) ?_
        (by rw [← sum_mul,hm,one_mul])
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))
      split
      · obtain ⟨hx,hy⟩ := row_terms hd hp hw hbig (univ \ S) i
        refine (hx.trans hy).trans ?_
        rw [mul_assoc (2*A)]
        exact mul_le_mul_of_nonneg_left (ReviewMaskavg.window_absorb hwin) (by positivity)
      · unfold r
        positivity
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Site L) = L^2 by simp [Site,sq]]
      unfold A r sites
      ring

/-- Common summation of S22a across actual targets in either partition.
The row count, both distances and the physical position sum enter
separately, before using the scalar S22b bound. -/
theorem sum_targets (P : Parameters) (N w : ℕ) (γ : ℝ)
    (cost : Site L → ℝ) (f t b : Site L → ℕ)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hwidth : L ≤ P.D*N) (hM : ∀ i, L ≤ 2*P.D*(f i+b i))
    (hpos : (∑ i, exp (-(1-alpha P)*((f i:ℝ)+t i)/2)) ≤
      (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2)
    (hpoint : ∀ i, let p := 1-(1-γ)^N
      cost i ≤ 2*P.B*(alpha P^w + alpha P^(f i+t i)*(1-p+p*alpha P)^b i)) :
    let τ := 1-alpha P
    let κ := ReviewMaskavg.kappa P
    (∑ i, cost i) ≤
      2*P.B*(sites L*alpha P^w + (P.D:ℝ)^2/(1-exp (-τ/2))^2 * exp (-κ*min (sites L*γ) L)) := by
  intro τ κ
  have hside : (1:ℝ) ≤ P.D := by exact_mod_cast P.side
  have hprod : 0 ≤ 2*P.B := mul_nonneg (by norm_num) P.leaf_nn
  let r := exp (-κ*min (sites L*γ) L)
  calc
    _ ≤ ∑ i, 2*P.B*(alpha P^w + exp (-τ*((f i:ℝ)+t i)/2)*r) := by
      refine sum_le_sum fun i _ =>
        (hpoint i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hprod)
      unfold τ r κ ReviewMaskavg.kappa
      rw [sites,Nat.cast_pow]
      exact Methods.s22b (alpha_bounds P).1.le (alpha_bounds P).2.le h₀ h₁ hside
        (by exact_mod_cast hwidth) (by exact_mod_cast hM i) (t i)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul,
        show Fintype.card (Site L) = L^2 by simp [Site,sq]]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hpos (exp_pos _).le)) hprod

/-- Sum S22a with the sharp S22b exponents. The first term has exactly
n targets, even on the outermost partially filled blocks. -/
theorem block_total (hd : 4 ≤ d) (hp : UnreadPair d)
    (hD : P.D = side d) (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let τ := 1-alpha P
    let κ := ReviewMaskavg.kappa P
    (∑ i : Site L, BandChain.blockCost L d w γ i) ≤
      2*P.B*(sites L*alpha P^w + (P.D:ℝ)^2/(1-exp (-τ/2))^2 * exp (-κ*min (sites L*γ) L)) := by
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  refine sum_targets P (N_of_Ld L d) w γ (BandChain.blockCost L d w γ) (later d)
    (rightward d) (fun i => (pastRows L d w (blockOf L d i).1).card) h₀ h₁ ?_ ?_ ?_ ?_
  · have hwidth := rowStart_le hd1 hN (N_of_Ld L d)
    rw [rowStart_end hd1 hN] at hwidth
    rwa [hD]
  · intro i
    have hk := (grid_mem.mp (blockOf_in_grid hd1 hN i)).1
    have hM := complete_rows_lower hd1 hk hw hbig
    rw [outsideRows_card,Nat.add_comm (pastRows _ _ _ _).card] at hM
    rw [hD]
    exact hM
  · rw [hD]
    exact position_sum hd1 hN (sub_pos.mpr (alpha_bounds P).2)
  · intro i
    obtain ⟨hx,hy⟩ := ordered_s22a hd hp hB hl hv hu hw hbig hwin h₀ h₁ i
    exact hx.trans hy

/-- Convert both spin bounds into the same TV units. -/
theorem combine_spin (P : Parameters) (L w : ℕ) (γ : ℝ) {x row block : ℝ}
    (hs : 2*x ≤ row + block)
    (hr : row ≤ 2*P.A*sites L*exp (-P.lam/2*w))
    (hb : block ≤ 2*P.B*(sites L*alpha P^w + (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2 *
      exp (-ReviewMaskavg.kappa P*min (sites L*γ) L))) :
    x ≤ P.A*sites L*exp (-P.lam/2*w) + P.B*(sites L*alpha P^w +
      (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2 * exp (-ReviewMaskavg.kappa P*min (sites L*γ) L)) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  exact (hs.trans (add_le_add hr hb)).trans_eq (by ring)

/-- The two actual comparison costs in TV units. No padding is used
when either contribution proportional to the site count is summed. -/
theorem ordered_total (hd : 4 ≤ d) (hp : UnreadPair d)
    (hD : P.D = side d) (hA : P.A = distanceCoefficient d + 16*exp 1)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let τ := 1-alpha P
    let κ := ReviewMaskavg.kappa P
    retainedError L d w γ ≤ P.A*sites L*exp (-P.lam/2*w) +
      P.B*(sites L*alpha P^w + (P.D:ℝ)^2/(1-exp (-τ/2))^2 * exp (-κ*min (sites L*γ) L)) := by
  intro τ κ
  have hd1 : 1 ≤ d := by omega
  have hs := BandChain.decomposition_twice hd1 (grid_nonempty hd1 hbig) w h₀ h₁
  have hr := row_total hd1 hp hw hbig (hl ▸ hwin) h₀ h₁
  rw [← hA,← hl] at hr
  have hb := block_total hd hp hD hB hl hv hu hw hbig hwin h₀ h₁
  exact combine_spin P L w γ hs hr hb

end
end Paper.RoutePrior
