import Paper.RoutePriorPermanent
import Paper.RoutePriorSphere
import Paper.ReviewMaskavgIteration

/-!
# S4. The independent ordered choice of sites in the balanced grid

The depth threshold, both discounts and the single-site comparison rate
precede the choices of the lattice, basis, prefix, prior losses, witnesses
and additional blocks. The whole-loss input uses the finite reserve sum.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.WholeCost Paper.CycleCircuit Paper.BlockIteration
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L N D d w j : ℕ} {P : Parameters} {σ : ℕ → Fin 4}

/-- The conditional expectation given any particular choice of the
later representatives. The numerator and denominator both use counting
measure on the original tuple space, so their common normalizer cancels. -/
theorem conditional_loss {G : GroupOrder.Partition L N D}
    {B Y E : Finset (Site L)} {i : Site L} {R Q : Labels} {a : Fin (j+1) → Point}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hu : CompactRate (D^2) P.r P.η)
    (h : Available G B Y i w E R Q a)
    (J : Picks (rest (blocks G a))) :
    let V := blocks G a
    let f := F σ d W B Y i
    let E' := E ∪ selected J
    let z := ∑ K : Picks V, if afterFirst K = J then (1:ℝ) else 0
    0 < z ∧ V 0 ⊆ Y \ E' ∧
      (∑ K : Picks V, if afterFirst K = J then f (E ∪ selected K) else 0) / z ≤
        (1-P.η)*f E' + P.η/P.r*f (E' ∪ V 0) := by
  obtain ⟨hpos,hM⟩ := GroupOrder.blockSites_card_bounds G (h.grid 0)
  dsimp only
  refine ⟨?_,first_available (h.free 0) h.disjoint_first J,?_⟩
  · rw [sum_fiber J (fun _ => 1),sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
    exact_mod_cast hpos
  · rw [conditional J]
    exact fixed_tail (V := blocks G a) hσ hL hd hu W hBY hi
      (h.free 0) hpos hM h.disjoint_first J

/-- Eq. two on the original physical grid. Nothing here restricts how
the known sites were chosen outside the old region. -/
theorem balanced_iteration (hd : 4 ≤ d) (hp : UnreadPair d)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (W : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L)
    (R Q : Labels) (a : Fin j → Point)
    (ha : ∀ k, a k ∈ grid (N_of_Ld L d))
    (hdiff : ∀ k l, k ≠ l → (a k).1 ≠ (a l).1)
    (hfresh : ∀ k, ∀ p ∈ R, (a k).1 ≠ p.1)
    (hcap : j+(R.card+Q.card) ≤ w) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    let V := fun k => blockSites L d (a k)
    E ⊆ Y →
    Holes d (insert i (B ∪ (Y \ E))) R Prod.fst →
    Holes d (insert i (B ∪ (Y \ E))) Q Prod.snd →
    (∀ k, V k ⊆ Y \ E) →
    average (F standard d W B Y i) E V ≤ 2*P.B * alpha P^j * P.ξ^(R.card+Q.card) ∧
      2*P.B * alpha P^j * P.ξ^(R.card+Q.card) ≤ 2*P.B * alpha P^(j+(R.card+Q.card)) := by
  intro B Y V hE hr hq hfree
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hL : 2 ≤ L := by have := side_pos hd1; omega
  have hL1 : 1 ≤ L := by omega
  let G := ReviewBandchain.grouped hL1 hd1
  have hBY : Disjoint B Y := blockWindow_disjoint_old hd1 hN T w i
  have hi : i ∉ Y := not_mem_oldRegion hd1 hN w i
  have he : blocks G a = V := funext fun k => balanced_sites hd1 hL1 hbig (a k)
  have h : Available G B Y i w E R Q a := by
    refine ⟨hE,(balanced_holes hd1 hL1 hbig _ _ _).mpr hr,
      (balanced_holes hd1 hL1 hbig _ _ _).mpr hq,?_,?_,hdiff,hfresh,hcap⟩
    · rw [coarseCount,max_eq_right hN]
      exact ha
    · intro k
      rw [show GroupOrder.blockSites G (a k) = V k from congrFun he k]
      exact hfree k
  rw [← he]
  refine ⟨induction_on_first standard_cyclic hL hd W hBY hi hu hwin ?_ h,
    relax P j (R.card+Q.card)⟩
  intro A S _ hs hc
  rw [standard_meanResidual,hB,hl,hv]
  exact finite_whole hd1 hp hw hbig T (Y \ A) i S Q sdiff_subset
    ((balanced_holes hd1 hL1 hbig _ _ _).mp hs) ((balanced_holes hd1 hL1 hbig _ _ _).mp hc)

/-- The choices in S4 for any positive distance and unread exponents,
including the concrete grouped comparison in S11. In both cases η is
obtained from compactness after r has been chosen. -/
theorem compact_parameters {A B lam β : ℝ} (hD : 1 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < lam) (hb : 0 < β) :
    ∃ P : Parameters, P.D = D ∧ P.A = A ∧ P.B = B ∧ P.lam = lam ∧ P.v = exp (-β/3) ∧
      P.ξ = exp (-min (P.lam/2) (β/3)) ∧ exp (-β) < P.r ∧ P.η < 1 ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧ CompactRate (D^2) P.r P.η := by
  let v := exp (-β/3)
  let ξ := max v (exp (-lam/2))
  have hv : 0 < v := exp_pos _
  have hv' : v < 1 := exp_lt_one_iff.mpr (by linarith)
  have hx : ξ < 1 := max_lt hv' (exp_lt_one_iff.mpr (by linarith))
  have hξ : v ≤ ξ := le_max_left _ _
  let r := (1+ξ)/2
  have hr : ξ < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨η,hη,hη',hu⟩ := sphere_rate (pow_pos (show 0 < D from hD) 2)
    ((hv.trans_le hξ).trans hr) hr'
  let P : Parameters := ⟨D,A,B,lam,v,ξ,η,r,hD,hA,hB,hl,hv.le,hξ,
    le_max_right _ _,hη,hη'.le,hr,hr'⟩
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,?_,?_,hη',Methods.xi_lt_alpha P,(alpha_bounds P).2,hu⟩
  · change ξ = exp (-min (lam/2) (β/3))
    unfold ξ v
    rw [neg_div,neg_div,max_comm]
    rcases le_total (lam/2) (β/3) with h|h
    · rw [min_eq_left h,max_eq_left (exp_le_exp.mpr (neg_le_neg h))]
    · rw [min_eq_right h,max_eq_right (exp_le_exp.mpr (neg_le_neg h))]
  · exact lt_trans (show exp (-β) < v by unfold v; rw [exp_lt_exp]; linarith)
      (hξ.trans_lt hr)

/-- The two coefficients here are exactly those from summing the
physical distance and finite reserve costs. They are fixed before the
grid size and all the choices of sites. -/
theorem ordered_parameters (hd : 1 ≤ d) :
    ∃ P : Parameters,
      P.D = side d ∧ P.A = distanceCoefficient d + 16*exp 1 ∧
      P.B = distanceCoefficient d + reserveCoefficient d ∧
      P.lam = WholeCost.rate d ∧ P.v = discount ∧
      P.ξ = exp (-min (P.lam/2) (1/3)) ∧ exp (-1) < P.r ∧ P.η < 1 ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧
      CompactRate ((side d)^2) P.r P.η := by
  obtain ⟨hdist,hres⟩ := coefficients_nonneg d
  exact compact_parameters (side_pos hd) (add_nonneg hdist (by positivity))
    (add_nonneg hdist hres) (rate_pos hd) (by norm_num : (0:ℝ) < 1)

/-- The choices and the conclusion as stated in S4. R consists of whole
losses or future blocks, Q of any selected rightward blocks. Only R must
have distinct rows. The last two inequalities are the two parts of Eq. two. -/
theorem physical_iteration :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ P : Parameters,
      P.D = side d ∧ P.B = distanceCoefficient d + reserveCoefficient d ∧
      P.lam = WholeCost.rate d ∧ P.v = discount ∧
      P.ξ = exp (-min (P.lam/2) (1/3)) ∧ exp (-1) < P.r ∧ P.η < 1 ∧
      P.ξ < alpha P ∧ alpha P < 1 ∧
      ∀ (L w j : ℕ), 4*w ≤ L → 12*side d ≤ L → sites L * exp (-P.lam/2*w) ≤ 1 →
      ∀ (W : Site L → Gate Qubit) (T E : Finset (Site L)) (i : Site L)
        (R Q : Labels) (a : Fin j → Point),
      let B := blockWindow T d w i
      let Y := oldRegion L d w (blockOf L d i).1
      let V := fun k => blockSites L d (a k)
      E ⊆ Y →
      R ⊆ grid (N_of_Ld L d) →
      (∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 ≠ q.1) →
      (∀ p ∈ R, blockSites L d p ⊆ E ∨ (blockOf L d i).1 < p.1) →
      Q ⊆ grid (N_of_Ld L d) →
      (∀ p ∈ Q, p.1 = (blockOf L d i).1 ∧ (blockOf L d i).2 < p.2) →
      (∀ k, a k ∈ grid (N_of_Ld L d)) → (∀ k, V k ⊆ Y \ E) →
      (∀ k l, k ≠ l → (a k).1 ≠ (a l).1) → (∀ k, ∀ p ∈ R, (a k).1 ≠ p.1) →
      j + (R.card+Q.card) ≤ w →
      (∑ J : Picks V, F standard d W B Y i (E ∪ selected J)) / Fintype.card (Picks V) ≤
        2*P.B * alpha P^j * P.ξ^(R.card+Q.card) ∧
      2*P.B * alpha P^j * P.ξ^(R.card+Q.card) ≤ 2*P.B * alpha P^(j+(R.card+Q.card)) := by
  obtain ⟨d₀,hd₀,hp⟩ := unread_pair
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨P,hD,_,hB,hl,hv,hξ,hr,hη,hα,hα',hu⟩ := ordered_parameters hd1
  refine ⟨P,hD,hB,hl,hv,hξ,hr,hη,hα,hα',?_⟩
  intro L w j hw hbig hwin W T E i R Q a B Y V hE hR hrd hrw hQ hcw ha hf hdiff hfresh hcap
  have hN := grid_nonempty hd1 hbig
  exact balanced_iteration (P := P) (by omega) (hp d hd) hB hl hv hu hw hbig hwin
    W T E i R Q a ha hdiff hfresh hcap hE
    (permanent_rows hd1 hN hE hR hrd hrw T) (permanent_columns hd1 hN hQ hcw T E w) hf

end
end Paper.RoutePrior
