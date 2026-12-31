import Paper.NewBandPhysical
import Paper.LiteralScaleMask

/-!
# From exterior conditioning to a capped binomial moment

The cost averages the true spin discrepancy at one physical target,
with value zero for lost targets. Any fixed basis of local readout
is allowed. Each exterior contributes its own retained window.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.RoutePrior Paper.CycleCircuit
open Paper.GroupAssembly (pastLabel pastLabel_grid pastLabel_row pastLabel_injective
  blocks_disjoint grid_block_pos)
open Paper.SingleSiteConcrete (chosenBlocks succRows)
open Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {L N D d w : ℕ} {G : Partition L N D} {σ : ℕ → Fin 4}
  {W : Site L → Gate Qubit} {i : Site L} {lam q H η r γ : ℝ}

def shift (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit) (i : Site L)
    (S : Finset (Site L)) : ℝ :=
  ∫ U, deltaSite (measurement σ L d W U) (univ \ S) w i ∂productHaar (Index σ L d)

def mean (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit)
    (γ : ℝ) (i : Site L) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S * shift σ d w W i S

theorem at_mask (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit)
    (i : Site L) (S : Finset (Site L)) :
    shift σ d w W i S ≤
      F σ d W (retainedWindow (univ \ S) w i) (oldOf w i) i (oldOf w i \ (univ \ S)) := by
  by_cases hi : i ∈ (univ \ S)
  · apply le_of_eq
    unfold shift F
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ =>
      deltaSite_eq_residual_norm (bornProb_nonneg _) _ _ hi)
  · simp only [shift,deltaSite,if_neg hi,integral_zero]
    exact integral_nonneg fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem exterior (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit) (i : Site L)
    {R S : Finset (Site L)} (hR : R ⊆ univ \ oldOf w i) (hS : S ⊆ oldOf w i) :
    shift σ d w W i (R ∪ S) ≤ F σ d W (retainedWindow (univ \ R) w i) (oldOf w i) i S := by
  have hw : retainedWindow (univ \ (R ∪ S)) w i = retainedWindow (univ \ R) w i := by
    ext x
    have hn : x ∈ S → x ∉ windowOf w i := fun hx => (mem_sdiff.mp (hS hx)).2
    simp only [retainedWindow,mem_inter,mem_sdiff,mem_union]
    tauto
  have hy : oldOf w i \ (univ \ (R ∪ S)) = S := by
    ext x
    have hn : x ∈ R → x ∉ oldOf w i := fun hx => (mem_sdiff.mp (hR hx)).2
    have hs : x ∈ S → x ∈ oldOf w i := fun hx => hS hx
    simp only [mem_sdiff,mem_univ,mem_union]
    tauto
  simpa only [hw,hy] using at_mask σ d w W i (R ∪ S)

theorem early_mean (h : Whole G σ d w W i H lam q) (hl : 16*D ≤ L)
    (ht : 2*(i.1.val+1) ≤ L) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let R := Ico ((blockOf G i).1 + 1) N
    L ≤ 4*D*R.card ∧ mean σ d w W γ i ≤ H*(exp (-lam*w)+q^R.card) := by
  intro R
  refine ⟨(early G i hl ht).1,?_⟩
  unfold mean
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    simpa only [powerset_univ] using mask_normalized (I := Site L) γ
  refine le_trans (b := ∑ S : Finset (Site L),
    maskWeight γ S * (H*(exp (-lam*w)+q^R.card))) ?_ (by rw [← sum_mul,hm,one_mul])
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    ((at_mask σ d w W i S).trans
      (early_bound h hl ht (B := retainedWindow (univ \ S) w i) inter_subset_right _).2)
    (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))

theorem late_mean (h : Whole G σ d w W i H lam q) (hσ : Cyclic σ)
    (hd : 4 ≤ d) (hbig : 16*D ≤ L) (ht : L < 2*(i.1.val+1)) (hw : 4*w ≤ L)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hu : CompactRate (D^2) r η)
    (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1) (hH : 0 ≤ H) (hl : 0 < lam)
    (hpay : η*(1/r-1) ≤ lam/2) :
    let k := (pastRows G w (blockOf G i).1).card
    let p := 1-(1-γ)^N
    let a := 1-η+η/r*q
    L ≤ 8*D*k ∧ mean σ d w W γ i ≤
      H*(exp (-lam/2*w) + ∑ A : Finset (Fin k), maskWeight p A * a^min w A.card) := by
  intro k p a
  obtain ⟨hk,hsub⟩ := late G i hbig ht hw
  refine ⟨hk,?_⟩
  let t := (blockOf G i).1
  let lab := pastLabel G w t
  let V := fun u => blockSites G (lab u)
  let Y := oldOf w i
  let B := fun R => retainedWindow (univ \ R) w i
  let f := fun R => F σ d W (B R) Y i
  let g := fun A : Finset (Fin k) => H*(exp (-lam/2*w) + a^min w A.card)
  have ht' : t < N := (grid_mem.mp (blockOf_in_grid G i)).1
  have hg : ∀ u, lab u ∈ grid N := pastLabel_grid ht'
  have hs : ∀ u, V u ⊆ Y := fun u => (hsub _ (pastLabel_row u)).2 u.2.val
  have hdis : ∀ u u', u ≠ u' → Disjoint (V u) (V u') :=
    fun _ _ hne => blocks_disjoint ((pastLabel_injective G w t).ne hne)
  have hn : ∀ u, (V u).Nonempty := fun u => card_pos.mp (grid_block_pos G (hg u))
  have hL : 2 ≤ L := by have := G.positive; omega
  have hBY (R) : Disjoint (B R) Y :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  have he (R S) : f R S = meanResidual σ L d (B R) (Y \ S) i :=
    (integral_F hσ hL hd W (hBY R) i S).2
  unfold mean
  refine (LiteralScale.mask_bound h₀ h₁ Y V hs hdis hn w _ f g ?_ ?_ ?_).trans_eq ?_
  · exact fun _ hR _ hS => exterior σ d w W i hR hS
  · intro R S S' hm
    rw [he,he]
    exact meanResidual_mono_del (B R) Y i hm
  · intro R _ pat
    have Hsel := selected_bound h hσ hL hd (B := B R) inter_subset_right hu hr hη hη' hH hl
      (min_le_right (succRows pat).card w) hpay (fun j => lab (chosenBlocks w pat j))
      (fun _ => hg _) (fun _ _ hne => (RouteReveal.physical_order G w t w pat).injective.ne hne)
      (fun _ => hs _)
    simpa only [RoutePrior.average,empty_union,min_comm (succRows pat).card w] using Hsel
  · have hm : ∑ A : Finset (Fin k), maskWeight p A = 1 := by
      simpa only [powerset_univ] using mask_normalized (I := Fin k) p
    change ∑ A : Finset (Fin k), maskWeight p A * g A = _
    unfold g
    simp_rw [mul_left_comm (maskWeight p _) H]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hm,one_mul]

end
end Paper.NewBand
