import Paper.OperationalWitness
import Paper.ReviewWholeBoxes
import Paper.ReviewS8squareCyclic

/-!
# Separated rectangles with genuine S3 suppression

A row of disjoint three-by-three boxes leaves one cell between neighbours
and a nonempty exterior.  Occupy only each centre.  For any positive
number of boxes the joint projected norm has Haar mean strictly between
zero and one, at the original fourth-root scale and in every fixed basis.
-/

set_option autoImplicit false

namespace Paper.OperationalWitness
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.FixedInterfaces Paper.SpecialUnitary
open Paper.CoarseGrid (K_of_d K_of_d_pos artificialCells)
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.ReviewSlide Paper.ReviewSlideCyclic
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

private def centre (i : ℕ) : Point := (4*i+2,2)

private def square (i : ℕ) := Icc (4*i+1) (4*i+3) ×ˢ Icc 1 3

private theorem interior (i m : ℕ) : {centre i} ∩ artificialCells m (square i) = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro u hu
  obtain ⟨hc,ha⟩ := mem_inter.mp hu
  obtain ⟨_,w,hw,hs⟩ := mem_filter.mp ha
  rw [mem_singleton.mp hc,strictSide_iff] at hs
  apply (mem_sdiff.mp hw).2
  simp only [centre] at hs
  simp only [square,mem_product,mem_Icc]
  omega

private def rectangle (H : Regime L d K) (h : 4*r+1 ≤ count L d K*K) (i : Fin r) :
    Box L d K where
  row := 4*i+1
  lastRow := 4*i+3
  col := 1
  lastCol := 3
  occupied := {centre i}
  hr := by omega
  hc := by decide
  hrM := by omega
  hcM := by have := i.isLt; omega
  hwidth := by have := H.hK; omega
  hheight := by have := H.hK; omega
  sub := by simp only [singleton_subset_iff,mem_product,mem_Icc,centre]; omega
  positive := by simp
  empty := by
    have he : (square i \ {centre i}).Nonempty := by
      refine ⟨(4*i+1,1), ?_⟩
      simp only [square,mem_sdiff,mem_product,mem_Icc,mem_singleton,centre,Prod.mk.injEq]
      omega
    have hn := card_pos.mpr he
    rw [card_singleton]
    change 1 ≤ 2 * (square i \ {centre i}).card
    omega
  boundary := by
    change 2 * ({centre i} ∩ artificialCells _ (square i)).card ≤ _
    rw [interior,card_empty]
    simp

private theorem in_square (H : Regime L d K) (h : 4*r+1 ≤ count L d K*K) (i : Fin r)
    {x : Site L} (hx : x ∈ (rectangle H h i).sites) :
    4*i.val+1 ≤ (siteCell L d K x).1 ∧ (siteCell L d K x).1 ≤ 4*i.val+3 := by
  unfold Box.sites at hx
  rw [physRect_eq_biUnion_cells (le_trans (by decide) H.hd) H.hK H.hN] at hx
  obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
  rw [(show siteCell L d K x = u from (mem_filter.mp hx).2)]
  exact mem_Icc.mp (mem_product.mp hu).1

private def rowPlan (H : Regime L d K) (h : 4*r+1 ≤ count L d K*K) : Plan L d K r where
  regime := H
  box := rectangle H h
  sep := by
    intro i j hij x hx y hy
    have hi := in_square H h i hx
    have hj := in_square H h j hy
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    apply ReviewWhole.Variable.physical_gap (le_trans (by decide) H.hd) H.hK H.hN
    omega

private theorem outside (H : Regime L d K) (h : 4*r+1 ≤ count L d K*K) :
    (univ \ (rowPlan H h).region).Nonempty := by
  have hd := H.hd
  have hg : (0,0) ∈ grid (count L d K*K) := grid_mem.mpr ⟨by omega,by omega⟩
  have hn : 0 < (cellSites L d K (0,0)).card := lt_of_lt_of_le (by positivity)
    (cellSites_card_bounds (by omega) H.hK H.hN hg).1
  obtain ⟨x,hx⟩ := card_pos.mp hn
  refine ⟨x,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro hm
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
  have ha := in_square H h i hi
  rw [(show siteCell L d K x = (0,0) from (mem_filter.mp hx).2)] at ha
  omega

/-- Each box has nine cells, one occupied cell and no occupied boundary.
The active cut and exterior are both nonempty, and the same family works
for all fixed local output bases. -/
theorem separated (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d) (hr : 1 ≤ r)
    (hL : (4*r+1)*(20*d*K_of_d d) ≤ L) :
    ∃ S : Setup σ L d (K_of_d d) r, Nonempty S.cut.Wire ∧
      (univ \ S.plan.region).Nonempty ∧
      (∀ i, (S.plan.box i).cells.card = 9 ∧ (S.plan.box i).k = 1 ∧ (S.plan.box i).b = 0) ∧
      ∀ W : Site L → Gate Qubit,
        let a := ∫ U, familyL1 S.plan.box univ (measurement σ L d W U)
          ∂productHaar (Index σ L d)
        0 < a ∧ a ≤ exp (250000 - (d:ℝ)/23040)^r ∧ exp (250000 - (d:ℝ)/23040)^r < 1 := by
  have hd' := depth_large hd
  have hK := K_of_d_pos (le_trans (by decide) hd')
  have hN : 4*r+1 ≤ count L d (K_of_d d) := (Nat.le_div_iff_mul_le (by positivity)).mpr hL
  have h : 4*r+1 ≤ count L d (K_of_d d)*K_of_d d :=
    hN.trans (Nat.le_mul_of_pos_right _ hK)
  have H := regime hd hK (ReviewS8squareCyclic.quarter_sized hd)
    (show 1 ≤ count L d (K_of_d d) by omega)
  let S : Setup σ L d (K_of_d d) r := ⟨rowPlan H h,hσ⟩
  have facts (i : Fin r) :
      (S.plan.box i).cells.card = 9 ∧ (S.plan.box i).k = 1 ∧ (S.plan.box i).b = 0 := by
    change (square i).card = 9 ∧ ({centre i} : Finset Point).card = 1 ∧
      ({centre i} ∩ artificialCells _ (square i)).card = 0
    rw [interior,card_empty,card_singleton,square,card_product,Nat.card_Icc,Nat.card_Icc]
    omega
  refine ⟨S,S.wire_nonempty ⟨0,hr⟩,outside H h,facts,fun W => ?_⟩
  obtain ⟨_,hb,hc⟩ := ReviewS8squareCyclic.fourth_root_family hσ hd H.hN
    S.plan.box S.plan.sep univ W
  refine ⟨full_positive S W,(hb.trans hc).trans_eq ?_,?_⟩
  · have he (i : Fin r) : boxCost (S.plan.box i) = exp (250000 - (d:ℝ)/23040) := by
      rw [boxCost,(facts i).2.1,(facts i).2.2]
      congr 1
      push_cast
      ring
    simp [he]
  · have he : exp (250000 - (d:ℝ)/23040) < 1 :=
      exp_lt_one_iff.mpr (by linarith [Exposed.large hd])
    exact pow_lt_one₀ (exp_pos _).le he (by omega)

end
end Paper.OperationalWitness
