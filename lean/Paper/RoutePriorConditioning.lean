import Paper.RoutePriorPhysical

/-!
# S4. Conditioning the normalized product law

The order of the two integrations is explicit here. The gate integral
contains the uniform joint mass of the tuple and the event fixing the
tail. Its positive probability is exactly the product of the reciprocal
sizes of the remaining blocks.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory
open FinalLayer hiding side
open Paper.Circuit Paper.BlockIteration Paper.CycleCircuit Paper.Sampler Paper.SpecialUnitary
open Paper.BandClosure
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L N D d w j : ℕ} {P : Parameters} {σ : ℕ → Fin 4}
variable {V : Fin (j+1) → Finset (Site L)}

/-- Exact probability of a prescribed tuple on the remaining blocks. -/
theorem tail_probability (h₀ : 0 < (V 0).card) (J : Picks (rest V)) :
    let p := 1 / (Fintype.card (Picks (rest V)) : ℝ)
    (0:ℝ) < Fintype.card (Picks V) ∧ 0 < p ∧
    p = (∏ k : Fin j, ((V k.succ).card:ℝ)⁻¹) ∧
    (∑ K : Picks V, if afterFirst K = J then (1:ℝ) else 0) / Fintype.card (Picks V) = p := by
  intro p
  have hne : Nonempty (Picks (rest V)) := ⟨J⟩
  have ht : (0:ℝ) < Fintype.card (Picks (rest V)) := by exact_mod_cast Fintype.card_pos
  have hhead : (0:ℝ) < (V 0).card := by exact_mod_cast h₀
  have hc : (Fintype.card (Picks V):ℝ) =
      (V 0).card * (Fintype.card (Picks (rest V)):ℝ) := by
    rw [card_picks,Fin.prod_univ_succ,card_picks,Nat.cast_mul]
  refine ⟨hc.symm ▸ mul_pos hhead ht,one_div_pos.mpr ht,?_,?_⟩
  · unfold p
    rw [card_picks,Nat.cast_prod,one_div,prod_inv_distrib]
  · unfold p
    rw [sum_fiber J (fun _ => 1),sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,hc]
    rw [← div_div,div_self hhead.ne']

/-- The head coordinate, conditional on every tail value, is uniform
on its own block. No equality of the block cardinalities is needed. -/
theorem first_probability (h₀ : 0 < (V 0).card) (J : Picks (rest V)) (x : ↥(V 0)) :
    let p := 1 / (Fintype.card (Picks (rest V)) : ℝ)
    ((∑ K : Picks V, if afterFirst K = J ∧ K 0 = x then (1:ℝ) else 0) /
      Fintype.card (Picks V)) / p = 1 / (V 0).card := by
  intro p
  unfold p
  obtain ⟨hc,_,_,hp⟩ := tail_probability h₀ J
  rw [← hp,div_div_div_cancel_right₀ hc.ne']
  simp_rw [ite_and]
  rw [sum_fiber J (fun K => if K 0 = x then 1 else 0),sum_fiber J (fun _ => 1)]
  simp

/-- Normalizing the integrated event agrees exactly with taking its
finite conditional average after the gate integral. -/
theorem integral_given_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (h₀ : 0 < (V 0).card) (J : Picks (rest V))
    (H : Ω → Picks V → ℝ) (hH : ∀ K, Integrable (fun U => H U K) μ) :
    let p := 1 / (Fintype.card (Picks (rest V)) : ℝ)
    (∫ U, (∑ K : Picks V, if afterFirst K = J then H U K else 0) /
        Fintype.card (Picks V) ∂μ) / p =
      (∑ K : Picks V, if afterFirst K = J then ∫ U, H U K ∂μ else 0) /
        (∑ K : Picks V, if afterFirst K = J then (1:ℝ) else 0) := by
  intro p
  unfold p
  obtain ⟨hc,_,_,hp⟩ := tail_probability h₀ J
  simp_rw [fun U => sum_fiber J (H U)]
  rw [integral_div,integral_finset_sum _ (fun x _ => hH _),← hp,
    div_div_div_cancel_right₀ hc.ne',sum_fiber J (fun K => ∫ U, H U K ∂μ)]

/-- The prior-loss step under the joint Haar and representative law,
conditioned on the tail event of probability p. -/
theorem conditional_product {G : GroupOrder.Partition L N D}
    {B Y E : Finset (Site L)} {i : Site L} {R Q : Labels} {a : Fin (j+1) → Point}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hu : CompactRate (D^2) P.r P.η)
    (h : Available G B Y i w E R Q a)
    (J : Picks (rest (blocks G a))) :
    let V := blocks G a
    let E' := E ∪ selected J
    let p := 1 / (Fintype.card (Picks (rest V)) : ℝ)
    let H := fun U K => residualNorm (sumOut (E ∪ selected (blk := V) K)
        (residualTable (measurement σ L d W U) B Y i))
    0 < p ∧ V 0 ⊆ Y \ E' ∧
    (∫ U, (∑ K : Picks V, if afterFirst K = J then H U K else 0) / Fintype.card (Picks V)
        ∂productHaar (Index σ L d)) / p ≤
        (1-P.η)*F σ d W B Y i E' + P.η/P.r*F σ d W B Y i (E' ∪ V 0) := by
  intro V E' p H
  have h₀ : 0 < (V 0).card := (GroupOrder.blockSites_card_bounds G (h.grid 0)).1
  obtain ⟨_,hs,hcost⟩ := conditional_loss hσ hL hd W hBY hi hu h J
  refine ⟨(tail_probability h₀ J).2.1,hs,?_⟩
  exact (integral_given_tail h₀ J H
    (fun K => (integral_F hσ hL hd W hBY i (E ∪ selected K)).1)).trans_le hcost

/-- The printed one-loss estimate with the normalized uniform sum
inside the actual gate integral. The rate is obtained by compactness
before choosing the schedule, gates, target, known set or prior losses.
The empty prior gives the first display of the lemma. -/
theorem uniform_product_loss {M : ℕ} {r : ℝ} (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {σ : ℕ → Fin 4} {L d : ℕ},
    Cyclic σ → 2 ≤ L → 4 ≤ d → ∀ (W : Site L → Gate Qubit)
      (B Y V E : Finset (Site L)) (i : Site L), Disjoint B Y → i ∉ Y →
    V ⊆ Y → E ⊆ Y \ V → 0 < V.card → V.card ≤ M →
    let ν := productHaar (Index σ L d)
    let g := fun U A => residualNorm (sumOut A (residualTable (measurement σ L d W U) B Y i))
    let one := fun U => (∑ v ∈ V, g U (insert v E)) / (V.card:ℝ)
    Integrable one ν ∧
      (∫ U, one U ∂ν) ≤ (1-η)*(∫ U, g U E ∂ν) + η/r*(∫ U, g U (E ∪ V) ∂ν) := by
  obtain ⟨η,hη,hη',hu⟩ := sphere_rate hM hr hr'
  refine ⟨η,hη,hη',?_⟩
  intro σ L d hσ hL hd W B Y V E i hBY hi hV hE hpos hcard ν g one
  have hf := fun A => integral_F hσ hL hd W hBY i A
  have hs : V ⊆ Y \ E := fun v hv =>
    mem_sdiff.mpr ⟨hV hv,fun he => (mem_sdiff.mp (hE he)).2 hv⟩
  refine ⟨(integrable_finset_sum _ (fun v _ => (hf (insert v E)).1)).div_const _,?_⟩
  unfold one g
  rw [integral_div,integral_finset_sum _ (fun v _ => (hf (insert v E)).1)]
  change (∑ v ∈ V, F σ d W B Y i (insert v E)) / (V.card:ℝ) ≤
    (1-η)*F σ d W B Y i E + η/r*F σ d W B Y i (E ∪ V)
  simp_rw [fun A => (hf A).2]
  exact compact_prior_loss hu hσ hL hd hBY hi hs hpos hcard

end
end Paper.RoutePrior
