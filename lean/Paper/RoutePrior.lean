import Paper.RoutePriorCompactBlock
import Paper.BlockIterationPhysical
import Paper.WholeCostBit
import Mathlib.Algebra.BigOperators.Fin

/-!
# S4. Conditioning on the last j representatives

The product law is uniform on the dependent tuple of sites. Its fibers
over fixed choices in blocks two through j+1 are in bijection with the
sites of the first block, even if the blocks have unequal sizes.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.BlockIteration Paper.CycleCircuit Paper.Sampler Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d m M : ℕ} {σ : ℕ → Fin 4}
variable {B Y E : Finset (Site L)} {i : Site L} {r η : ℝ}

/-- The blocks remaining after removal of the first coordinate. -/
abbrev rest (V : Fin (m+1) → Finset (Site L)) := fun k : Fin m => V k.succ

def afterFirst {V : Fin (m+1) → Finset (Site L)} (J : Picks V) : Picks (rest V) :=
  fun k => J k.succ

def average (f : Finset (Site L) → ℝ) (E : Finset (Site L))
    (V : Fin m → Finset (Site L)) : ℝ :=
  (∑ J : Picks V, f (E ∪ selected J)) / Fintype.card (Picks V)

theorem average_zero (f : Finset (Site L) → ℝ) (E : Finset (Site L))
    (V : Fin 0 → Finset (Site L)) : average f E V = f E := by
  have he : ∀ J : Picks V, selected J = ∅ := by intro J; simp [BlockIteration.selected]
  simp only [average,he,union_empty,sum_const,card_univ,card_picks,
    Fintype.prod_empty,nsmul_eq_mul,Nat.cast_one,one_mul,div_one]

variable {V : Fin (m+1) → Finset (Site L)}

theorem selected_cons (J : Picks (rest V)) (x : ↥(V 0)) :
    selected (blk := V) (Fin.cons x J) = insert x.val (selected J) := by
  ext y
  simp only [BlockIteration.selected,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨k,hk⟩
    cases k using Fin.cases with
    | zero => exact Or.inl (by simpa using hk.symm)
    | succ k => exact Or.inr ⟨k,by simpa using hk⟩
  · rintro (rfl|⟨k,hk⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨k.succ,by simpa using hk⟩

/-- A counting identity on each fiber of the projection to the final m
choices. In particular, applying it to the constant one gives the mass
used when conditioning. -/
theorem sum_fiber (J : Picks (rest V)) (f : Picks V → ℝ) :
    (∑ K : Picks V, if afterFirst K = J then f K else 0) =
      ∑ x : ↥(V 0), f (Fin.cons x J) := by
  let e := Fin.consEquiv (fun k => ↥(V k))
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have ht (K : Picks (rest V)) : afterFirst (e (x,K)) = K := by
    funext k
    simp only [afterFirst,e,Fin.consEquiv_apply,Fin.cons_succ]
  simp_rw [ht]
  rw [sum_ite_eq' _ J, if_pos (mem_univ _)]
  rfl

theorem conditional (J : Picks (rest V)) (f : Finset (Site L) → ℝ)
    (E : Finset (Site L)) :
    (∑ K : Picks V, if afterFirst K = J then f (E ∪ selected K) else 0) /
      (∑ K : Picks V, if afterFirst K = J then (1:ℝ) else 0) =
    (∑ x ∈ V 0, f (insert x (E ∪ selected J))) / (V 0).card := by
  rw [sum_fiber J (fun K => f (E ∪ selected K)),sum_fiber J (fun _ => 1),
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,
    ← sum_coe_sort (V 0) (fun x => f (insert x (E ∪ selected J)))]
  refine congrArg (fun z : ℝ => z / (V 0).card) (sum_congr rfl fun x _ => ?_)
  rw [selected_cons,union_insert]

/-- For each fixed tail, average first over the site in the first block. -/
theorem average_succ (f : Finset (Site L) → ℝ) (E : Finset (Site L))
    (V : Fin (m+1) → Finset (Site L)) :
    average f E V =
      (∑ J : Picks (rest V), (∑ x ∈ V 0, f (insert x (E ∪ selected J))) / (V 0).card) /
        Fintype.card (Picks (rest V)) := by
  let e := Fin.consEquiv (fun k => ↥(V k))
  rw [average,← Equiv.sum_comp e,Fintype.sum_prod_type,sum_comm,← sum_div,div_div,
    card_picks,Fin.prod_univ_succ,card_picks,Nat.cast_mul]
  refine congrArg (fun z : ℝ => z / ((V 0).card * (↑(∏ k, (rest V k).card) : ℝ)))
    (sum_congr rfl fun J _ => ?_)
  rw [← sum_coe_sort (V 0) (fun x => f (insert x (E ∪ selected J)))]
  refine sum_congr rfl fun x _ => ?_
  change f (E ∪ selected (blk := V) (Fin.cons x J)) = _
  rw [selected_cons,union_insert]

/-- At any fixed tuple in the other blocks all of the first block
remains available. -/
theorem first_available (hV : V 0 ⊆ Y \ E)
    (hdis : ∀ k : Fin m, Disjoint (V 0) (V k.succ)) (J : Picks (rest V)) :
    V 0 ⊆ Y \ (E ∪ selected J) := by
  intro x hx
  obtain ⟨hy,he⟩ := mem_sdiff.mp (hV hx)
  refine mem_sdiff.mpr ⟨hy,fun h => ?_⟩
  rcases mem_union.mp h with h|h
  · exact he h
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  exact disjoint_left.mp (hdis k) hx (J k).property

/-- F(E) in the spin convention of S4, for the physical product SU(4)
gate law, the prescribed output basis and a fixed set of known sites B. -/
def F (σ : ℕ → Fin 4) (d : ℕ) (W : Site L → Gate Qubit)
    (B Y : Finset (Site L)) (i : Site L) (E : Finset (Site L)) : ℝ :=
  ∫ U, residualNorm (sumOut E (residualTable (measurement σ L d W U) B Y i))
    ∂productHaar (Index σ L d)

theorem integral_F (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (i : Site L) (E : Finset (Site L)) :
    Integrable (fun U => residualNorm (sumOut E
      (residualTable (measurement σ L d W U) B Y i))) (productHaar (Index σ L d)) ∧
    F σ d W B Y i E = meanResidual σ L d B (Y \ E) i := by
  have h := specialSpin_transfer hσ hL hd W
    (hBY.mono_right (show Y \ E ⊆ Y from sdiff_subset)) i
  have he (U : Index σ L d → SU4) :
      residualNorm (sumOut E (residualTable (measurement σ L d W U) B Y i)) =
        spinCost B (Y \ E) i (measurement σ L d W U) :=
    BlockDeletion.sumOut_eq_spin (bornProb_nonneg _) hBY E i
  unfold F
  simp_rw [he]
  exact h

/-- The finite product of site choices is independent of the gates.
The displayed expression averages the chosen-site norms at fixed gates. -/
theorem average_F (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (i : Site L)
    (E : Finset (Site L)) (V : Fin m → Finset (Site L)) :
    average (F σ d W B Y i) E V =
      ∫ U, (∑ J : Picks V, residualNorm (sumOut (E ∪ selected J)
        (residualTable (measurement σ L d W U) B Y i))) / Fintype.card (Picks V)
          ∂productHaar (Index σ L d) := by
  rw [integral_div,integral_finset_sum _ fun J _ =>
    (integral_F hσ hL hd W hBY i (E ∪ selected J)).1]
  rfl

/-- The first representative is averaged while the remaining choices
are fixed. This is the prior-loss inequality with the actual E'. -/
theorem fixed_tail (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hu : CompactRate M r η)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hV : V 0 ⊆ Y \ E) (hpos : 0 < (V 0).card) (hM : (V 0).card ≤ M)
    (hdis : ∀ k : Fin m, Disjoint (V 0) (V k.succ)) (J : Picks (rest V)) :
    let f := F σ d W B Y i
    let E' := E ∪ selected J
    (∑ x ∈ V 0, f (insert x E')) / (V 0).card ≤
      (1-η)*f E' + η/r*f (E' ∪ V 0) := by
  dsimp only
  simp_rw [fun S => (integral_F hσ hL hd W hBY i S).2]
  exact compact_prior_loss hu hσ hL hd hBY hi
    (first_available hV hdis J) hpos hM

/-- Average both branches over exactly the original product law on
blocks two through m+1. Both branches retain the same B and Y. -/
theorem average_step (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hu : CompactRate M r η)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hV : V 0 ⊆ Y \ E) (hpos : 0 < (V 0).card) (hM : (V 0).card ≤ M)
    (hdis : ∀ k : Fin m, Disjoint (V 0) (V k.succ)) :
    let f := F σ d W B Y i
    average f E V ≤
      (1-η)*average f E (rest V) + η/r*average f (E ∪ V 0) (rest V) := by
  intro f
  rw [average_succ]
  have h (J : Picks (rest V)) := fixed_tail hσ hL hd hu W hBY hi hV hpos hM hdis J
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun J _ => h J))
    (Nat.cast_nonneg (Fintype.card (Picks (rest V))))).trans_eq ?_
  dsimp only [average,f]
  simp_rw [union_right_comm E _ (V 0)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_div,mul_div_assoc,mul_div_assoc]

end
end Paper.RoutePrior
