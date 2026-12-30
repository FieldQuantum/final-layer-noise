import Paper.RouteSwapTensorMass
import Paper.ShellCutSupremum

/-!
# Exact agreement of the retained masses in both register orderings

The support selector for a shell record factors across the rectangles.
Consequently a joint retained label is precisely a tuple of retained labels.
The same change of variables applies to the idle patterns.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.ShellCut
open Paper.DepthGeometry Paper.ReviewSlide.Words
open scoped Classical
noncomputable section

variable {r : ℕ}

section Product
variable {V : Type} [Fintype V] [DecidableEq V] (tag : V → Fin r)
  (b : Word V → ℝ) (c : ∀ i, Part tag i → ℝ)

theorem retained_iff (hb : ∀ q, b (joinWord tag q) = ∏ i, c i (q i))
    (hc : ∀ i p, 0 ≤ c i p) (H : ∀ i, Piece tag i) :
    assemble tag H ∈ retainedLabels b ↔ H ∈ goodChoices (retained tag c) := by
  simp only [mem_retainedLabels,goodChoices,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,hs⟩
    rw [← join_split tag q,hb] at hq
    refine fun i => (mem_retained tag c i _).mpr
      ⟨splitWord tag q i,lt_of_le_of_ne (hc _ _) ?_,?_⟩
    · intro hz
      exact hq.ne' (prod_eq_zero (mem_univ i) hz.symm)
    · rw [Paper.ReviewSlide.Words.support]
      have h : (sectionOf tag (wordSupport q) i).val ⊆
          (sectionOf tag (assemble tag H) i).val := filter_subset_filter _ hs
      rwa [section_assemble] at h
  intro h
  have hx (i : Fin r) := (mem_retained tag c i _).mp (h i)
  choose q hq hs using hx
  refine ⟨joinWord tag q,by rw [hb]; exact prod_pos fun i _ => hq i,?_⟩
  rw [← assemble_sections tag (wordSupport (joinWord tag q))]
  refine biUnion_mono fun i _ => ?_
  rw [← Paper.ReviewSlide.Words.support,split_join]
  exact hs i

theorem factor_retained (hb : ∀ q, b (joinWord tag q) = ∏ i, c i (q i))
    (hc : ∀ i p, 0 ≤ c i p) (U : Finset V) (e : ℕ → V × V)
    (t : ℕ) (inside : ∀ k < t, tag (e k).1 = tag (e k).2) :
    (∑ H ∈ retainedLabels b, swapFlow U e t H) =
      ∏ i, ∑ S ∈ retained tag c i, localWeight tag U e t i S := by
  rw [← choices_product]
  have he : goodChoices (retained tag c) =
      univ.filter (fun H => H ∈ goodChoices (retained tag c)) := by ext; simp
  rw [he,sum_filter]
  have hr : retainedLabels b = univ.filter (fun H => H ∈ retainedLabels b) := by ext; simp
  rw [hr,sum_filter]
  symm
  refine Fintype.sum_equiv (splitEquiv tag).symm _ _ fun H => ?_
  change _ = if assemble tag H ∈ retainedLabels b then swapFlow U e t (assemble tag H) else 0
  simp only [interleaved tag U e t inside,section_assemble,retained_iff tag b c hb hc]

end Product

variable {L d ℓ : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop) (h : Nonempty (F.cut σ hw).Wire)

theorem retained_product (a : (F.cut σ hw).Pattern M) :
    (∑ H ∈ retainedLabels ((F.cut σ hw).inputCoeff M (F.Accept allow) h a),
      swapFlow (F.cut σ hw).relaxedSites ((F.cut σ hw).edge h)
        (F.cut σ hw).activeList.length H) =
    ∏ i, cost F σ hw M allow h i (sectionOf (idleTag F σ hw M) a i) := by
  simp_rw [cost_eq]
  exact factor_retained _ _ _ (input_product F σ hw M allow a h)
    (fun i p => (coeff_bounds _ _ _ _ (boxSeed_bounds F σ hw M allow a) _ i p).1)
    _ _ _ (F.edge_inside σ hw h)

theorem sum_patterns :
    (∑ a : (F.cut σ hw).Pattern M, ∏ i, cost F σ hw M allow h i
      (sectionOf (idleTag F σ hw M) a i)) =
      ∏ i, ∑ D, cost F σ hw M allow h i D := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (splitEquiv (idleTag F σ hw M)) _ _ fun _ => rfl

/-- No slack is introduced by changing the common retained mass into the
product of the sums over each rectangle's own idle and swap labels. -/
theorem cutMass_eq :
    (F.cut σ hw).cutMass M (F.Accept allow) h = ∏ i, ∑ D, cost F σ hw M allow h i D := by
  rw [← sum_patterns]
  exact sum_congr rfl fun a _ => retained_product F σ hw M allow h a

end
end Paper.RouteSwapTensor
