import Paper.BandFlags

/-!
# Restriction of uniform representatives and Bernoulli averaging

At a fixed exterior mask, condition only on the loss flags of representatives.
The representative of the first flagged block in a successful row is still
uniform, even when block sizes differ. Unused choices factor out of the
finite sum. The conclusion applies with any cap on the number of past rows
and any exterior-dependent conditioning set.
-/

set_option autoImplicit false

namespace Paper.MaskAverage

open Finset FinalLayer Paper.Circuit Paper.SingleSiteConcrete Paper.BandFlags

noncomputable section

/-- The uniform product on a finite dependent family pushes forward to the
uniform product on any injectively selected coordinates. -/
theorem restrict_uniform {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : ι → Type) [∀ i, Fintype (A i)]
    (hne : ∀ i, Nonempty (A i)) (e : κ → ι) (he : Function.Injective e)
    (F : (∀ k, A (e k)) → ℝ) :
    (∑ r : ∀ i, A i, F fun k => r (e k)) / Fintype.card (∀ i, A i) =
      (∑ s : ∀ k, A (e k), F s) / Fintype.card (∀ k, A (e k)) := by
  classical
  let Rest := ∀ i : {i : ι // i ∉ Set.range e}, A i.val
  let split : (∀ i, A i) ≃ (∀ k, A (e k)) × Rest :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) A).trans
      (Equiv.prodCongr
        (Equiv.piCongrLeft (fun i : Set.range e => A i.val) (Equiv.ofInjective e he)).symm
        (Equiv.refl Rest))
  have hsum : (∑ r : ∀ i, A i, F fun k => r (e k)) =
      ∑ p : (∀ k, A (e k)) × Rest, F p.1 :=
    Equiv.sum_comp split (fun p => F p.1)
  have hRest : (Fintype.card Rest : ℝ) ≠ 0 := by
    have h : Nonempty Rest := ⟨fun i => Classical.choice (hne i.val)⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hsum, Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm (Fintype.card Rest : ℝ), mul_div_mul_right _ _ hRest]

variable {L d m b N : ℕ}

/-- One choice in each block, with no restriction to the actual lost sites. -/
abbrev Representatives {ι : Type} (blk : ι → Finset (Site L)) :=
  ∀ p, ↥(blk p)

/-- The set of sites picked by the selected indices. -/
def selected {ι : Type} {blk : ι → Finset (Site L)} (pick : Fin m → ι)
    (r : Representatives blk) : Finset (Site L) :=
  univ.image fun j : ↥(univ : Finset (Fin m)) => (r (pick j.val)).val

/-- At a fixed pattern, the full representative average is exactly the
single-loss endpoint of the symmetric block iteration on the selected blocks. -/
theorem selected_mean {ι : Type} [Fintype ι] [DecidableEq ι]
    (B Y : Finset (Site L)) (i : Site L) (blk : ι → Finset (Site L))
    (hpos : ∀ p, 0 < (blk p).card) (pick : Fin m → ι) (hinj : Function.Injective pick) :
    (∑ r : Representatives blk,
      (1 / Fintype.card (Representatives blk) : ℝ) *
        meanResidual L d B (Y \ selected pick r) i) =
      symBlockErr L d B Y i (fun j => blk (pick j)) m 0 := by
  let J := (univ : Finset (Fin m))
  let e : ↥J → ι := fun j => pick j.val
  have he : Function.Injective e := hinj.comp Subtype.val_injective
  let A := fun p => ↥(blk p)
  have hne : ∀ p, Nonempty (A p) := fun p => (card_pos.mp (hpos p)).to_subtype
  let F := fun s : ∀ j, A (e j) =>
    meanResidual L d B (Y \ (univ.image fun j : ↥J => (s j).val)) i
  have hc : (Fintype.card (∀ j, A (e j)) : ℝ) = ∏ j : Fin m, ((blk (pick j)).card : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [A, Fintype.card_coe]
    exact prod_coe_sort J (fun j => ((blk (pick j)).card : ℝ))
  rw [← mul_sum, one_div, inv_mul_eq_div, symBlockErr_full_single]
  refine (restrict_uniform A hne e he F).trans ?_
  rw [hc]
  simp only [blockConfigErr, biUnion_empty, empty_union]
  rfl

/-- The first flagged block in each of the first successful rows contributes
an actual erased representative, even if several flags in that row are set. -/
theorem selected_subset {blk : Fin b × Fin N → Finset (Site L)}
    (cap : ℕ) (S : Finset (Site L)) (r : Representatives blk) :
    selected (chosenBlocks cap (flags (fun p => (r p).val) S)) r ⊆ S := by
  intro v hv
  obtain ⟨j, _, rfl⟩ := mem_image.mp hv
  exact of_decide_eq_true (chosenBlocks_pat_true cap (flags (fun p => (r p).val) S) j.val)

/-- Average the actual mask while retaining the exterior-dependent conditioning
set. The comparison on the selected blocks need only hold separately for
each pattern. No positive probability of a particular pattern is required. -/
theorem trials_of_selected {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (cap : ℕ) (Y : Finset (Site L)) (B : Finset (Site L) → Finset (Site L)) (i : Site L)
    (blk : Fin b × Fin N → Finset (Site L))
    (hsub : ∀ p, blk p ⊆ Y)
    (hpw : ∀ p q, p ≠ q → Disjoint (blk p) (blk q))
    (hpos : ∀ p, 0 < (blk p).card)
    (err : Finset (Site L) → ℝ) (x : ℕ → ℝ)
    (hpoint : ∀ R ⊆ univ \ Y, ∀ S ⊆ Y,
      err (R ∪ S) ≤ meanResidual L d (B R) (Y \ S) i)
    (havg : ∀ R ⊆ univ \ Y, ∀ pat : Fin b × Fin N → Bool,
      symBlockErr L d (B R) Y i (fun j => blk (chosenBlocks cap pat j))
        (min (succRows pat).card cap) 0 ≤ x (succRows pat).card) :
    (∑ S : Finset (Site L), maskWeight γ S * err S) ≤
      trials (1 - (1 - γ)^N) b x := by
  let A := Representatives blk
  let μ := fun _ : A => (1 / Fintype.card A : ℝ)
  let rep := fun r : A => fun p => (r p).val
  let bound := fun (R : Finset (Site L)) (r : A) (pat : Fin b × Fin N → Bool) =>
    meanResidual L d (B R) (Y \ selected (chosenBlocks cap pat) r) i
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by
    have h : Nonempty A := ⟨fun p => Classical.choice (card_pos.mp (hpos p)).to_subtype⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hn : ∑ r, μ r = 1 := by
    unfold μ
    rw [sum_const, card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard]
  have hinj : ∀ r, Function.Injective (rep r) := by
    intro r p q h
    by_contra hne
    refine disjoint_left.mp (hpw p q hne) (r p).property ?_
    change (r p).val = (r q).val at h
    rw [h]
    exact (r q).property
  refine maskWeight_le_trials_of_flags hγ0 hγ1 Y μ (fun _ => by unfold μ; positivity) hn
    rep (fun r p => hsub p (r p).property) hinj err bound x ?_ ?_
  · intro R hR S hS r
    exact (hpoint R hR S hS).trans (meanResidual_mono_del (B R) Y i (selected_subset cap S r))
  · intro R hR pat
    have hi : Function.Injective (chosenBlocks cap pat) := by
      intro j k he
      by_contra hne
      exact chosenBlocks_distinct_rows cap pat hne (congrArg Prod.fst he)
    exact (selected_mean (B R) Y i blk hpos (chosenBlocks cap pat) hi).trans_le (havg R hR pat)

end

end Paper.MaskAverage
