import Paper.CycleCircuitSingle
import Paper.CycleCircuitSymmetry

/-!
# Symmetric mixtures of physical deletion events

For a fixed matching schedule, each step uses the single-site theorem on
the as-yet untouched block, conditional on all the earlier representatives.
The symmetric recurrence averages over every allowed choice of those blocks.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset FinalLayer Paper.Circuit Paper.DepthGeometry
open Paper.SingleSiteConcrete (symPairSet)
noncomputable section

/-- Given `m` disjoint nonempty blocks `blk : Fin m → Finset (Site L)` inside `Y`,
the expected residual norm when each block in `I_single` has 1 uniform random site deleted
and each block in `I_full` is fully deleted. -/
def blockConfigErr (σ : ℕ → Fin 4) (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) (I_single I_full : Finset (Fin m)) : ℝ :=
  let RepS := ∀ a : ↥I_single, ↥(blk a.1)
  (∑ rep : RepS,
    meanResidual σ L d B
      (Y \ ((I_full.biUnion blk) ∪ (univ.image fun a : ↥I_single => (rep a).1))) i0) /
    (∏ a ∈ I_single, (blk a).card : ℝ)

def symBlockErr (σ : ℕ → Fin 4) (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) (j s : ℕ) : ℝ :=
  let P := symPairSet m j s
  if P.card = 0 then 0 else
  (∑ p ∈ P, blockConfigErr σ L d B Y i0 blk p.1 p.2) / (P.card : ℝ)

/-- Inserting a fresh block `k ∉ I_single ∪ I_full` into `I_single` vs keeping it vs inserting it
into `I_full` satisfies `SingleData M`. -/
theorem blockConfigErr_singleData {σ : ℕ → Fin 4} {L d M m : ℕ}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (B Y : Finset (Site L)) {i0 : Site L} (blk : Fin m → Finset (Site L))
    (hY_disj : Disjoint Y B) (hi_notY : i0 ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (blk k₁) (blk k₂))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (I_single I_full : Finset (Fin m)) (k : Fin m)
    (hkS : k ∉ I_single) (hkF : k ∉ I_full) :
    SingleData M
      (blockConfigErr σ L d B Y i0 blk (insert k I_single) I_full)
      (blockConfigErr σ L d B Y i0 blk I_single I_full)
      (blockConfigErr σ L d B Y i0 blk I_single (insert k I_full)) := by
  let RepS := ∀ a : ↥I_single, ↥(blk a.1)
  let N : ℝ := (∏ a ∈ I_single, (blk a).card : ℝ)
  have hN_pos : 0 < N := by
    unfold N; exact_mod_cast Finset.prod_pos fun a _ => hpos a
  let E_rest : RepS → Finset (Site L) := fun rep =>
    (I_full.biUnion blk) ∪ (univ.image fun a : ↥I_single => (rep a).1)
  let Yext : RepS → Finset (Site L) := fun rep => (Y \ E_rest rep) \ blk k
  -- For each fixed `rep : RepS`, apply `concrete_block_singleData` on block `blk k`.
  have hrep_sd : ∀ rep : RepS,
      SingleData M
        ((∑ v ∈ blk k, meanResidual σ L d B (Yext rep ∪ (blk k).erase v) i0) / ((blk k).card : ℝ))
        (meanResidual σ L d B (Yext rep ∪ blk k) i0)
        (meanResidual σ L d B (Yext rep) i0) := fun rep =>
    concrete_block_singleData hσ hL hd B (Yext rep) (blk k)
      (Disjoint.mono_left (hsub k) hY_disj)
      disjoint_sdiff_self_right
      (fun h => hi_notY (hsub k h))
      (hpos k) (hM k)
  -- Mix over `rep : RepS` with uniform weight `1 / N`.
  have hmix := SingleData.mix (K := RepS) (fun _ : RepS => (1 : ℝ) / N)
    (fun rep => (∑ v ∈ blk k, meanResidual σ L d B (Yext rep ∪ (blk k).erase v) i0) / ((blk k).card : ℝ))
    (fun rep => meanResidual σ L d B (Yext rep ∪ blk k) i0)
    (fun rep => meanResidual σ L d B (Yext rep) i0)
    (fun _ => div_nonneg zero_le_one hN_pos.le) hrep_sd
  -- Show the three set expressions simplify identically to `blockConfigErr`.
  have hdisj_k : ∀ rep : RepS, Disjoint (blk k) (E_rest rep) := by
    intro rep
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_biUnion_right]
      intro j hj; exact hpw k j (fun he => hkF (he ▸ hj))
    · rw [Finset.disjoint_right]
      intro v hv
      rcases mem_image.mp hv with ⟨a, _, rfl⟩
      exact Finset.disjoint_right.mp (hpw k a.1 (fun he => hkS (he ▸ a.2))) (rep a).2
  have hset_keep : ∀ rep : RepS, Yext rep ∪ blk k = Y \ E_rest rep := by
    intro rep
    ext v; simp only [Yext, mem_union, mem_sdiff]
    constructor
    · rintro (⟨⟨hvY, hvE⟩, _⟩ | hvk)
      · exact ⟨hvY, hvE⟩
      · exact ⟨hsub k hvk, Finset.disjoint_left.mp (hdisj_k rep) hvk⟩
    · rintro ⟨hvY, hvE⟩
      by_cases hvk : v ∈ blk k
      · exact Or.inr hvk
      · exact Or.inl ⟨⟨hvY, hvE⟩, hvk⟩
  have hset_del : ∀ rep : RepS,
      Yext rep = Y \ (((insert k I_full).biUnion blk) ∪ (univ.image fun a : ↥I_single => (rep a).1)) := by
    intro rep
    rw [Finset.biUnion_insert]
    ext v; simp only [Yext, E_rest, mem_sdiff, mem_union]
    tauto
  have hset_one : ∀ (rep : RepS) (v : Site L) (hv : v ∈ blk k),
      Yext rep ∪ (blk k).erase v = Y \ (E_rest rep ∪ {v}) := by
    intro rep v hv
    ext u; simp only [Yext, mem_union, mem_sdiff, mem_erase, mem_singleton]
    constructor
    · rintro (⟨⟨huY, huE⟩, huK⟩ | ⟨hne, huK⟩)
      · exact ⟨huY, fun h => h.elim huE (fun he => huK (he ▸ hv))⟩
      · exact ⟨hsub k huK, fun h => h.elim (Finset.disjoint_left.mp (hdisj_k rep) huK) hne⟩
    · rintro ⟨huY, huNot⟩
      by_cases huK : u ∈ blk k
      · exact Or.inr ⟨fun he => huNot (Or.inr he), huK⟩
      · exact Or.inl ⟨⟨huY, fun h => huNot (Or.inl h)⟩, huK⟩
  -- Identify the 3 mixed sums with `blockConfigErr`
  have hmid : (∑ rep : RepS, (1 / N) * meanResidual σ L d B (Yext rep ∪ blk k) i0) =
      blockConfigErr σ L d B Y i0 blk I_single I_full := by
    simp_rw [hset_keep, ← Finset.mul_sum, one_div, ← div_eq_inv_mul]; rfl
  have hrhs : (∑ rep : RepS, (1 / N) * meanResidual σ L d B (Yext rep) i0) =
      blockConfigErr σ L d B Y i0 blk I_single (insert k I_full) := by
    simp_rw [hset_del, ← Finset.mul_sum, one_div, ← div_eq_inv_mul]; rfl
  have hlhs : (∑ rep : RepS, (1 / N) *
      ((∑ v ∈ blk k, meanResidual σ L d B (Yext rep ∪ (blk k).erase v) i0) / ((blk k).card : ℝ))) =
      blockConfigErr σ L d B Y i0 blk (insert k I_single) I_full := by
    let RepIns := ∀ a : ↥(insert k I_single), ↥(blk a.1)
    let repEqv : (RepS × ↥(blk k)) ≃ RepIns :=
      { toFun := fun p a =>
          if h : a.1 = k then ⟨p.2.1, by rw [h]; exact p.2.2⟩
          else p.1 ⟨a.1, (mem_insert.mp a.2).resolve_left h⟩
        invFun := fun r =>
          (fun a => r ⟨a.1, mem_insert_of_mem a.2⟩, r ⟨k, mem_insert_self k I_single⟩)
        left_inv := fun ⟨rep, vk⟩ => by
          apply Prod.ext
          · funext a
            have hne : a.1 ≠ k := fun he => hkS (he ▸ a.2)
            simp [hne]
          · simp
        right_inv := fun r => by
          funext a
          by_cases h : a.1 = k
          · have ha : a = ⟨k, mem_insert_self k I_single⟩ := Subtype.ext h
            subst ha; simp
          · simp [h] }
    unfold blockConfigErr; dsimp only
    rw [Finset.prod_insert hkS, ← Equiv.sum_comp repEqv, Fintype.sum_prod_type]
    have hsum_eq : ∀ rep : RepS,
        (∑ v ∈ blk k, meanResidual σ L d B (Yext rep ∪ (blk k).erase v) i0) =
        ∑ vk : ↥(blk k), meanResidual σ L d B
          (Y \ ((I_full.biUnion blk) ∪ (univ.image fun a : ↥(insert k I_single) => (repEqv (rep, vk) a).1))) i0 := by
      intro rep
      rw [← Finset.sum_coe_sort (blk k)]
      apply sum_congr rfl; intro vk _
      rw [hset_one rep vk.1 vk.2]
      congr 2
      ext u
      simp only [E_rest, mem_union, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ((hF | ⟨a, rfl⟩) | rfl)
        · exact Or.inl hF
        · right; refine ⟨⟨a.1, mem_insert_of_mem a.2⟩, ?_⟩
          have hne : a.1 ≠ k := fun he => hkS (he ▸ a.2)
          simp [repEqv, hne]
        · right; refine ⟨⟨k, mem_insert_self k I_single⟩, ?_⟩
          simp [repEqv]
      · rintro (hF | ⟨a, rfl⟩)
        · exact Or.inl (Or.inl hF)
        · by_cases ha : a.1 = k
          · right; simp [repEqv, ha]
          · left; right; refine ⟨⟨a.1, (mem_insert.mp a.2).resolve_left ha⟩, ?_⟩
            simp [repEqv, ha]
    simp_rw [hsum_eq, one_div, ← div_eq_inv_mul, div_div, ← Finset.sum_div]
    rfl
  rwa [hlhs, hmid, hrhs] at hmix

/-- Double-counting symmetrization: `symBlockErr` satisfies `SingleData M` for ALL `j + 1 + s ≤ m`. -/
theorem symBlockErr_singleData {σ : ℕ → Fin 4} {L d M m : ℕ}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (B Y : Finset (Site L)) {i0 : Site L} (blk : Fin m → Finset (Site L))
    (hY_disj : Disjoint Y B) (hi_notY : i0 ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (blk k₁) (blk k₂))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    {j s : ℕ} (hjs : j + 1 + s ≤ m) :
    SingleData M
      (symBlockErr σ L d B Y i0 blk (j + 1) s)
      (symBlockErr σ L d B Y i0 blk j s)
      (symBlockErr σ L d B Y i0 blk j (s + 1)) := by
  exact symAverage_singleData (blockConfigErr σ L d B Y i0 blk)
    (blockConfigErr_singleData hσ hL hd B Y blk hY_disj hi_notY hsub hpw hpos hM) hjs

/-- Endpoint `symBlockErr ... m 0` equals `blockConfigErr ... univ ∅` (1 uniform random site per block). -/
theorem symBlockErr_full_single (σ : ℕ → Fin 4) (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) :
    symBlockErr σ L d B Y i0 blk m 0 = blockConfigErr σ L d B Y i0 blk univ ∅ := by
  have hsing : symPairSet m m 0 = {(univ, ∅)} := by
    ext ⟨A, C⟩
    simp only [symPairSet, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
      mem_singleton, Prod.mk.injEq, card_eq_zero]
    constructor
    · rintro ⟨⟨hA, rfl⟩, _⟩
      exact ⟨Finset.eq_univ_of_card A (by simpa using hA), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨by simp, rfl⟩, disjoint_empty_right _⟩
  unfold symBlockErr; dsimp only
  rw [hsing, card_singleton, if_neg one_ne_zero, sum_singleton, Nat.cast_one, div_one]

/-- Base `symBlockErr ... 0 s` equals the uniform average over `I_full` of size `s` (no single-site deletions). -/
theorem symBlockErr_zero_single (σ : ℕ → Fin 4) (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) {s : ℕ} (hs : s ≤ m) :
    symBlockErr σ L d B Y i0 blk 0 s =
    (∑ C ∈ (univ : Finset (Fin m)).powersetCard s,
      meanResidual σ L d B (Y \ C.biUnion blk) i0) / ((Nat.choose m s : ℕ) : ℝ) := by
  have hP : symPairSet m 0 s = (univ.powersetCard s).image fun C => (∅, C) := by
    ext ⟨A, C⟩
    simp only [symPairSet, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
      card_eq_zero, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hC⟩, _⟩; exact ⟨C, hC, rfl, rfl⟩
    · rintro ⟨C', hC', rfl, rfl⟩; exact ⟨⟨rfl, hC'⟩, disjoint_empty_left _⟩
  have hcard : (symPairSet m 0 s).card = Nat.choose m s := by
    rw [hP, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_powersetCard,
        card_univ, Fintype.card_fin]
  have hpos : 0 < Nat.choose m s := Nat.choose_pos hs
  unfold symBlockErr; dsimp only
  rw [hcard, if_neg hpos.ne', hP, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  congr 1
  apply sum_congr rfl; intro C _
  unfold blockConfigErr; dsimp only
  have huniq : (univ : Finset (∀ a : ↥(∅ : Finset (Fin m)), ↥(blk a.1))) =
      {fun a => absurd a.2 (not_mem_empty _)} := by
    ext f; simp only [mem_univ, mem_singleton, true_iff]
    funext a; exact absurd a.2 (not_mem_empty _)
  rw [huniq, sum_singleton, prod_empty, div_one]
  have hemp : (univ.image fun a : ↥(∅ : Finset (Fin m)) => (absurd a.2 (not_mem_empty _) : ↥(blk a.1)).1) = ∅ := by
    ext v; simp
  rw [hemp, union_empty]

end
end Paper.CycleCircuit
