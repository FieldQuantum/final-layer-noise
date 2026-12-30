import Paper.SingleSiteConcrete

/-!
# Symmetrizing a block-deletion comparison

A single uniform average over a pair of disjoint sets and one fresh index
induces the three uniform averages in a deletion step. The argument works
for an arbitrary test function on pairs of subsets. In particular it does
not depend on the distribution of the gates.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset FinalLayer
open Paper.SingleSiteConcrete (symPairSet)
noncomputable section

theorem uniform_fibers {α β : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} {mult : ℕ}
    (hm : 0 < mult) (f : β → ℝ) (g : α → β)
    (hmap : ∀ i ∈ s, g i ∈ t)
    (hfib : ∀ q ∈ t, (s.filter fun i => g i = q).card = mult) :
    (∑ i : ↥s, (1 / (s.card : ℝ)) * f (g i.val)) =
      if t.card = 0 then 0 else (∑ q ∈ t, f q) / (t.card : ℝ) := by
  have hcard : s.card = t.card * mult := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
    calc
      _ = ∑ _q ∈ t, mult := sum_congr rfl fun q hq => by
        rw [← Finset.card_eq_sum_ones, hfib q hq]
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun i => f (g i)),
      ← Finset.sum_fiberwise_of_maps_to hmap]
  have hconst : ∀ q ∈ t, ∑ i ∈ s.filter (fun i => g i = q), f (g i) = (mult : ℝ) * f q := by
    intro q hq
    have heq : ∀ i ∈ s.filter (fun i => g i = q), f (g i) = f q :=
      fun i hi => by rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl heq, Finset.sum_const, hfib q hq, nsmul_eq_mul]
  rw [sum_congr rfl hconst, ← Finset.mul_sum, hcard, Nat.cast_mul]
  split
  · rename_i ht
    simp [ht]
  · have hm' : (mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [one_div, mul_inv, mul_assoc, ← mul_assoc (mult : ℝ)⁻¹,
      inv_mul_cancel₀ hm', one_mul, div_eq_inv_mul]

def symAverage {m : ℕ} (F : Finset (Fin m) → Finset (Fin m) → ℝ) (j s : ℕ) : ℝ :=
  let P := symPairSet m j s
  if P.card = 0 then 0 else (∑ p ∈ P, F p.1 p.2) / (P.card : ℝ)

theorem symAverage_singleData {M m : ℕ} (F : Finset (Fin m) → Finset (Fin m) → ℝ)
    (hstep : ∀ A C k, k ∉ A → k ∉ C →
      SingleData M (F (insert k A) C) (F A C) (F A (insert k C)))
    {j s : ℕ} (hjs : j+1+s ≤ m) :
    SingleData M (symAverage F (j+1) s) (symAverage F j s) (symAverage F j (s+1)) := by
  let Tri : Finset ((Finset (Fin m) × Finset (Fin m)) × Fin m) :=
    (symPairSet m j s ×ˢ (univ : Finset (Fin m))).filter fun t => t.2 ∉ t.1.1 ∧ t.2 ∉ t.1.2
  have hmix := SingleData.mix (fun _ : ↥Tri => (1 : ℝ) / (Tri.card : ℝ))
    (fun t => F (insert t.1.2 t.1.1.1) t.1.1.2)
    (fun t => F t.1.1.1 t.1.1.2)
    (fun t => F t.1.1.1 (insert t.1.2 t.1.1.2))
    (fun _ => by positivity)
    (fun t => hstep
      t.1.1.1 t.1.1.2 t.1.2 (mem_filter.mp t.2).2.1 (mem_filter.mp t.2).2.2)
  have hlhs : (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) *
      F (insert t.1.2 t.1.1.1) t.1.1.2) =
      symAverage F (j + 1) s := by
    exact uniform_fibers (s := Tri) (t := symPairSet m (j+1) s)
      (mult := j+1) (by omega) (fun q => F q.1 q.2)
      (fun t => (insert t.2 t.1.1, t.1.2))
      (fun t ht => by
        have ht' := mem_filter.mp ht
        have hp' := mem_filter.mp (mem_product.mp ht'.1).1
        have hA : t.1.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
        have hC : t.1.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_not_mem ht'.2.1, hA]⟩,
          mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩,
          Finset.disjoint_insert_left.mpr ⟨ht'.2.2, hp'.2⟩⟩)
      (fun q hq => by
        have hq' := mem_filter.mp hq
        have hA' : q.1.card = j + 1 := (mem_powersetCard.mp (mem_product.mp hq'.1).1).2
        have hC : q.2.card = s := (mem_powersetCard.mp (mem_product.mp hq'.1).2).2
        have hdisj : Disjoint q.1 q.2 := hq'.2
        have hbij : (Tri.filter fun t => (insert t.2 t.1.1, t.1.2) = q).card = q.1.card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht; have h1 := congrArg Prod.fst (mem_filter.mp ht).2; rw [← h1]; exact mem_insert_self _ _
          · intro t₁ ht₁ t₂ ht₂ hk
            dsimp only at hk
            have h1 := mem_filter.mp ht₁; have h2 := mem_filter.mp ht₂
            have h1T := mem_filter.mp h1.1; have h2T := mem_filter.mp h2.1
            have hC_eq : t₁.1.2 = t₂.1.2 := (congrArg Prod.snd h1.2).trans (congrArg Prod.snd h2.2).symm
            have hA_ins : insert t₁.2 t₁.1.1 = insert t₂.2 t₂.1.1 := (congrArg Prod.fst h1.2).trans (congrArg Prod.fst h2.2).symm
            have hA_eq : t₁.1.1 = t₂.1.1 := by rw [← erase_insert h1T.2.1, hA_ins, hk, erase_insert h2T.2.1]
            exact Prod.ext (Prod.ext hA_eq hC_eq) hk
          · intro k hk
            refine ⟨((q.1.erase k, q.2), k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hk, hA']; omega⟩,
                mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩,
              Disjoint.mono_left (erase_subset _ _) hdisj⟩, mem_univ k⟩,
              not_mem_erase k q.1, Finset.disjoint_left.mp hdisj hk⟩, Prod.ext (insert_erase hk) rfl⟩, rfl⟩
        rw [hbij, hA'])
  have hmid : (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) *
      F t.1.1.1 t.1.1.2) =
      symAverage F j s := by
    exact uniform_fibers (s := Tri) (t := symPairSet m j s)
      (mult := m-j-s) (by omega) (fun q => F q.1 q.2) Prod.fst
      (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)
      (fun p hp => by
        have hp' := mem_filter.mp hp
        have hA : p.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
        have hC : p.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
        have hdisj : Disjoint p.1 p.2 := hp'.2
        have hbij : (Tri.filter fun t => t.1 = p).card = (univ \ (p.1 ∪ p.2)).card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht
            have h1 := mem_filter.mp ht; have h2 := mem_filter.mp h1.1; rw [h1.2] at h2
            exact mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim h2.2.1 h2.2.2⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            exact Prod.ext ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm) heq
          · intro k hk
            have hkn := (mem_sdiff.mp hk).2
            refine ⟨(p, k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_univ k⟩,
              fun h => hkn (mem_union_left _ h), fun h => hkn (mem_union_right _ h)⟩, rfl⟩, rfl⟩
        rw [hbij, card_sdiff (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdisj,
            hA, hC]; omega)
  have hrhs : (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) *
      F t.1.1.1 (insert t.1.2 t.1.1.2)) =
      symAverage F j (s + 1) := by
    exact uniform_fibers (s := Tri) (t := symPairSet m j (s+1))
      (mult := s+1) (by omega) (fun q => F q.1 q.2)
      (fun t => (t.1.1, insert t.2 t.1.2))
      (fun t ht => by
        have ht' := mem_filter.mp ht
        have hp' := mem_filter.mp (mem_product.mp ht'.1).1
        have hA : t.1.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
        have hC : t.1.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
          mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_not_mem ht'.2.2, hC]⟩⟩,
          Finset.disjoint_insert_right.mpr ⟨ht'.2.1, hp'.2⟩⟩)
      (fun q hq => by
        have hq' := mem_filter.mp hq
        have hA : q.1.card = j := (mem_powersetCard.mp (mem_product.mp hq'.1).1).2
        have hC' : q.2.card = s + 1 := (mem_powersetCard.mp (mem_product.mp hq'.1).2).2
        have hdisj : Disjoint q.1 q.2 := hq'.2
        have hbij : (Tri.filter fun t => (t.1.1, insert t.2 t.1.2) = q).card = q.2.card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht; have h2 := congrArg Prod.snd (mem_filter.mp ht).2; rw [← h2]; exact mem_insert_self _ _
          · intro t₁ ht₁ t₂ ht₂ hk
            dsimp only at hk
            have h1 := mem_filter.mp ht₁; have h2 := mem_filter.mp ht₂
            have h1T := mem_filter.mp h1.1; have h2T := mem_filter.mp h2.1
            have hA_eq : t₁.1.1 = t₂.1.1 := (congrArg Prod.fst h1.2).trans (congrArg Prod.fst h2.2).symm
            have hC_ins : insert t₁.2 t₁.1.2 = insert t₂.2 t₂.1.2 := (congrArg Prod.snd h1.2).trans (congrArg Prod.snd h2.2).symm
            have hC_eq : t₁.1.2 = t₂.1.2 := by rw [← erase_insert h1T.2.2, hC_ins, hk, erase_insert h2T.2.2]
            exact Prod.ext (Prod.ext hA_eq hC_eq) hk
          · intro k hk
            refine ⟨((q.1, q.2.erase k), k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
                mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hk, hC']; omega⟩⟩,
              Disjoint.mono_right (erase_subset _ _) hdisj⟩, mem_univ k⟩,
              Finset.disjoint_right.mp hdisj hk, not_mem_erase k q.2⟩, Prod.ext rfl (insert_erase hk)⟩, rfl⟩
        rw [hbij, hC'])
  rwa [hlhs, hmid, hrhs] at hmix

end
end Paper.CycleCircuit
