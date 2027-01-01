import Paper.RoutePriorInduction
import Paper.NewBandDiscount
import Paper.NewBandGeometry
import Paper.NewSingleWhole
import Paper.ReviewBandchainGeometry
import Paper.GroupAssemblyMask

/-!
# Applying the whole-block estimate to both halves of the physical sweep

The estimate is stated once for an arbitrary partition and instantiated
on the literal tiling of S3. The subsets at the leaves of the comparison
tree are mapped injectively to separate, unread labels.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.RoutePrior Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {L N D d w m : ℕ} {G : Partition L N D} {σ : ℕ → Fin 4}
  {W : Site L → Gate Qubit} {i : Site L} {B E : Finset (Site L)} {lam q H η r : ℝ}

def Whole (G : Partition L N D) (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit)
    (i : Site L) (H lam q : ℝ) : Prop :=
  ∀ (B E : Finset (Site L)) (P : Labels), B ⊆ windowOf w i → P ⊆ grid N →
    (∀ v ∈ P, Disjoint (blockSites G v) (insert i (B ∪ (oldOf w i \ E)))) →
    (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) →
    F σ d W B (oldOf w i) i E ≤ H*(exp (-lam*w)+q^P.card)

theorem whole (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : Local.threshold ≤ d)
    (W : Site L → Gate Qubit) (i : Site L) (w : ℕ) :
    Whole (ReviewBandchain.grouped (L := L) (d := d) (by omega)
      (by have := Local.depth_large hd; omega)) σ d w W i
      (64 * (↑(L*L):ℝ)^2) (NewSingle.decay d) (exp (-NewSingle.beta d)) := by
  intro B E P hB hP hdis hrow
  simp only [blockSites, ReviewBandchain.grouped_block] at hdis
  rw [← exp_nat_mul,mul_comm (P.card:ℝ)]
  exact NewSingle.whole_bound hσ hL hd W hB hP hdis (.inl hrow)

theorem early_bound (h : Whole G σ d w W i H lam q) (hl : 16*D ≤ L)
    (ht : 2*(i.1.val+1) ≤ L) (hB : B ⊆ windowOf w i) (E : Finset (Site L)) :
    let R := Ico ((blockOf G i).1 + 1) N
    L ≤ 4*D*R.card ∧ F σ d W B (oldOf w i) i E ≤ H*(exp (-lam*w)+q^R.card) := by
  intro R
  let a : ℕ → Point := fun j => (j,0)
  have hi : Function.Injective a := fun _ _ he => congrArg Prod.fst he
  obtain ⟨hk,hdis⟩ := early G i hl ht
  refine ⟨hk,?_⟩
  rw [← card_image_of_injective R hi]
  apply h B E (R.image a) hB
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact grid_mem.mpr ⟨(mem_Ico.mp hj).2,Nat.zero_lt_of_lt (mem_Ico.mp hj).2⟩
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine (hdis j hj 0).mono_right (insert_subset_insert i ?_)
    exact union_subset (hB.trans (windowOf_subset_pastOf w i))
      (fun _ hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).1)
  · intro u hu v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact fun h₁ h₂ => h₁ (congrArg a h₂)

theorem selected_bound (h : Whole G σ d w W i H lam q) (hσ : Cyclic σ) (hL : 2 ≤ L)
    (hd : 4 ≤ d) (hB : B ⊆ windowOf w i) (hu : CompactRate (D^2) r η)
    (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1) (hH : 0 ≤ H) (hl : 0 < lam)
    (hm : m ≤ w) (hpay : η*(1/r-1) ≤ lam/2) (a : Fin m → Point)
    (ha : ∀ j, a j ∈ grid N) (hdiff : ∀ j k, j ≠ k → (a j).1 ≠ (a k).1)
    (hsub : ∀ j, blockSites G (a j) ⊆ oldOf w i) :
    average (F σ d W B (oldOf w i) i) ∅ (blocks G a) ≤
      H*(exp (-lam/2*w) + (1-η + η/r*q)^m) := by
  have hinj : Function.Injective a := by
    intro j k he
    by_contra hne
    exact hdiff j k hne (congrArg Prod.fst he)
  have hBY : Disjoint B (oldOf w i) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (hB hx)
  have hiy : i ∉ oldOf w i := fun hi => not_mem_pastOf i (mem_sdiff.mp hi).1
  refine discounted hσ hL hd W hBY hiy hu hr hη hη' (blocks G a)
    (fun j => by rw [sdiff_empty]; exact hsub j)
    (fun j => (blockSites_card_bounds G (ha j)).1)
    (fun j => (blockSites_card_bounds G (ha j)).2)
    (fun j k hjk => GroupAssembly.blocks_disjoint (hinj.ne hjk))
    hH hl hm hpay ?_
  intro I
  have hb := h B (∅ ∪ I.biUnion (blocks G a)) (I.image a) hB
  rw [card_image_of_injective _ hinj] at hb
  apply hb
  · intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ha j
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine disjoint_left.mpr fun x hx hc => ?_
    have hy := hsub j hx
    rcases mem_insert.mp hc with rfl | hc
    · exact hiy hy
    rcases mem_union.mp hc with h₁ | h₂
    · exact disjoint_left.mp hBY h₁ hy
    exact (mem_sdiff.mp h₂).2 (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hx⟩))
  · intro u hu v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact fun hjk => hdiff j k fun h' => hjk (congrArg a h')

end
end Paper.NewBand
