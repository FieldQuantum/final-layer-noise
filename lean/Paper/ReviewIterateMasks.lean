import Paper.ReviewIterateRow
import Paper.EmpiricalWindow

/-!
# SM S10. Uniform masks and intact-window protocols

A Bernoulli mask conditioned on its cardinality is a uniform subset.
The 24 by 8 experiment is represented inside a square index set by
omitting the padded columns. The 20 old rows consist of exactly forty
two-by-two tiles, all disjoint from the conditioning windows.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Masks

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem size_weight (k : ℕ) (γ : ℝ) (f : Finset V → ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard k, maskWeight γ S * f S) =
      (γ^k * (1-γ)^(Fintype.card V-k)) *
      ∑ S ∈ (univ : Finset V).powersetCard k, f S := by
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [maskWeight,card_sdiff (subset_univ _),card_univ,(mem_powersetCard.mp hS).2]

theorem size_mass (k : ℕ) (γ : ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard k, maskWeight γ S) =
      γ^k * (1-γ)^(Fintype.card V-k) * (Fintype.card V).choose k := by
  simpa only [mul_one,sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
    using size_weight (V:=V) k γ (fun _ => 1)

/-- Conditioning is used only on sizes with positive mass. The formula
for the unconditioned contribution above also covers the endpoints. -/
theorem uniform {k : ℕ} {γ : ℝ}
    (h : 0 < ∑ S ∈ (univ : Finset V).powersetCard k, maskWeight γ S) (f : Finset V → ℝ) :
    (∑ S ∈ (univ : Finset V).powersetCard k, maskWeight γ S * f S) /
      (∑ S ∈ (univ : Finset V).powersetCard k, maskWeight γ S) =
    (∑ S ∈ (univ : Finset V).powersetCard k, f S) / (Fintype.card V).choose k := by
  rw [size_mass] at h
  rw [size_mass,size_weight]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul h.ne')

abbrev Target := Fin 8
abbrev Tile := Fin 10 × Fin 4
abbrev Place := Fin 2 × Fin 2

def target (j : Target) : Site 24 := (23,⟨j.val,by omega⟩)

def rectangle : Finset (Site 24) := univ.filter fun i => i.2.val < 8

def old : Finset (Site 24) := rectangle.filter fun i => i.1.val < 20

theorem older (j : Target) : retainedOld rectangle 3 (target j) = old := by
  ext ⟨y,k⟩
  simp only [retainedOld,rectangle,old,target,oldOf,windowOf,mem_inter,mem_sdiff,
    mem_filter,mem_univ,true_and,Row.past_iff]
  change (_ ∧ _ ∧ ¬ (_ ∧ 23 ≤ y.val + 3)) ↔ _
  omega

theorem intact (j : Target) (E : Finset (Site 24)) (h : E ⊆ old) :
    target j ∈ rectangle \ E ∧
    retainedOld (rectangle \ E) 3 (target j) = old \ E ∧
    retainedWindow (rectangle \ E) 3 (target j) = retainedWindow rectangle 3 (target j) := by
  refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,j.isLt⟩,fun he => ?_⟩,?_,?_⟩
  · exact (by decide : ¬(23:ℕ) < 20) (mem_filter.mp (h he)).2
  · rw [← older j]
    ext v
    simp only [retainedOld,mem_inter,mem_sdiff]
    tauto
  · ext v
    simp only [retainedWindow,mem_inter,mem_sdiff]
    refine ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun he => ?_⟩,e.2⟩⟩
    have hr := h he
    rw [← older j] at hr
    exact (mem_sdiff.mp (mem_inter.mp hr).2).2 e.2

theorem error_mono (p : (Site 24 → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x)
    {E E' : Finset (Site 24)} (hs : E ⊆ E') (h : E' ⊆ old) :
    lastRow target p (rectangle \ E') 3 ≤ lastRow target p (rectangle \ E) 3 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun j _ => older_losses hp (intact j _ h).1
    (sdiff_subset_sdiff Subset.rfl hs) ?_
  rw [(intact j _ h).2.2,(intact j _ (hs.trans h)).2.2]

def place (a : Tile) (u : Place) : Site 24 :=
  (⟨2*a.1.val + u.1.val,by omega⟩,⟨2*a.2.val + u.2.val,by omega⟩)

def block (a : Tile) : Finset (Site 24) := univ.image (place a)

theorem place_mem (a : Tile) (u : Place) : place a u ∈ old := by
  simp only [old,rectangle,place,mem_filter,mem_univ,true_and]
  omega

theorem place_inj {a b : Tile} {u v : Place} (h : place a u = place b v) :
    a = b ∧ u = v := by
  simp only [place,Prod.mk.injEq,Fin.mk.injEq] at h
  simp only [Prod.ext_iff,Fin.ext_iff]
  omega

theorem block_card (a : Tile) : (block a).card = 4 := by
  rw [block,card_image_of_injective _ (fun _ _ h => (place_inj h).2),card_univ]
  simp [Place]

theorem all_tiles : univ.biUnion block = old := by
  ext i
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact place_mem _ _
  intro h
  simp only [old,rectangle,mem_filter] at h
  let a : Tile := (⟨i.1.val / 2,by omega⟩,⟨i.2.val / 2,by omega⟩)
  let u : Place := (⟨i.1.val % 2,by omega⟩,⟨i.2.val % 2,by omega⟩)
  refine mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨u,mem_univ _,?_⟩⟩
  simp only [place,a,u,Prod.ext_iff,Fin.ext_iff]
  omega

theorem protocols (M : Finset Tile) (u : Tile → Place) :
    M.image (fun a => place a (u a)) ⊆ M.biUnion block ∧ M.biUnion block ⊆ old ∧
    (M.image (fun a => place a (u a))).card = M.card ∧
    (M.biUnion block).card = 4*M.card := by
  refine ⟨?_,?_,card_image_of_injective _ (fun _ _ h => (place_inj h).1),?_⟩
  · intro i hi
    obtain ⟨a,h,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨a,h,mem_image.mpr ⟨u a,mem_univ _,rfl⟩⟩
  · rw [← all_tiles]
    exact biUnion_subset_biUnion_of_subset_left block (subset_univ _)
  · have hd : Set.PairwiseDisjoint ↑M block := by
      intro a _ b _ hne
      refine disjoint_left.mpr fun i hi hj => ?_
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,h⟩ := mem_image.mp hj
      exact hne (place_inj h.symm).1
    rw [card_biUnion hd]
    simp [block_card,mul_comm]

theorem protocol_sizes :
    Fintype.card Tile = 40 ∧ old.card = 160 ∧
      ((univ : Finset Place).powersetCard 2).card = 6 := by
  have h := (protocols univ (fun _ => (0,0))).2.2.2
  rw [all_tiles,card_univ] at h
  simp [h,Tile,Place,card_powersetCard]
  decide

end
end Paper.ReviewIterate.Masks
