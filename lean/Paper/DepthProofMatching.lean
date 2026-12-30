import Paper.DepthGeometryCycle
import Paper.CycleCircuitOrder
import Paper.DepthProofHistory

/-!
# The four matching counts and the cyclic potential

A region can have an arbitrary boundary. The matching operation is always
the restriction to edges with both endpoints still present.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Paper.DepthGeometry Paper.DepthCount Finset
open scoped Classical
noncomputable section

def bonds (W : Labels) (m : Fin 4) : Finset Edge :=
  (W ×ˢ W).filter fun e => e.2 = inc (fixedAxis m) e.1 ∧
    coord (!(fixedAxis m)) e.1 % 2 = m.val % 2

def changes (W S : Labels) (m : Fin 4) := badEdges (bonds W m) S

def count (W S : Labels) (m : Fin 4) : ℝ := (changes W S m).card

variable {m : Fin 4} {W W' S T : Labels} {e f : Edge}

theorem mem_bonds : e ∈ bonds W m ↔
    e.1 ∈ W ∧ e.2 ∈ W ∧ e.2 = inc (fixedAxis m) e.1 ∧
    coord (!(fixedAxis m)) e.1 % 2 = m.val % 2 := by
  simp only [bonds, mem_filter, mem_product, and_assoc]

theorem bonds_mono (h : W ⊆ W') : bonds W m ⊆ bonds W' m := by
  intro e he
  obtain ⟨hp,hq,hb⟩ := mem_bonds.mp he
  exact mem_bonds.mpr ⟨h hp, h hq, hb⟩

theorem mem_changes : e ∈ changes W S m ↔ e ∈ bonds W m ∧ ¬ (e.1 ∈ S ↔ e.2 ∈ S) :=
  mem_filter


theorem changes_mono (h : W ⊆ W') (hS : ∀ p ∈ W, p ∈ S ↔ p ∈ T) :
    changes W S m ⊆ changes W' T m := by
  intro e he
  obtain ⟨hb, hne⟩ := mem_changes.mp he
  obtain ⟨hp,hq,_⟩ := mem_bonds.mp hb
  exact mem_changes.mpr ⟨bonds_mono h hb, by rwa [← hS _ hp, ← hS _ hq]⟩

theorem count_mono (h : W ⊆ W') (hS : ∀ p ∈ W, p ∈ S ↔ p ∈ T) :
    count W S m ≤ count W' T m :=
  Nat.cast_le.mpr (card_le_card (changes_mono h hS))

theorem count_nonneg (W S : Labels) (m : Fin 4) : 0 ≤ count W S m := Nat.cast_nonneg _

theorem count_aligned (h : Aligned W S m) : count W S m = 0 := by
  have he : changes W S m = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    rintro ⟨p,q⟩ he
    obtain ⟨hb,hne⟩ := mem_changes.mp he
    obtain ⟨hp,hq,hi,hm⟩ := mem_bonds.mp hb
    exact hne (by rw [hi]; exact h _ hp (hi ▸ hq) hm)
  simp [count, he]

theorem bond_ne (he : e ∈ bonds W m) : e.1 ≠ e.2 := by
  intro h
  have hc := congrArg (coord (!(fixedAxis m))) (h.trans (mem_bonds.mp he).2.2.1)
  simp at hc

theorem bond_disjoint (he : e ∈ bonds W m) (hf : f ∈ bonds W' m) (hne : e ≠ f) :
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
  obtain ⟨_,_,he,hp⟩ := mem_bonds.mp he
  obtain ⟨_,_,hf,hq⟩ := mem_bonds.mp hf
  have h₁ : e.1 ≠ f.1 := by
    intro h
    exact hne (Prod.ext h (by rw [he, hf, h]))
  rw [he,hf]
  refine ⟨h₁,?_,?_,?_⟩
  · intro h
    rw [h, coord_inc_other] at hp
    omega
  · intro h
    rw [← h, coord_inc_other] at hq
    omega
  · intro h
    have h₁' := congrArg (coord (fixedAxis m)) h
    have h₂' := congrArg (coord (!(fixedAxis m))) h
    simp only [coord_inc, coord_inc_other, Nat.add_right_cancel_iff] at h₁' h₂'
    apply h₁
    rw [← line_coord (fixedAxis m) e.1, ← line_coord (fixedAxis m) f.1, h₁', h₂']


theorem bonds_size (W : Labels) (m : Fin 4) : 2 * (bonds W m).card ≤ W.card := by
  let A := bonds W m
  have hs : A.image Prod.fst ∪ A.image Prod.snd ⊆ W := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (mem_bonds.mp he).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (mem_bonds.mp he).2.1
  have hd : Disjoint (A.image Prod.fst) (A.image Prod.snd) := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨f,hf,h⟩ := mem_image.mp hp'
    by_cases heq : e = f
    · subst f; exact bond_ne he h.symm
    · exact (bond_disjoint he hf heq).2.1 h.symm
  have h₁ : Set.InjOn Prod.fst (A : Set Edge) := fun _ he _ hf h =>
    Classical.byContradiction fun hne => (bond_disjoint he hf hne).1 h
  have h₂ : Set.InjOn Prod.snd (A : Set Edge) := fun _ he _ hf h =>
    Classical.byContradiction fun hne => (bond_disjoint he hf hne).2.2.2 h
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injOn h₁, card_image_of_injOn h₂, ← two_mul] at hc
  exact hc

theorem count_half (W S : Labels) (m : Fin 4) : 2 * count W S m ≤ W.card := by
  unfold count
  exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card (filter_subset
    (fun e : Edge => ¬(e.1 ∈ S ↔ e.2 ∈ S)) (bonds W m)))).trans (bonds_size W m)


private theorem two_changes (W S : Labels) (m n : Fin 4) (b : Bool)
    (hm : fixedAxis m = b) (hn : fixedAxis n = b)
    (h₀ : m.val % 2 = 0) (h₁ : n.val % 2 = 1) :
    count W S m + count W S n = (cuts W S b).card := by
  have hd : Disjoint (changes W S m) (changes W S n) := by
    apply disjoint_left.mpr
    intro e he he'
    have hp := (mem_bonds.mp (mem_changes.mp he).1).2.2.2
    have hq := (mem_bonds.mp (mem_changes.mp he').1).2.2.2
    rw [hm, h₀] at hp
    rw [hn, h₁] at hq
    omega
  have hu : changes W S m ∪ changes W S n = cuts W S b := by
    ext ⟨p,q⟩
    simp only [mem_union, mem_changes, mem_bonds, mem_cuts, hm,hn,h₀,h₁]
    have he : coord (!b) p % 2 = 0 ∨ coord (!b) p % 2 = 1 := by omega
    tauto
  unfold count
  rw [← Nat.cast_add, ← card_union_of_disjoint hd, hu]

theorem counts_sum (W S : Labels) :
    ∑ m : Fin 4, count W S m = (disagreements W S:ℝ) := by
  rw [Fin.sum_univ_four, add_assoc _ _ (count W S 3),
    two_changes W S 0 1 true rfl rfl rfl rfl, two_changes W S 2 3 false rfl rfl rfl rfl,
    ← Nat.cast_add]
  exact congrArg Nat.cast (cuts_sum W S true)

theorem cycle_sum {σ : ℕ → Fin 4} (hσ : Cyclic σ) (i : ℕ) (W S : Labels) :
    count W S (σ i) + count W S (σ (i+1)) + count W S (σ (i+2)) + count W S (σ (i+3)) =
      (disagreements W S:ℝ) := by
  obtain ⟨π,hπ⟩ := hσ i
  have hp : ∑ j : Fin 4, count W S (σ (i+j.val)) = (disagreements W S:ℝ) := by
    simp_rw [hπ]
    rw [Equiv.sum_comp π (count W S), counts_sum]
  rw [Fin.sum_univ_four] at hp
  exact hp


/-- At slice i, σ i names the previous matching. -/
def pairCode (m : Fin 4) : DepthCount.Bits :=
  (fixedAxis m, decide (m.val % 2 = 1))

theorem pairCode_inj : Function.Injective pairCode := by
  intro a b
  revert a b
  decide +kernel

def kind (σ : ℕ → Fin 4) (i : ℕ) :=
  Step.classify (pairCode (σ i)) (pairCode (σ (i+1))) (pairCode (σ (i+2)))

theorem cycleDistinct {σ : ℕ → Fin 4} (hσ : Cyclic σ) (i : ℕ) :
    Step.allDistinct (pairCode (σ i)) (pairCode (σ (i+1))) (pairCode (σ (i+2)))
      (pairCode (σ (i+3))) := by
  have h (a b : ℕ) (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
      pairCode (σ (i+a)) ≠ pairCode (σ (i+b)) := by
    intro he
    exact hne (CycleCircuit.phase_injective hσ i ha hb (pairCode_inj he))
  exact ⟨h 0 1 (by decide) (by decide) (by decide), h 0 2 (by decide) (by decide) (by decide),
    h 0 3 (by decide) (by decide) (by decide), h 1 2 (by decide) (by decide) (by decide),
    h 1 3 (by decide) (by decide) (by decide), h 2 3 (by decide) (by decide) (by decide)⟩

theorem kind_succ {σ : ℕ → Fin 4} (hσ : Cyclic σ) (i : ℕ) :
    kind σ (i+1) = (kind σ i).shift := (Step.cyclic _ _ _ _ (cycleDistinct hσ i)).1

def potential (σ : ℕ → Fin 4) (i : ℕ) (W S : Labels) : ℝ :=
  (kind σ i).phi (count W S (σ (i+1))) (count W S (σ (i+2))) (count W S (σ (i+3)))

theorem potential_lower (σ : ℕ → Fin 4) (i : ℕ) (W S : Labels) :
    -count W S (σ (i+1)) ≤ potential σ i W S :=
  ((kind σ i).phi_limits (count_nonneg _ _ _) (count_nonneg _ _ _) (count_nonneg _ _ _)).1

theorem potential_upper (σ : ℕ → Fin 4) (i : ℕ) (W S : Labels) :
    potential σ i W S ≤ W.card :=
  (kind σ i).phi_initial (Nat.cast_nonneg _) (count_nonneg _ _ _)
    (count_half _ _ _) (count_half _ _ _)


theorem cycle_current {σ : ℕ → Fin 4} (hσ : Cyclic σ) {i : ℕ}
    (ha : Aligned W S (σ i)) :
    count W S (σ (i+1)) + count W S (σ (i+2)) + count W S (σ (i+3)) =
      (disagreements W S:ℝ) := by
  have h := cycle_sum hσ i W S
  rwa [count_aligned ha, zero_add] at h

theorem potential_aligned {σ : ℕ → Fin 4} (hσ : Cyclic σ) {i : ℕ}
    (ha : Aligned W S (σ i)) :
    potential σ i W S ≤ (kind σ i).b * (disagreements W S:ℝ) := by
  rw [← cycle_current hσ ha]
  exact ((kind σ i).phi_limits (count_nonneg _ _ _)
    (count_nonneg _ _ _) (count_nonneg _ _ _)).2.1

/-- The exact list of retained gates, with no required ordering within a layer. -/
structure IsLayer (W : Labels) (m : Fin 4) (es : List Edge) : Prop where
  unique : es.Nodup
  all : es.toFinset = bonds W m

namespace IsLayer
variable {es : List Edge}

theorem mem (h : IsLayer W m es) : e ∈ es ↔ e ∈ bonds W m := by
  rw [← h.all, List.mem_toFinset]

theorem internal (h : IsLayer W m es) (hw : W ⊆ W') : Internal W' es := by
  intro e he
  obtain ⟨hp,hq,_⟩ := mem_bonds.mp (h.mem.mp he)
  exact ⟨hw hp,hw hq⟩

theorem proper (h : IsLayer W m es) (hw : W ⊆ W') :
    ∀ e ∈ es, e.1 ∈ W' ∧ e.2 ∈ W' ∧ e.1 ≠ e.2 :=
  fun e he => ⟨(h.internal hw e he).1, (h.internal hw e he).2, bond_ne (h.mem.mp he)⟩

theorem reverse (h : IsLayer W m es) : IsLayer W m es.reverse :=
  ⟨List.nodup_reverse.mpr h.unique, by simp [h.all]⟩

end IsLayer

end
end Paper.DepthProof
