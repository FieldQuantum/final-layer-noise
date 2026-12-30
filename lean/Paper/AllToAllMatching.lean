import FinalLayer.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Uniform perfect matchings on a finite register. Oriented edges are stored once,
with their smaller endpoint first. Exposing the partner of an arbitrary site gives
a bijection to the disjoint union of the remaining matching spaces. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset
noncomputable section

variable {V : Type} [LinearOrder V]

/-- Incidence of an undirected edge. -/
def touches (e : V × V) (x : V) : Prop := x = e.1 ∨ x = e.2

/-- A canonical representative for an unordered pair. -/
def edge (x y : V) : V × V := (min x y, max x y)

/-- Removing both endpoints from the current register. -/
def rest (W : Finset V) (x y : V) : Finset V := (W.erase x).erase y

theorem mem_rest {W : Finset V} {x y z : V} :
    z ∈ rest W x y ↔ z ∈ W ∧ z ≠ x ∧ z ≠ y := by
  simp only [rest, mem_erase]
  tauto

theorem card_rest {W : Finset V} {x y : V} (hx : x ∈ W) (hy : y ∈ W.erase x) :
    (rest W x y).card = W.card - 2 := by
  rw [rest, card_erase_of_mem hy, card_erase_of_mem hx]
  omega

theorem touches_edge (x y z : V) : touches (edge x y) z ↔ z = x ∨ z = y := by
  rcases le_total x y with h|h
  · simp only [edge, touches, min_eq_left h, max_eq_right h]
  · simp only [edge, touches, min_eq_right h, max_eq_left h, or_comm]

theorem edge_injective (x : V) : Function.Injective (edge x) := by
  intro a b h
  have ha := (touches_edge x b a).mp (h ▸ (touches_edge x a a).mpr (Or.inr rfl))
  have hb := (touches_edge x a b).mp (h.symm ▸ (touches_edge x b b).mpr (Or.inr rfl))
  rcases ha with rfl|rfl
  · exact (hb.elim id id).symm
  · rfl

/-- Exactly one edge through each point of the register. No vertex outside it
participates, self-loops and double orientation are excluded. -/
structure Perfect (W : Finset V) (M : Finset (V × V)) : Prop where
  proper : ∀ e ∈ M, e.1 < e.2 ∧ e.1 ∈ W ∧ e.2 ∈ W
  covers : ∀ x ∈ W, ∃ e ∈ M, touches e x
  unique : ∀ x e f, e ∈ M → f ∈ M → touches e x → touches f x → e = f

variable {W : Finset V} {M : Finset (V × V)} {x y : V} {e f : V × V}

theorem Perfect.inside (h : Perfect W M) (he : e ∈ M) (ht : touches e x) : x ∈ W := by
  obtain ⟨_, hl, hr⟩ := h.proper e he
  rcases ht with rfl|rfl
  · exact hl
  · exact hr

theorem Perfect.remove (h : Perfect W M) (he : e ∈ M) :
    Perfect (rest W e.1 e.2) (M.erase e) := by
  constructor
  · intro f hf
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    obtain ⟨hlt,ha,hb⟩ := h.proper _ hf
    refine ⟨hlt, mem_rest.mpr ⟨ha, ?_, ?_⟩, mem_rest.mpr ⟨hb, ?_, ?_⟩⟩
    · exact fun eq => hne (h.unique f.1 f e hf he (Or.inl rfl) (Or.inl eq))
    · exact fun eq => hne (h.unique f.1 f e hf he (Or.inl rfl) (Or.inr eq))
    · exact fun eq => hne (h.unique f.2 f e hf he (Or.inr rfl) (Or.inl eq))
    · exact fun eq => hne (h.unique f.2 f e hf he (Or.inr rfl) (Or.inr eq))
  · intro z hz
    obtain ⟨hz, h₁, h₂⟩ := mem_rest.mp hz
    obtain ⟨f,hf,ht⟩ := h.covers z hz
    refine ⟨f, mem_erase.mpr ⟨?_, hf⟩, ht⟩
    rintro rfl
    exact ht.elim h₁ h₂
  · exact fun z a b ha hb => h.unique z a b (mem_erase.mp ha).2 (mem_erase.mp hb).2

theorem Perfect.partner (h : Perfect W M) (hx : x ∈ W) :
    ∃ y ∈ W.erase x, edge x y ∈ M := by
  obtain ⟨⟨a,b⟩, he, ht⟩ := h.covers x hx
  obtain ⟨hab,ha,hb⟩ := h.proper _ he
  change a < b at hab
  change x = a ∨ x = b at ht
  rcases ht with rfl|rfl
  · exact ⟨b, mem_erase.mpr ⟨hab.ne',hb⟩, by simpa [edge,min_eq_left hab.le,max_eq_right hab.le]⟩
  · exact ⟨a, mem_erase.mpr ⟨hab.ne,ha⟩, by simpa [edge,min_eq_right hab.le,max_eq_left hab.le]⟩


theorem Perfect.no_new_edge (h : Perfect (rest W x y) M) : edge x y ∉ M := by
  intro he
  exact (mem_rest.mp (h.inside he ((touches_edge x y x).mpr (Or.inl rfl)))).2.1 rfl

theorem Perfect.insert (h : Perfect (rest W x y) M)
    (hx : x ∈ W) (hy : y ∈ W.erase x) : Perfect W (insert (edge x y) M) := by
  have hd (z f) (hf : f ∈ M) (ht : touches f z) : ¬ touches (edge x y) z := by
    obtain ⟨_, h₁, h₂⟩ := mem_rest.mp (h.inside hf ht)
    exact fun hn => ((touches_edge x y z).mp hn).elim h₁ h₂
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · obtain ⟨hne,hy⟩ := mem_erase.mp hy
      rcases lt_or_gt_of_ne hne with hl|hl
      · simp [edge, min_eq_right hl.le, max_eq_left hl.le, hx, hy, hl]
      · simp [edge, min_eq_left hl.le, max_eq_right hl.le, hx, hy, hl]
    obtain ⟨hl,ha,hb⟩ := h.proper _ hf
    exact ⟨hl,(mem_rest.mp ha).1,(mem_rest.mp hb).1⟩
  · intro z hz
    by_cases ht : z = x ∨ z = y
    · exact ⟨_, mem_insert_self _ _, (touches_edge x y z).mpr ht⟩
    obtain ⟨f,hf,hft⟩ := h.covers _ (mem_rest.mpr ⟨hz,not_or.mp ht⟩)
    exact ⟨_,mem_insert_of_mem hf,hft⟩
  · intro z a b ha hb hza hzb
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · rfl
    · exact (hd z b hb hzb hza).elim
    · exact (hd z a ha hza hzb).elim
    · exact h.unique _ _ _ ha hb hza hzb

theorem rest_edge (W : Finset V) (x y : V) :
    rest W (edge x y).1 (edge x y).2 = rest W x y := by
  ext z
  rw [mem_rest,mem_rest]
  have ht := touches_edge x y z
  unfold touches at ht
  tauto

variable [Fintype V]

/-- The complete finite sample space. -/
def pairings (W : Finset V) : Finset (Finset (V × V)) := by
  classical
  exact univ.filter (Perfect W)

theorem mem_pairings : M ∈ pairings W ↔ Perfect W M := by simp [pairings]

theorem empty_pairings : pairings (∅ : Finset V) = {∅} := by
  ext M
  rw [mem_pairings, mem_singleton]
  constructor
  · intro h
    exact eq_empty_iff_forall_not_mem.mpr fun e he => not_mem_empty _ (h.proper e he).2.1
  · rintro rfl
    constructor <;> simp


/-- The matching decomposes uniquely into the first partner and a fresh matching.
The statement holds for any exposed site and any additive test. -/
theorem reveal_partner {R : Type} [AddCommMonoid R] (hx : x ∈ W)
    (f : Finset (V × V) → R) :
    ∑ M ∈ pairings W, f M = ∑ y ∈ W.erase x,
      ∑ M ∈ pairings (rest W x y), f (insert (edge x y) M) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun t _ => insert (edge x t.1) t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨y,M⟩ ht
    obtain ⟨hy,hM⟩ := mem_sigma.mp ht
    exact mem_pairings.mpr ((mem_pairings.mp hM).insert hx hy)
  · rintro ⟨y,M⟩ ht ⟨z,N⟩ hu he
    obtain ⟨hy,hM⟩ := mem_sigma.mp ht
    obtain ⟨_,hN⟩ := mem_sigma.mp hu
    have h₁ : Perfect (rest W x y) M := mem_pairings.mp hM
    have h₂ : Perfect (rest W x z) N := mem_pairings.mp hN
    change insert (edge x y) M = insert (edge x z) N at he
    have hz : edge x z ∈ insert (edge x y) M := he.symm ▸ mem_insert_self _ _
    have he' := (h₁.insert hx hy).unique x _ _ (mem_insert_self _ _) hz
      ((touches_edge x y x).mpr (Or.inl rfl)) ((touches_edge x z x).mpr (Or.inl rfl))
    obtain rfl := edge_injective x he'
    have hm := congrArg (fun P : Finset (V × V) => P.erase (edge x y)) he
    simp only [erase_insert h₁.no_new_edge, erase_insert h₂.no_new_edge] at hm
    rw [hm]
  · intro M hM
    have h := mem_pairings.mp hM
    obtain ⟨y,hy,he⟩ := h.partner hx
    have hrest := h.remove he
    rw [rest_edge] at hrest
    exact ⟨⟨y, M.erase (edge x y)⟩, mem_sigma.mpr ⟨hy,mem_pairings.mpr hrest⟩, insert_erase he⟩

/-- Number of perfect matchings of a register with 2m sites. -/
def pairingCount : ℕ → ℕ
  | 0 => 1
  | m+1 => (2*m+1) * pairingCount m

theorem pairingCount_pos (m : ℕ) : 0 < pairingCount m := by
  induction m with
  | zero => rw [pairingCount]; exact Nat.one_pos
  | succ m ih => rw [pairingCount]; exact Nat.mul_pos (by omega) ih

theorem card_pairings {m : ℕ} (hw : W.card = 2*m) :
    (pairings W).card = pairingCount m := by
  induction m generalizing W with
  | zero =>
    have : W = ∅ := card_eq_zero.mp (by omega)
    simp [this,empty_pairings,pairingCount]
  | succ m ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    have h (y) (hy : y ∈ W.erase x) : (pairings (rest W x y)).card = pairingCount m :=
      ih (by rw [card_rest hx hy]; omega)
    rw [card_eq_sum_ones, reveal_partner hx, pairingCount]
    simp only [sum_const, smul_eq_mul, mul_one]
    rw [sum_congr rfl h, sum_const, smul_eq_mul, card_erase_of_mem hx, hw]
    congr 1

theorem pairings_nonempty (hw : Even W.card) : (pairings W).Nonempty := by
  obtain ⟨m,hm⟩ := hw
  exact card_pos.mp ((card_pairings (show W.card = 2*m by omega)).symm ▸ pairingCount_pos m)

end
end Paper.AllToAll
