import Paper.Seeded.IntegerQuery
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Index gate occurrences by their starting column

Use occurrence indices even if two gates have identical endpoints and codes.
The first coordinate of an address selects a column. The second counts earlier
occurrences in that column. Only unused addresses are forced to the default.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnPack
open Finset Paper.Seeded.Circuit Paper.Seeded.IntegerQuery

variable {L H : ℕ}

/-- The smaller of the endpoint columns on a forward edge. -/
def key (gs : List (WordGate L)) (j : Fin gs.length) : Fin L := (gs.get j).1.2

/-- A certificate that the actual list of gates admits a padded column representation. -/
structure Fits (gs : List (WordGate L)) (H : ℕ) : Prop where
  distinct (j : Fin gs.length) : (gs.get j).1 ≠ (gs.get j).2.1
  adjacent (j : Fin gs.length) :
    (gs.get j).2.1.2.val = (key gs j).val ∨ (gs.get j).2.1.2.val = (key gs j).val + 1
  width (c : Fin L) : (univ.filter fun j => key gs j = c).card ≤ H

variable {gs : List (WordGate L)}

/-- Rank in the subsequence with a common key. -/
def earlier (gs : List (WordGate L)) (j : Fin gs.length) : Finset (Fin gs.length) :=
  univ.filter fun u => key gs u = key gs j ∧ u < j

theorem earlier_lt (h : Fits gs H) (j : Fin gs.length) : (earlier gs j).card < H := by
  refine lt_of_lt_of_le (card_lt_card ?_) (h.width (key gs j))
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩, ?_⟩
  intro hs
  exact lt_irrefl j (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ j, rfl⟩))).2.2

def slot (h : Fits gs H) (j : Fin gs.length) : Fin H :=
  ⟨(earlier gs j).card, earlier_lt h j⟩

def address (h : Fits gs H) (j : Fin gs.length) : Fin L × Fin H :=
  (key gs j, slot h j)

theorem slot_lt (h : Fits gs H) {j k : Fin gs.length}
    (he : key gs j = key gs k) (hlt : j < k) : slot h j < slot h k := by
  change (earlier gs j).card < (earlier gs k).card
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨hu', he', hlt'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu', he'.trans he, hlt'.trans hlt⟩
  · intro hs
    exact lt_irrefl j (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ j, he, hlt⟩))).2.2

theorem address_injective (h : Fits gs H) : Function.Injective (address h) := by
  intro j k he
  obtain ⟨hc, hs⟩ := Prod.mk.inj he
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact False.elim ((slot_lt h hc hlt).ne hs)
  · exact heq
  · exact False.elim ((slot_lt h hc.symm hgt).ne hs.symm)

variable {β : Type}

def decode (h : Fits gs H) (a : Fin L → Fin H → β) (j : Fin gs.length) : β :=
  a (key gs j) (slot h j)

variable [Inhabited β] [DecidableEq β]

def padCheck (h : Fits gs H) (c : Fin L) (b : Fin H → β) : GaussianInt :=
  if ∀ t : Fin H, (¬ ∃ j, address h j = (c, t)) → b t = default then 1 else 0

theorem padCheck_cases (h : Fits gs H) (c : Fin L) (b : Fin H → β) :
    padCheck h c b = 0 ∨ padCheck h c b = 1 := by
  unfold padCheck
  split <;> simp

end Paper.Seeded.ColumnPack
