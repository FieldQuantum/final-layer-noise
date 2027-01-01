import Paper.Seeded.IntegerQuery
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Local weights of a doubled integer circuit

An occurrence is indexed by its position in the supplied list, even if two
gates have the same endpoints. A label gives the two output bits of this
occurrence in each copy. Its input bits are read from the previous writes.
The second copy carries the conjugate coefficient.
-/

set_option autoImplicit false
namespace Paper.Seeded.GateHistory
open FinalLayer Paper.Seeded.Circuit Paper.Seeded.IntegerQuery

variable {L : ℕ}

abbrev Label := EdgeSpace × EdgeSpace
abbrev Hist (gs : List (WordGate L)) := Fin gs.length → Label

def scalar (z : Pair) : GaussianInt := ⟨z.1, z.2⟩

def port (g : WordGate L) (q : Config (Site L)) : EdgeSpace := (q g.1, q g.2.1)

def write (g : WordGate L) (a : EdgeSpace) (q : Config (Site L)) : Config (Site L) :=
  Function.update (Function.update q g.2.1 a.2) g.1 a.1

/-- One trajectory, initially zero. The value at a site is determined
by the last gate writing that site before time k. -/
def state (gs : List (WordGate L)) (h : Fin gs.length → EdgeSpace) : ℕ → Config (Site L)
  | 0 => fun _ => 0
  | k+1 =>
    let q := state gs h k
    if hk : k < gs.length then write (gs.get ⟨k,hk⟩) (h ⟨k,hk⟩) q else q

def factor (gs : List (WordGate L)) (h : Fin gs.length → EdgeSpace) (j : Fin gs.length) :
    GaussianInt :=
  scalar ((gs.get j).2.2 (h j) (port (gs.get j) (state gs h j.val)))

def weight (gs : List (WordGate L)) (h : Hist gs) (j : Fin gs.length) : GaussianInt :=
  factor gs (fun t => (h t).1) j * star (factor gs (fun t => (h t).2) j)

def outputBits (gs : List (WordGate L)) (h : Fin gs.length → EdgeSpace) (v : Site L) : Bool :=
  qubitToBool (state gs h gs.length v)

/-- Trace the two copies together at every site. The additional conditions
on A and i implement the event in the numerator of the window query. -/
def accept (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L) (x : Site L → Bool)
    (s : Bool) (h : Hist gs) (v : Site L) : GaussianInt :=
  let z := outputBits gs (fun t => (h t).1) v
  let z' := outputBits gs (fun t => (h t).2) v
  if z = z' ∧ (v ∈ A → z = x v) ∧ (v = i → z = s) then 1 else 0

theorem accept_cases (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (h : Hist gs) (v : Site L) :
    accept gs A i x s h v = 0 ∨ accept gs A i x s h v = 1 := by
  unfold accept
  dsimp only
  split <;> simp

theorem state_local (gs : List (WordGate L)) (h h' : Fin gs.length → EdgeSpace) (k : ℕ)
    (v : Site L) (he : ∀ j : Fin gs.length, (gs.get j).1 = v ∨ (gs.get j).2.1 = v → h j = h' j) :
    state gs h k v = state gs h' k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state, state]
    split
    · rename_i hk
      let j : Fin gs.length := ⟨k,hk⟩
      change write (gs.get j) (h j) _ v = write (gs.get j) (h' j) _ v
      by_cases h₁ : v = (gs.get j).1
      · rw [he j (Or.inl h₁.symm)]
        unfold write; rw [h₁, Function.update_self, Function.update_self]
      by_cases h₂ : v = (gs.get j).2.1
      · rw [he j (Or.inr h₂.symm)]
        simp only [write, Function.update_of_ne h₁]
        rw [h₂, Function.update_self, Function.update_self]
      simp only [write, Function.update_of_ne h₁, Function.update_of_ne h₂, ih]
    · exact ih

end Paper.Seeded.GateHistory
