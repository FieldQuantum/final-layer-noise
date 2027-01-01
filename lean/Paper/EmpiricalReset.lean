import Paper.EmpiricalEnsemble

/-!
# Figure 4. Correctness of the reset rule for a binary tableau

Represent one column of the X/Z table by a Pauli word. At a two-wire
replacement, erase the four addressed entries of all old columns and
append X₀, X₁, Z₀, Z₁ with zeros elsewhere. This update is correct for the
actual mixed state, even if earlier resets or entangling gates are present.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.AllToAll
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def letter (i : V) (a : PLabel) : Word V := fun j => if j = i then a else 0

def fresh (e : V × V) : List (Word V) :=
  [letter e.1 1, letter e.2 1, letter e.1 3, letter e.2 3]

def clear (e : V × V) (q : Word V) : Word V := writePair q e (0,0)

def replaceColumns (e : V × V) (M : List (Word V)) : List (Word V) :=
  M.map (clear e) ++ fresh e

omit [Fintype V] in
theorem clear_row (e : V × V) (q : Word V) (i : V) :
    xBits (clear e q) i = (if i = e.1 ∨ i = e.2 then 0 else xBits q i) ∧
    zBits (clear e q) i = (if i = e.1 ∨ i = e.2 then 0 else zBits q i) := by
  by_cases h : i = e.1 <;> by_cases g : i = e.2 <;>
    simp [xBits,zBits,clear,writePair,h,g]

omit [Fintype V] in
theorem letter_rows (i j : V) :
    xBits (letter i 1) j = (if j = i then 1 else 0) ∧
    zBits (letter i 1) j = 0 ∧
    xBits (letter i 3) j = 0 ∧
    zBits (letter i 3) j = (if j = i then 1 else 0) := by
  by_cases h : j = i <;> simp +decide [xBits,zBits,letter,h]

theorem phase_letter (p : Word V) (i : V) (a : PLabel) :
    wordPhase p (letter i a) = phase (p i) a := by
  rw [wordPhase, Fintype.prod_eq_single i]
  · simp [letter]
  intro j hj
  simp [letter,hj,phase]

theorem fresh_test (p : Word V) (e : V × V) :
    (∀ q ∈ fresh e, wordPhase p q = 1) ↔ readPair p e = (0,0) := by
  simp only [fresh, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, phase_letter]
  constructor
  · rintro ⟨hx,hy,hz,hw⟩
    exact Prod.ext (phase_ext (p e.1) 0 hx hz) (phase_ext (p e.2) 0 hy hw)
  · intro h
    have h₁ : p e.1 = 0 := congrArg Prod.fst h
    have h₂ : p e.2 = 0 := congrArg Prod.snd h
    simp [h₁,h₂,phase]

theorem clear_test (p : Word V) {e : V × V} (hp : readPair p e = (0,0))
    (q : Word V) : wordPhase p (clear e q) = wordPhase p q := by
  have h₁ : p e.1 = 0 := congrArg Prod.fst hp
  have h₂ : p e.2 = 0 := congrArg Prod.snd hp
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i = e.1
  · simp [hi,h₁,phase]
  by_cases hj : i = e.2
  · simp [hj,h₂,phase]
  simp [clear,writePair,hi,hj]

theorem replace_test (p : Word V) (e : V × V) (M : List (Word V)) :
    (∀ q ∈ replaceColumns e M, wordPhase p q = 1) ↔
      readPair p e = (0,0) ∧ ∀ q ∈ M, wordPhase p q = 1 := by
  rw [replaceColumns,List.forall_mem_append,fresh_test,and_comm]
  by_cases h : readPair p e = (0,0)
  · simp [h,clear_test p h]
  · change readPair p e ≠ 0 at h
    simp [h]

structure Represents (μ : Ensemble V) (M : List (Word V)) : Prop where
  discrete : ∀ p, μ.coeff p ^ 2 = 0 ∨ μ.coeff p ^ 2 = 1
  test : ∀ p, μ.coeff p ^ 2 = 1 ↔ ∀ q ∈ M, wordPhase p q = 1

def seed (V : Type) [DecidableEq V] [Fintype V] : List (Word V) :=
  (univ : Finset V).toList.map fun i => wordZ {i}

theorem start_represents : Represents (Ensemble.start V) (seed V) := by
  have h : CliffordList ([] : Gates V) := by simp [CliffordList]
  constructor
  · intro p
    rw [Ensemble.start_coeff, moment_sq]
    exact clifford_square [] h p
  · intro p
    rw [Ensemble.start_coeff, moment_sq]
    simpa [seed,frame,applyGateList] using frame_square [] h p

variable {μ : Ensemble V} {M : List (Word V)} {e : V × V}

theorem Represents.gate (h : Represents μ M) (he : e.1 ≠ e.2)
    {U : Gate EdgeSpace} (hu : CliffordGate U) :
    Represents (μ.gate he U) (M.map fun q => frameStep q (e.1,e.2,U)) := by
  constructor
  · intro p
    rw [Ensemble.gate_sq μ he hu]
    exact h.discrete _
  · intro p
    rw [Ensemble.gate_sq μ he hu, h.test]
    simp [frameStep,wordPhase_step _ _ he hu]

theorem Represents.reset (h : Represents μ M) (he : e.1 ≠ e.2) (U : Gate EdgeSpace) :
    Represents ((μ.gate he U).twirl he) (replaceColumns e M) := by
  constructor
  · intro p
    rw [Ensemble.gate_twirl]
    split
    · exact h.discrete _
    · exact Or.inl (by norm_num)
  · intro p
    rw [Ensemble.gate_twirl,replace_test]
    by_cases hp : readPair p e = (0,0)
    · simp [hp,h.test]
    · change readPair p e ≠ 0 at hp
      norm_num [hp]

/-- A gate with a specified replacement flag. Under replacement the
preceding two-site gate may be arbitrary. -/
structure Pulse (V : Type) where
  edge : V × V
  proper : edge.1 ≠ edge.2
  U : Gate EdgeSpace
  reset : Bool
  clifford : reset = false → CliffordGate U

def advance (ν : Ensemble V) (g : Pulse V) : Ensemble V :=
  let μ' := ν.gate g.proper g.U
  if g.reset then μ'.twirl g.proper else μ'

def update (N : List (Word V)) (g : Pulse V) : List (Word V) :=
  if g.reset then replaceColumns g.edge N else
    N.map fun q => frameStep q (g.edge.1,g.edge.2,g.U)

theorem Represents.advance (h : Represents μ M) (g : Pulse V) :
    Represents (Binary.advance μ g) (update M g) := by
  cases h' : g.reset
  · simpa [Binary.advance,update,h'] using h.gate g.proper (g.clifford h')
  · simpa [Binary.advance,update,h'] using h.reset g.proper g.U

def run (gs : List (Pulse V)) : Ensemble V := gs.foldl advance (Ensemble.start V)

def columns (gs : List (Pulse V)) : List (Word V) := gs.foldl update (seed V)

theorem run_represents (gs : List (Pulse V)) : Represents (run gs) (columns gs) := by
  induction gs using List.reverseRecOn with
  | nil => exact start_represents
  | append_singleton gs g ih => simpa [run,columns] using ih.advance g

theorem columns_length (gs : List (Pulse V)) :
    (columns gs).length = Fintype.card V + 4 * (gs.filter Pulse.reset).length := by
  induction gs using List.reverseRecOn with
  | nil => simp [columns,seed]
  | append_singleton gs g ih =>
    rw [show columns (gs ++ [g]) = update (columns gs) g by simp [columns]]
    cases h : g.reset <;> simp [update,h,replaceColumns,fresh,ih]
    omega

end
end Paper.Empirical.Binary
