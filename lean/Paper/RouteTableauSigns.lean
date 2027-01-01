import Paper.EmpiricalPhysical

/-!
# Signs of the measured Clifford constraints

An unsigned frame determines which parities are fixed. Predicting their
values also needs the conjugation signs. A local table sends each tested
Pauli pair to a signed pair, or to zero at a reset. A backward pass on a
single measured Z word returns its exact signed expectation, even in a
fixed trajectory containing hidden Pauli twirls.
-/

set_option autoImplicit false

namespace Paper.RouteTableau

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration
open Paper.Empirical.Binary

variable {V : Type} [DecidableEq V] [Fintype V]

/-- A missing image means zero. A true sign bit means negation. -/
abbrev Instruction (V : Type) := (V × V) × (PairLabel → Option (PairLabel × Bool))

def initial (p : Word V) : Option Bool :=
  if ∀ i, p i = 0 ∨ p i = 3 then some false else none

def step (previous : Word V → Option Bool) (g : Instruction V)
    (p : Word V) : Option Bool :=
  match g.2 (readPair p g.1) with
  | none => none
  | some (a,b) => (previous (writePair p g.1 a)).map (fun c => b ^^ c)

/-- For a fixed query, the last local table acts first on the test word. -/
def query (gs : List (Instruction V)) (S : Finset V) : Option Bool :=
  gs.foldl step initial (wordZ S)

noncomputable section

def value : Option Bool → ℝ
  | none => 0
  | some b => signBit b

theorem value_flip (b : Bool) (t : Option Bool) :
    value (t.map (fun c => b ^^ c)) = signBit b * value t := by
  cases t with
  | none => simp [value]
  | some c => cases b <;> cases c <;> norm_num [value, signBit]

open Classical in
/-- Encoding a mathematical unitary uses its signed local conjugations.
The subsequent query needs only the sixteen entries at each gate. -/
def encode (g : Pulse V) : Instruction V :=
  (g.edge, fun a =>
    if g.reset then
      if a = (0,0) then some (a,false) else none
    else
      let b := backward g.U a
      some (b, if conjugate g.U (pauli2 a) = pauli2 b then false else true))

private theorem initial_value (p : Word V) :
    value (initial p) = (Ensemble.start V).coeff p := by
  let z : Config V := fun _ => 0
  have hz : innerState (ketZero V) (act p (ketZero V)) = stringEntry p z z := by
    rw [innerState, sum_eq_single z]
    · rw [act, sum_eq_single z]
      · simp [ketZero,z]
      · intro y _ hy
        simp [ketZero,show y ≠ (fun _ => 0) from hy]
      · simp
    · intro y _ hy
      simp [ketZero,show y ≠ (fun _ => 0) from hy]
    · simp
  have h (a : PLabel) : pauli a 0 0 = if a = 0 ∨ a = 3 then 1 else 0 := by
    fin_cases a <;> simp +decide [pauli]
  rw [Ensemble.start_coeff,moment,hz]
  simp only [stringEntry,z,h,prod_ite_zero,mem_univ,forall_const,prod_const_one,initial]
  split <;> simp [value,signBit]

private theorem step_value (μ : Ensemble V) (g : Pulse V) (f : Word V → Option Bool)
    (hf : ∀ p, value (f p) = μ.coeff p) (p : Word V) :
    value (step f (encode g) p) = (advance μ g).coeff p := by
  cases hg : g.reset
  · have hu := g.clifford hg
    simp only [step,encode,hg,Bool.false_eq_true,↓reduceIte,advance,value_flip,hf]
    apply (Ensemble.gate_coeff μ g.proper p _).symm
    split
    · rename_i h
      simpa [signBit] using h
    · rename_i h
      simpa [signBit] using (backward_spec hu (readPair p g.edge)).resolve_left h
  · simp only [advance,step,encode,hg,↓reduceIte,Ensemble.gate_twirl]
    by_cases he : readPair p g.edge = (0,0)
    · simp only [if_pos he,value_flip,hf,write_read p p g.edge (fun _ _ => rfl)]
      simp [signBit]
    · simp only [if_neg he]
      rfl

/-- Signed expectation of a measured Z word on the actual trajectory.
No output probability or circuit amplitude enters the table query. -/
theorem query_walsh (gs : List (Pulse V)) (S : Finset V) :
    value (query (gs.map encode) S) = walsh (run gs).law S := by
  rw [← Ensemble.coeff_Z,query]
  generalize wordZ S = p
  induction gs using List.reverseRecOn generalizing p with
  | nil => exact initial_value p
  | append_singleton gs g ih =>
    rw [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil,
      show run (gs ++ [g]) = advance (run gs) g by simp [run]]
    exact step_value _ _ _ ih p

private theorem no_reset (gs : List (Operation V)) (μ : Ensemble V) (x : V → Bool) :
    ((gs.map (fun g => g.mark false)).foldl advance μ).law x =
      μ.avg (fun ψ => bornProb (applyGateList (gs.map bare) ψ) x) := by
  induction gs generalizing μ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    rfl

variable {L d : ℕ}

/-- Site loss alone uses no gate resets. This specialization identifies
the trajectory law with the paper's actual four-matching circuit. -/
def clean (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) : List (Pulse (Site L)) :=
  (lattice U hu).map (fun g => g.mark false)

theorem clean_law (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) :
    (run (clean U hu)).law = circuitBorn L d U := by
  funext x
  rw [run,clean,no_reset]
  simp [Ensemble.avg,Ensemble.start,lattice,bare,circuitBorn,circuitState,zipGates,
    Function.comp_def]

end
end Paper.RouteTableau
