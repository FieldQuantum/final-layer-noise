import Paper.EmpiricalGenerator

/-!
# Two-qubit Clifford actions. Normalizing four Pauli axes

A commutation-preserving map is determined by the images of the four
axes X₀, Z₀, X₁, Z₁. We normalize these images in order. Each word
fixes all the axes normalized in the previous steps.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator

open FinalLayer
noncomputable section

abbrev X₀ : PairLabel := (1,0)
abbrev Z₀ : PairLabel := (3,0)
abbrev X₁ : PairLabel := (0,1)
abbrev Z₁ : PairLabel := (0,3)

/-- A permutation of the two-qubit Paulis with their signs discarded.
Injectivity follows from the commutation relations. -/
abbrev Action := {f : PairLabel → PairLabel //
  ∀ a b, pairPhase (f a) (f b) = pairPhase a b}

def physical {U : Gate EdgeSpace} (hu : CliffordGate U) : Action :=
  ⟨forward U, fun a b => symplectic (forward_spec hu a) (forward_spec hu b)⟩

def run (gs : List Op) (a : PairLabel) : PairLabel :=
  gs.foldl (fun b g => act g b) a

theorem run_physical (gs : List Op) : run gs = forward (build gs) :=
  funext fun _ => (forward_build gs _).symm

theorem run_append (gs hs : List Op) (a : PairLabel) :
    run (gs ++ hs) a = run hs (run gs a) := by simp [run]

theorem run_reverse (gs : List Op) (a : PairLabel) : run gs.reverse (run gs a) = a := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons,run_append]
    change act g (run gs.reverse (run gs (act g a))) = _
    rw [ih,involutive]

def post (gs : List Op) (f : Action) : Action :=
  ⟨run gs ∘ f.1, by
    intro a b
    rw [Function.comp_apply,Function.comp_apply,run_physical]
    exact ((physical (clifford_build gs)).2 (f.1 a) (f.1 b)).trans (f.2 a b)⟩

def ident : Action := ⟨id,fun _ _ => rfl⟩

theorem post_inv (gs : List Op) (f : Action) : post gs.reverse (post gs f) = f := by
  apply Subtype.ext
  exact funext fun _ => run_reverse _ _

theorem inv_post (gs : List Op) (f : Action) : post gs (post gs.reverse f) = f := by
  simpa only [List.reverse_reverse] using post_inv gs.reverse f

/-- Reverse the roles of the two wires in a controlled-NOT. -/
def reversedCX : List Op := [.h0,.h1,.cx,.h0,.h1]

private def localX (h s : Op) (a : PLabel) : List Op :=
  if a = 2 then [s] else if a = 3 then [h] else []

def normX₀ (a : PairLabel) : List Op :=
  localX .h0 .s0 a.1 ++ localX .h1 .s1 a.2 ++
    (if a.1 = 0 then reversedCX else []) ++ (if a.2 = 0 then [] else [.cx])

def normZ₀ (a : PairLabel) : List Op :=
  (if a.1 = 2 then [.h0,.s0,.h0] else []) ++
    (if a.2 = 0 then [] else localX .h1 .s1 a.2 ++ [.h1] ++ reversedCX)

def normX₁ (a : PairLabel) : List Op := localX .h1 .s1 a.2

def normZ₁ (a : PairLabel) : List Op := if a.2 = 2 then [.h1,.s1,.h1] else []

abbrev ChoiceX₀ := {a : PairLabel // a ≠ (0,0)}
abbrev ChoiceZ₀ := {a : PairLabel // a.1 = 2 ∨ a.1 = 3}
abbrev ChoiceX₁ := {a : PairLabel // a.1 = 0 ∧ a.2 ≠ 0}
abbrev ChoiceZ₁ := {a : PairLabel // a.1 = 0 ∧ (a.2 = 2 ∨ a.2 = 3)}

theorem normX₀_spec : ∀ a : PairLabel, a ≠ (0,0) → run (normX₀ a) a = X₀ := by
  decide +kernel

theorem normZ₀_spec : ∀ a : PairLabel, (a.1 = 2 ∨ a.1 = 3) →
    run (normZ₀ a) X₀ = X₀ ∧ run (normZ₀ a) a = Z₀ := by
  decide +kernel

theorem normX₁_spec : ∀ a : PairLabel, a.1 = 0 ∧ a.2 ≠ 0 →
    run (normX₁ a) X₀ = X₀ ∧ run (normX₁ a) Z₀ = Z₀ ∧ run (normX₁ a) a = X₁ := by
  decide +kernel

theorem normZ₁_spec : ∀ a : PairLabel, a.1 = 0 ∧ (a.2 = 2 ∨ a.2 = 3) →
    run (normZ₁ a) X₀ = X₀ ∧ run (normZ₁ a) Z₀ = Z₀ ∧ run (normZ₁ a) X₁ = X₁ ∧
    run (normZ₁ a) a = Z₁ := by
  decide +kernel

theorem choices_card : Fintype.card ChoiceX₀ = 15 ∧ Fintype.card ChoiceZ₀ = 8 ∧
    Fintype.card ChoiceX₁ = 3 ∧ Fintype.card ChoiceZ₁ = 2 := by
  decide +kernel

private theorem left_axis (f : Action) (hX : f.1 X₀ = X₀) (hZ : f.1 Z₀ = Z₀)
    (a : PairLabel) : (f.1 a).1 = a.1 := by
  apply phase_ext
  · simpa [X₀, pairPhase, show ∀ a, phase a 0 = 1 by simp [phase]]
      using (show pairPhase (f.1 a) X₀ = pairPhase a X₀ by rw [← f.2 a X₀, hX])
  · simpa [Z₀, pairPhase, show ∀ a, phase a 0 = 1 by simp [phase]]
      using (show pairPhase (f.1 a) Z₀ = pairPhase a Z₀ by rw [← f.2 a Z₀, hZ])

theorem axes_ident (f : Action) (hX : f.1 X₀ = X₀) (hZ : f.1 Z₀ = Z₀)
    (hY : f.1 X₁ = X₁) (hW : f.1 Z₁ = Z₁) : f = ident := by
  apply Subtype.ext
  funext a
  apply Prod.ext (left_axis f hX hZ a)
  apply phase_ext
  · simpa [X₁,pairPhase,show ∀ a, phase a 0 = 1 by simp [phase]]
      using (show pairPhase (f.1 a) X₁ = pairPhase a X₁ by rw [← f.2 a X₁, hY])
  · simpa [Z₁,pairPhase,show ∀ a, phase a 0 = 1 by simp [phase]]
      using (show pairPhase (f.1 a) Z₁ = pairPhase a Z₁ by rw [← f.2 a Z₁, hW])

theorem first_X (f : Action) : f.1 X₀ ≠ (0,0) := by
  intro h
  have e := f.2 X₀ Z₀
  rw [h] at e
  simp +decide [pairPhase,phase,X₀,Z₀] at e
  norm_num at e

private theorem anti_X (a : PLabel) (h : phase a 1 = -1) : a = 2 ∨ a = 3 := by
  fin_cases a <;> simp +decide [phase] at * <;> norm_num at *

theorem first_Z (f : Action) (hX : f.1 X₀ = X₀) : (f.1 Z₀).1 = 2 ∨ (f.1 Z₀).1 = 3 := by
  apply anti_X
  have e := f.2 Z₀ X₀
  rw [hX] at e
  simpa +decide [pairPhase, X₀,Z₀,show ∀ a, phase a 0 = 1 by simp [phase],
    show phase 3 1 = -1 by simp +decide [phase]] using e

theorem last_X (f : Action) (hX : f.1 X₀ = X₀) (hZ : f.1 Z₀ = Z₀) :
    (f.1 X₁).1 = 0 ∧ (f.1 X₁).2 ≠ 0 := by
  have h0 : (f.1 X₁).1 = 0 := left_axis f hX hZ X₁
  refine ⟨h0,fun h => ?_⟩
  have e := f.2 X₁ Z₁
  simp only [pairPhase,h0,h] at e
  simp +decide [phase,X₁,Z₁] at e
  norm_num at e

theorem last_Z (f : Action) (hX : f.1 X₀ = X₀) (hZ : f.1 Z₀ = Z₀) (hY : f.1 X₁ = X₁) :
    (f.1 Z₁).1 = 0 ∧ ((f.1 Z₁).2 = 2 ∨ (f.1 Z₁).2 = 3) := by
  refine ⟨left_axis f hX hZ Z₁, anti_X _ ?_⟩
  have e := f.2 Z₁ X₁
  rw [hY] at e
  simpa +decide [pairPhase, X₁,Z₁,show ∀ a, phase a 0 = 1 by simp [phase],
    show phase 3 1 = -1 by simp +decide [phase]] using e

end
end Paper.Empirical.Binary.Generator
