import Paper.EmpiricalWindow

/-!
# SM S9. Exact factorization after deleting inter-patch gates

The qubit register is a disjoint union of arbitrary finite patches.
Single-wire and two-wire gates may be interleaved across patches in any
order. The result therefore also covers all fixed unitary fault records.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch

open Finset FinalLayer Paper.Circuit
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]

abbrev Pieces (V : R → Type) := ∀ r, State (V r)

def part {X : Type} (x : (Σ r, V r) → X) (r : R) : V r → X := fun i => x ⟨r,i⟩

def tensor (Ψ : Pieces V) : State (Σ r, V r) := fun x => ∏ r, Ψ r (part x r)

private def outside (Ψ : Pieces V) (r : R) (x : Config (Σ r, V r)) : ℂ :=
  ∏ s ∈ univ.erase r, Ψ s (part x s)

omit [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] in
private theorem split (Ψ : Pieces V) (r : R) (x : Config (Σ r, V r)) :
    tensor Ψ x = outside Ψ r x * Ψ r (part x r) :=
  (prod_erase_mul _ _ (mem_univ r)).symm

omit [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] in
private theorem outside_patch (Ψ : Pieces V) (r : R) (ψ : State (V r))
    (x : Config (Σ r, V r)) : outside (Function.update Ψ r ψ) r x = outside Ψ r x := by
  refine prod_congr rfl fun s hs => ?_
  rw [Function.update_of_ne (mem_erase.mp hs).1]

omit [∀ r, Fintype (V r)] in
private theorem outside_wire (Ψ : Pieces V) (r : R) (i : V r)
    (x : Config (Σ r, V r)) (a : Qubit) :
    outside Ψ r (Function.update x ⟨r,i⟩ a) = outside Ψ r x := by
  refine prod_congr rfl fun s hs => ?_
  congr 1
  funext j
  have h : (⟨s,j⟩ : Σ r, V r) ≠ ⟨r,i⟩ := fun he =>
    (mem_erase.mp hs).1 (congrArg Sigma.fst he)
  exact Function.update_of_ne h _ _

omit [Fintype R] [∀ r, Fintype (V r)] in
private theorem part_wire (r : R) (i : V r) (x : Config (Σ r, V r)) (a : Qubit) :
    part (Function.update x ⟨r,i⟩ a) r = Function.update (part x r) i a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [part]
  have hj : (⟨r,j⟩ : Σ r, V r) ≠ ⟨r,i⟩ := by simpa using h
  simp [part,h,hj]

omit [∀ r, Fintype (V r)] in
theorem single (Ψ : Pieces V) (r : R) (i : V r) (U : Gate Qubit) :
    applySingle ⟨r,i⟩ U (tensor Ψ) =
      tensor (Function.update Ψ r (applySingle i U (Ψ r))) := by
  funext x
  rw [applySingle, split _ r, outside_patch, Function.update_self, applySingle, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [split Ψ r, outside_wire, part_wire]
  exact mul_left_comm _ _ _

omit [∀ r, Fintype (V r)] in
theorem pair (Ψ : Pieces V) (r : R) (i j : V r) (U : Gate EdgeSpace) :
    applyGate (⟨r,i⟩,⟨r,j⟩) U (tensor Ψ) =
      tensor (Function.update Ψ r (applyGate (i,j) U (Ψ r))) := by
  funext x
  rw [applyGate, split _ r, outside_patch, Function.update_self, applyGate, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [split Ψ r, outside_wire, outside_wire, part_wire, part_wire]
  exact mul_left_comm _ _ _

theorem zero : tensor (fun r => ketZero (V r)) = ketZero (Σ r, V r) := by
  funext x
  simp only [tensor,ketZero,prod_boole,mem_univ,forall_const]
  have h : (∀ r, part x r = fun _ => (0 : Qubit)) ↔ x = fun _ => (0 : Qubit) := by
    constructor
    · intro h
      funext ⟨r,i⟩
      exact congrFun (h r) i
    · rintro rfl r
      rfl
  simp only [h]

inductive Local (X : Type)
  | single (i : X) (U : Gate Qubit)
  | pair (i j : X) (proper : i ≠ j) (U : Gate EdgeSpace)

def action {X : Type} [DecidableEq X] (ψ : State X) : Local X → State X
  | .single i U => applySingle i U ψ
  | .pair i j _ U => applyGate (i,j) U ψ

abbrev Instruction (V : R → Type) := Σ r, Local (V r)

def together (ψ : State (Σ r, V r)) : Instruction V → State (Σ r, V r)
  | ⟨r,.single i U⟩ => applySingle ⟨r,i⟩ U ψ
  | ⟨r,.pair i j _ U⟩ => applyGate (⟨r,i⟩,⟨r,j⟩) U ψ

def separate (Ψ : Pieces V) (g : Instruction V) : Pieces V :=
  Function.update Ψ g.1 (action (Ψ g.1) g.2)

omit [∀ r, Fintype (V r)] in
theorem step (Ψ : Pieces V) (g : Instruction V) :
    together (tensor Ψ) g = tensor (separate Ψ g) := by
  obtain ⟨r,g⟩ := g
  cases g with
  | single i U => exact single Ψ r i U
  | pair i j _ U => exact pair Ψ r i j U

omit [∀ r, Fintype (V r)] in
theorem factor (gs : List (Instruction V)) (Ψ : Pieces V) :
    gs.foldl together (tensor Ψ) = tensor (gs.foldl separate Ψ) := by
  induction gs generalizing Ψ with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons,step,ih,List.foldl_cons]

def restrict (r : R) (g : Instruction V) : Option (Local (V r)) :=
  if h : g.1 = r then some (h ▸ g.2) else none

omit [Fintype R] [∀ r, Fintype (V r)] in
theorem filtered (r : R) (gs : List (Instruction V)) (Ψ : Pieces V) :
    gs.foldl separate Ψ r = (gs.filterMap (restrict r)).foldl action (Ψ r) := by
  induction gs generalizing Ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons]
    by_cases h : g.1 = r
    · subst r
      simp [restrict,separate]
    · simp [restrict,separate,h,Ne.symm h]

omit [Fintype R] [DecidableEq R] [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] in
theorem local_norm {X : Type} [Fintype X] [DecidableEq X] (gs : List (Local X)) (ψ : State X) :
    normSqState (gs.foldl action ψ) = normSqState ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih]
    cases g with
    | single i U => exact applySingle_normSq i U ψ
    | pair i j h U => exact applyGate_normSq (e := (i,j)) h U ψ

def patchState (gs : List (Instruction V)) (r : R) : State (V r) :=
  (gs.filterMap (restrict r)).foldl action (ketZero (V r))

omit [Fintype R] in
theorem patch_sum (gs : List (Instruction V)) (r : R) :
    ∑ x, bornProb (patchState gs r) x = 1 := by
  apply bornProb_sum
  rw [patchState,local_norm,ketZero_normSq]

theorem full_state (gs : List (Instruction V)) :
    gs.foldl together (ketZero (Σ r, V r)) = tensor (patchState gs) := by
  rw [← zero,factor]
  exact congrArg tensor (funext fun r => filtered r gs _)

/-- The full output probability for any (possibly unequal) patch sizes. -/
theorem born_product (gs : List (Instruction V)) (x : (Σ r, V r) → Bool) :
    bornProb (gs.foldl together (ketZero (Σ r, V r))) x =
      ∏ r, bornProb (patchState gs r) (part x r) := by
  rw [full_state]
  simp only [bornProb,tensor,norm_prod,← prod_pow]
  rfl

end
end Paper.Empirical.Patch
