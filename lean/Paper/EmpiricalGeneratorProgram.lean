import Paper.EmpiricalGeneratorKey

/-!
# Compiling the replay's deferred row permutation

Compile a gate sequence to an ordered list of XORs on physical slots and
a final permutation. This is valid for rows of any type with a binary
addition, in particular bit vectors of arbitrary length. A running
permutation maps each logical lane to its current physical slot.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator
noncomputable section

abbrev Lane := Fin 4

structure Program where
  perm : Equiv.Perm Lane
  xors : List (Lane × Lane)

namespace Program

def empty : Program := ⟨Equiv.refl _,[]⟩

def swap (p : Program) (i j : Lane) : Program :=
  ⟨(Equiv.swap i j).trans p.perm,p.xors⟩

def add (p : Program) (i j : Lane) : Program :=
  ⟨p.perm,p.xors ++ [(p.perm i,p.perm j)]⟩

def emit (p : Program) : Op → Program
  | .h0 => p.swap 0 2
  | .h1 => p.swap 1 3
  | .s0 => p.add 2 0
  | .s1 => p.add 3 1
  | .cx => (p.add 1 0).add 2 3

def compile (gs : List Op) : Program := gs.foldl emit empty

variable {α : Type} (plus : α → α → α)

def accumulate (r : Lane → α) (ij : Lane × Lane) : Lane → α :=
  Function.update r ij.1 (plus (r ij.1) (r ij.2))

def execute (p : Program) (r : Lane → α) : Lane → α :=
  (p.xors.foldl (accumulate plus) r) ∘ p.perm

theorem execute_add (p : Program) (r : Lane → α) (i j k : Lane) :
    execute plus (p.add i j) r k =
      if k = i then plus (execute plus p r i) (execute plus p r j) else execute plus p r k := by
  simp only [execute,add,Function.comp_apply,List.foldl_append,List.foldl_cons,List.foldl_nil,
    accumulate,Function.update_apply,p.perm.injective.eq_iff]

theorem execute_swap (p : Program) (r : Lane → α) (i j k : Lane) :
    execute plus (p.swap i j) r k = execute plus p r (Equiv.swap i j k) := rfl

def values (r : Lane → α) : Four α := (r 0,r 1,r 2,r 3)

theorem execute_emit (p : Program) (r : Lane → α) (g : Op) :
    values (execute plus (p.emit g) r) = updateWith plus g (values (execute plus p r)) := by
  cases g <;> simp +decide [emit,values,execute_add,execute_swap,Equiv.swap_apply_def,updateWith]

theorem execute_compile (gs : List Op) (r : Lane → α) :
    values (execute plus (compile gs) r) =
      gs.foldl (fun m g => updateWith plus g m) (values r) := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    have e : compile (gs ++ [g]) = (compile gs).emit g := by simp [compile]
    rw [e, execute_emit, ih,List.foldl_append]
    rfl

theorem execute_quad (gs : List Op) (r : Lane → F) :
    values (execute (· + ·) (compile gs) r) = applyOps gs (values r) := by
  have h : (fun (m : Four F) g => updateWith (· + ·) g m) =
      (fun m g => update g m) := by
    funext m g
    cases g <;> rfl
  rw [execute_compile,h]
  rfl

theorem execute_key (gs : List Op) :
    pack (values (execute (· ^^^ ·) (compile gs) ![1,2,4,8])) = code gs := by
  rw [execute_compile]
  rfl

end Program
end
end Paper.Empirical.Binary.Generator
