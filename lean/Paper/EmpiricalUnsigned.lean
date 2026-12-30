import Paper.EmpiricalPhysical
import Paper.EmpiricalGeneratorCount

/-!
# Figure 4. Sampling unsigned Clifford actions

The statistic uses only the X/Z update at each gate. The full mixed
output law may depend on signs. We prove invariance of the measured
upper bound, allowing any representative of each unsigned action.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.Empirical.Suffix
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {L : ℕ}

def Same (g h : Pulse V) : Prop :=
  g.edge = h.edge ∧ g.reset = h.reset ∧ (g.reset = false → forward g.U = forward h.U)

omit [Fintype V] in
theorem same_update {g h : Pulse V} (e : Same g h) (M : List (Word V)) :
    update M g = update M h := by
  obtain ⟨he,hb,hf⟩ := e
  cases hz : g.reset
  · simp [update,he,← hb,hz,frameStep,hf hz]
  · simp [update,he,← hb,hz]

omit [Fintype V] in
theorem same_fold {gs hs : List (Pulse V)} (h : List.Forall₂ Same gs hs)
    (M : List (Word V)) : gs.foldl update M = hs.foldl update M := by
  induction h generalizing M with
  | nil => rfl
  | cons g _ ih => rw [List.foldl_cons,List.foldl_cons,same_update g,ih]

theorem same_columns {gs hs : List (Pulse V)} (h : List.Forall₂ Same gs hs) :
    columns gs = columns hs := same_fold h (seed V)

/-- The lemma concerns the reported statistic and allows distinct output signs. -/
theorem unsigned_observable {gs hs : List (Pulse (Site L))} (h : List.Forall₂ Same gs hs)
    (S : Finset (Site L)) (w : ℕ) : observable gs S w = observable hs S w := by
  let f := fun M : List (Word (Site L)) =>
    (hits (fun j => xBits (M.get j)) (univ \ S) w : ℝ) / 2
  exact congrArg f (same_columns h)

def asAction (U : Gate EdgeSpace) (hu : CliffordGate U) : Generator.Action :=
  Generator.physical hu

def representative (a : Generator.Action) : Gate EdgeSpace :=
  Generator.build (Generator.generated a).choose

theorem representative_clifford (a : Generator.Action) : CliffordGate (representative a) :=
  Generator.clifford_build _

theorem representative_forward (a : Generator.Action) : forward (representative a) = a.1 :=
  (Generator.run_physical _).symm.trans (Generator.generated a).choose_spec

def unsigned (g : Operation V) : Operation V :=
  ⟨g.edge,g.proper,representative (asAction g.U g.clifford),representative_clifford _⟩

omit [DecidableEq V] [Fintype V] in
theorem unsigned_forward (g : Operation V) : forward (unsigned g).U = forward g.U :=
  representative_forward _

omit [DecidableEq V] [Fintype V] in
theorem marked_same (gs : List (Operation V)) (b : Fin gs.length → Bool) :
    List.Forall₂ Same (marked gs b)
      (marked (gs.map unsigned) (fun i => b (Fin.cast (by simp) i))) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    apply List.Forall₂.cons
    · exact ⟨rfl,rfl,fun _ => (unsigned_forward g).symm⟩
    exact ih (fun i => b i.succ)

theorem unsigned_population (p q : ℝ) (w : ℕ) (gs : List (Operation (Site L))) :
    population p q w gs = population p q w (gs.map unsigned) := by
  have hlen : (gs.map unsigned).length = gs.length := by simp
  let e := Fin.castOrderIso hlen
  let r := Equiv.arrowCongr e.toEquiv (Equiv.refl Bool)
  unfold population
  rw [← Equiv.sum_comp r]
  refine sum_congr rfl fun b _ => ?_
  have hw : flagWeight p (r b) = flagWeight p b := by
    unfold flagWeight Paper.ObservableMean.iid
    apply Fintype.prod_equiv e.toEquiv.symm
    intro i
    rfl
  rw [hw]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [unsigned_observable (marked_same gs (r b))]
  have hb : (fun i => r b (Fin.cast hlen i)) = b := by
    funext i
    exact congrArg b (show e.toEquiv.symm (e.toEquiv i) = i by simp)
  rw [hb]

end
end Paper.Empirical.Binary
