import Paper.ProtocolWeightPrograms

/-!
# SM S10. A family of two-wire patch circuits

One wire has probability (1+t)/2 of returning zero and the other is
balanced. An ideal probability evaluator therefore gives the same value
on the two strings with first bit zero. The gates, list of instructions
and Born rule below are those of the patch model.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Circuit Paper.Empirical.Patch
noncomputable section

private def reflector (a b : ℝ) (h : a^2 + b^2 = 1) : Gate Qubit :=
  ⟨Matrix.of ![![(a : ℂ), b], ![(b : ℂ), -a]], Matrix.mem_unitaryGroup_iff.mpr (by
    have hh : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
        Matrix.one_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hh)⟩

private def gate (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Gate Qubit :=
  reflector (Real.sqrt ((1+t)/2)) (Real.sqrt ((1-t)/2)) (by
    rw [Real.sq_sqrt (by linarith [ht.1]), Real.sq_sqrt (by linarith [ht.2])]
    ring)

private def balanced := gate 0 (by norm_num)

private theorem amp (U W : Gate Qubit) (x : Config Bool) :
    applySingle true W (applySingle false U (ketZero Bool)) x =
      W.val (x true) 0 * U.val (x false) 0 := by
  simp [applySingle,ketZero,Fin.sum_univ_two,funext_iff,Bool.forall_bool]

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The second bit distinguishes two full output laws. -/
def output (R : Type) (b : Bool) : Outcome (fun _ : R => Bool) :=
  fun _ i => if i then b else false

/-- A circuit with one configurable first-wire probability per patch. -/
def program (t : R → ℝ) (ht : ∀ r, t r ∈ Set.Icc (-1 : ℝ) 1) :
    List (Instruction (fun _ : R => Bool)) :=
  ProtocolWeight.assemble (fun r => [.single false (gate (t r) (ht r)),.single true balanced])

theorem program_prob (t : R → ℝ) (ht : ∀ r, t r ∈ Set.Icc (-1 : ℝ) 1)
    (r : R) (b : Bool) :
    bornProb (patchState (program t ht) r) (output R b r) = (1 + t r) / 4 := by
  rw [program,ProtocolWeight.patch_assemble]
  simp only [List.foldl_cons,List.foldl_nil,action,bornProb,amp,norm_mul,mul_pow]
  have hp : 0 ≤ (1 + t r)/2 := by linarith [(ht r).1]
  have nrm {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx]
  have hb : ‖balanced.val (boolToQubit b) 0‖ ^ 2 = (1:ℝ)/2 := by
    cases b
    · exact (nrm (x := (1+0)/2) (by norm_num)).trans (by norm_num)
    · exact (nrm (x := (1-0)/2) (by norm_num)).trans (by norm_num)
  change ‖balanced.val (boolToQubit b) 0‖ ^ 2 * ‖(Real.sqrt ((1+t r)/2) : ℂ)‖ ^ 2 = _
  rw [hb,nrm hp]
  ring

end
end Paper.ReleasePatch
