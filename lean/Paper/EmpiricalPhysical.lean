import Paper.EmpiricalPauliPath
import Paper.Heterogeneous

/-!
# Figure 4. Global TV bound with gate faults and readout flips

The target distribution uses independent uniform nonidentity Pauli faults
and independent classical bit flips. The sampler first chooses reset flags,
then draws a readout mask, samples the retained mixed law by the concrete
window sweep, and fills each erased bit fairly. The upper bound is the
population mean of the integer returned by binary elimination divided by
two. Finite Monte Carlo averages estimate this mean.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical.Suffix Paper.Heterogeneous
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {L d : ℕ}

def flips (q : ℝ) (x y : V → Bool) : ℝ :=
  ∏ i, if x i = y i then 1-q else q

omit [DecidableEq V] in
theorem flips_eq (q : ℝ) :
    flips (V := V) q = productKernel (fun _ => 2*q) (fun _ => 1/2) := by
  funext x y
  refine prod_congr rfl fun i _ => ?_
  generalize x i = a
  generalize y i = b
  cases a <;> cases b <;> simp [localKernel,bit] <;> ring

/-- Exact physical output law. -/
def target (p q : ℝ) (gs : List (Operation V)) :=
  push (noisy p gs (ketZero V)) (flips q)

theorem target_flags (p q : ℝ) (gs : List (Operation V)) :
    target p q gs =
      push (flagWeight p) (fun b : Fin gs.length → Bool =>
        push (run (marked gs b)).law (flips q)) := by
  rw [target,noisy_eq_flags]
  funext y
  simp only [push, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def filled (q : ℝ) (w : ℕ) (ν : Ensemble (Site L)) :=
  maskedLaw (2*q) (fun _ => 2*q) (fun _ => 1/2) (fun T => rowSampler ν.law T w)

def sampler (p q : ℝ) (w : ℕ) (gs : List (Operation (Site L))) :=
  push (flagWeight p) (fun b : Fin gs.length → Bool => filled q w (run (marked gs b)))

def observable (gs : List (Pulse (Site L))) (S : Finset (Site L)) (w : ℕ) : ℝ :=
  (hits (table gs) (univ \ S) w : ℝ) / 2

def population (p q : ℝ) (w : ℕ) (gs : List (Operation (Site L))) : ℝ :=
  ∑ b : Fin gs.length → Bool, flagWeight p b *
    ∑ S : Finset (Site L), maskWeight (2*q) S * observable (marked gs b) S w

theorem filled_bound {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (w : ℕ) (gs : List (Pulse (Site L))) :
    tv (push (run gs).law (flips q)) (filled q w (run gs)) ≤
      ∑ S : Finset (Site L), maskWeight (2*q) S * observable gs S w := by
  have h : 2*q ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  rw [flips_eq,filled]
  apply (common_mask_tv h (fun _ => le_rfl) (fun _ => h.2) (fun _ => by
    norm_num [Set.mem_Icc]) _ _).trans
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ?_
  · rw [observable,← run_hits]
    exact row_tv_bit_bound (run gs).law_nonneg (run gs).law_sum _ _
  · exact mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)

/-- No assertion of sharpness or necessity is implicit in this inequality. -/
theorem physical_bound {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (15/16))
    (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) (w : ℕ) (gs : List (Operation (Site L))) :
    tv (target p q gs) (sampler p q w gs) ≤ population p q w gs := by
  rw [target_flags,sampler]
  apply (tv_mix (flag_nonneg hp) _ _).trans
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (filled_bound hq w _) (flag_nonneg hp b)

def lattice (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) : List (Operation (Site L)) :=
  (List.finRange (circuitEdges L d).length).map fun j =>
    ⟨(circuitEdges L d).get j,(circuitEdges_proper (List.get_mem _ j)).1,U j,hu j⟩

def bare (g : Operation V) : V × V × Gate EdgeSpace := (g.edge.1,g.edge.2,g.U)

omit [Fintype V] in
theorem noisy_zero (gs : List (Operation V)) (ψ : State V) :
    noisy 0 gs ψ = bornProb (applyGateList (gs.map bare) ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    funext y
    simp [noisy,ih,applyGateList,bare]

theorem target_readout (q : ℝ) (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) :
    target 0 q (lattice U hu) = push (circuitBorn L d U) (flips q) := by
  rw [target,noisy_zero]
  simp [lattice,bare,circuitBorn,circuitState,zipGates,Function.comp_def]

/-- The depth and window used in Figure 4, covering both the equal-rate
and the readout-only experiment. -/
theorem figure_four {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (U : Fin (circuitEdges L 10).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) :
    let gs := lattice U hu
    tv (target p p gs) (sampler p p 8 gs) ≤ population p p 8 gs ∧
    tv (push (circuitBorn L 10 U) (flips p)) (sampler 0 p 8 gs) ≤ population 0 p 8 gs := by
  intro gs
  refine ⟨physical_bound ⟨hp.1, hp.2.trans (by norm_num)⟩ hp 8 gs,?_⟩
  rw [← target_readout p U hu]
  exact physical_bound (by norm_num [Set.mem_Icc]) hp 8 gs

end
end Paper.Empirical.Binary
