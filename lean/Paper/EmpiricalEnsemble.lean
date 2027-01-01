import Paper.EmpiricalTransport
import Paper.EmpiricalFault

/-!
# Figure 4. Hidden Pauli faults in fixed replacement trajectories

For each fixed set of replacement events we average over the sixteen
Paulis at every replaced pair. We prove that the signed Pauli moments
whose test acts on a replaced site vanish and that all other moments
pass through unchanged. This calculation permits arbitrary prior
entanglement and any sequence of earlier replacement events.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.AllToAll
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

theorem phase_sum (a : PLabel) :
    ∑ b : PLabel, phase b a = if a = 0 then 4 else 0 := by
  fin_cases a <;> rw [Fin.sum_univ_four] <;> simp +decide [phase]
  norm_num

theorem pairPhase_sum (a : PairLabel) :
    ∑ b : PairLabel, pairPhase b a = if a = (0,0) then 16 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [pairPhase, ← mul_sum, ← sum_mul, phase_sum]
  obtain ⟨x,y⟩ := a
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> norm_num [hx,hy]

theorem fault_moment (ψ : State V) {e : V × V} (he : e.1 ≠ e.2)
    (p : Word V) (a : PairLabel) :
    moment (applyGate e (faultGate a) ψ) p = pairPhase a (readPair p e) * moment ψ p := by
  have h : conjugate (faultGate a) (pauli2 (readPair p e)) =
      pairPhase a (readPair p e) • pauli2 (readPair p e) := by
    simp only [conjugate,faultGate,pauli2_star,pairPhase_eq]
  rw [moment_transport ψ he p h, write_read p p e (fun _ _ => rfl)]

theorem idle_moment (ψ : State V) {e : V × V} (he : e.1 ≠ e.2)
    (U : Gate EdgeSpace) (p : Word V) (h : readPair p e = (0,0)) :
    moment (applyGate e U ψ) p = moment ψ p := by
  have hc : conjugate U (pauli2 (readPair p e)) = (1 : ℝ) • pauli2 (readPair p e) := by
    rw [h, pauli2_zero, conjugate, mul_one, (unitary.mem_iff.mp U.prop).1, one_smul]
  rw [moment_transport ψ he p hc, write_read p p e (fun _ _ => rfl), one_mul]

/-- Finite mixture over the unobserved Pauli choices. -/
structure Ensemble (V : Type) [DecidableEq V] [Fintype V] where
  I : Type
  [finite : Fintype I]
  ψ : I → State V
  w : I → ℝ
  normalized : ∀ i, normSqState (ψ i) = 1
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

attribute [instance] Ensemble.finite

namespace Ensemble

def start (V : Type) [DecidableEq V] [Fintype V] : Ensemble V where
  I := Unit
  ψ _ := ketZero V
  w _ := 1
  normalized _ := ketZero_normSq V
  nonneg _ := zero_le_one
  total := by simp

variable (μ : Ensemble V)

def law (x : V → Bool) : ℝ := ∑ i, μ.w i * bornProb (μ.ψ i) x

theorem law_nonneg (x : V → Bool) : 0 ≤ μ.law x :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (bornProb_nonneg _ _)

theorem law_sum : ∑ x, μ.law x = 1 := by
  unfold law
  rw [sum_comm]
  simp only [← mul_sum, bornProb_sum _ (μ.normalized _), mul_one, μ.total]

def coeff (p : Word V) : ℝ := ∑ i, μ.w i * moment (μ.ψ i) p

theorem coeff_Z (A : Finset V) : μ.coeff (wordZ A) = walsh μ.law A := by
  simp only [coeff, moment_Z, walsh, law, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem start_coeff (p : Word V) : (start V).coeff p = moment (ketZero V) p := by
  simp [coeff,start]

variable {e : V × V}

def gate (he : e.1 ≠ e.2) (U : Gate EdgeSpace) : Ensemble V where
  I := μ.I
  ψ i := applyGate e U (μ.ψ i)
  w := μ.w
  normalized i := by rw [applyGate_normSq he, μ.normalized]
  nonneg := μ.nonneg
  total := μ.total

theorem gate_coeff (he : e.1 ≠ e.2) {U : Gate EdgeSpace} (p : Word V)
    {b : PairLabel} {c : ℝ} (h : conjugate U (pauli2 (readPair p e)) = c • pauli2 b) :
    (μ.gate he U).coeff p = c * μ.coeff (writePair p e b) := by
  simp only [coeff,gate,moment_transport _ he p h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem gate_sq (he : e.1 ≠ e.2) {U : Gate EdgeSpace} (hu : CliffordGate U) (p : Word V) :
    (μ.gate he U).coeff p ^ 2 = μ.coeff (writePair p e (backward U (readPair p e))) ^ 2 := by
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, c^2 = 1 ∧ conjugate U (pauli2 (readPair p e)) =
      c • pauli2 (backward U (readPair p e)) := by
    rcases backward_spec hu (readPair p e) with h | h
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using h⟩
  rw [gate_coeff μ he p h,mul_pow,hc,one_mul]

/-- Uniform Pauli twirl on the addressed pair. -/
def twirl (he : e.1 ≠ e.2) : Ensemble V where
  I := μ.I × PairLabel
  ψ i := applyGate e (faultGate i.2) (μ.ψ i.1)
  w i := μ.w i.1 / 16
  normalized i := by rw [applyGate_normSq he, μ.normalized]
  nonneg i := div_nonneg (μ.nonneg _) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type]
    simp [PairLabel,PLabel,← sum_div, ← mul_sum, μ.total]

theorem twirl_coeff (he : e.1 ≠ e.2) (p : Word V) :
    (μ.twirl he).coeff p = if readPair p e = (0,0) then μ.coeff p else 0 := by
  simp only [coeff,twirl]
  rw [Fintype.sum_prod_type]
  simp only [fault_moment _ he,← mul_sum,← sum_mul,
    pairPhase_sum]
  split
  · refine sum_congr rfl fun i _ => ?_
    ring
  · simp

theorem gate_twirl (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (p : Word V) :
    ((μ.gate he U).twirl he).coeff p =
      if readPair p e = (0,0) then μ.coeff p else 0 := by
  rw [twirl_coeff]
  split
  · rename_i h
    simp only [coeff, gate, idle_moment _ he U p h]
  · rfl

end Ensemble

end
end Paper.Empirical.Binary
