import Paper.EmpiricalTrajectory

/-!
# Figure 4. Independent nonidentity faults and independent reset flags

This is a finite probability identity for every individual circuit and
every output bit string. A Pauli fault of probability p after each gate,
uniform among the fifteen nonidentity labels, gives the exact average of
the mixed trajectories with independent reset probability 16p/15.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.ObservableMean Paper.Circuit
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

structure Operation (V : Type) where
  edge : V × V
  proper : edge.1 ≠ edge.2
  U : Gate EdgeSpace
  clifford : CliffordGate U

def Operation.mark (g : Operation V) (flag : Bool) : Pulse V :=
  ⟨g.edge, g.proper, g.U, flag, fun _ => g.clifford⟩

def marked : (gs : List (Operation V)) → (Fin gs.length → Bool) → List (Pulse V)
  | [], _ => []
  | g :: gs, b => g.mark (b (0 : Fin (gs.length+1))) :: marked gs (fun i => b i.succ)

def flagWeight (p : ℝ) {n : ℕ} (b : Fin n → Bool) : ℝ :=
  iid (fun z => if z then 16*p/15 else 1 - 16*p/15) b

theorem flag_sum (p : ℝ) (n : ℕ) : ∑ b : Fin n → Bool, flagWeight p b = 1 := by
  apply iid_sum
  simp [Fintype.sum_bool]

theorem flag_nonneg {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) (15/16)) {n : ℕ}
    (b : Fin n → Bool) : 0 ≤ flagWeight p b := by
  apply iid_nonneg
  intro z
  obtain ⟨hp,hq⟩ := h
  have h0 : 0 ≤ 16*p/15 := by positivity
  have h1 : 16*p/15 ≤ 1 := by linarith
  split
  · exact h0
  · exact sub_nonneg.mpr h1

theorem flag_cons (p : ℝ) {n : ℕ} (b : Fin n → Bool) (z : Bool) :
    flagWeight p (Fin.consEquiv (fun _ : Fin (n+1) => Bool) (z,b)) =
      (if z then 16*p/15 else 1 - 16*p/15) * flagWeight p b := by
  simp [flagWeight,iid,Fin.prod_univ_succ,Fin.consEquiv_apply]

/-- Born probabilities under an independent Pauli fault after every gate. -/
def noisy (p : ℝ) : List (Operation V) → State V → (V → Bool) → ℝ
  | [], ψ => bornProb ψ
  | g :: gs, ψ =>
    let φ := applyGate g.edge g.U ψ
    fun x => (1-p) * noisy p gs φ x +
      p/15 * ∑ a ∈ univ.erase ((0,0) : PairLabel),
        noisy p gs (applyGate g.edge (faultGate a) φ) x

def Ensemble.avg (μ : Ensemble V) (f : State V → ℝ) : ℝ := ∑ i, μ.w i * f (μ.ψ i)

theorem fault_zero : faultGate (0,0) = 1 := Subtype.ext pauli2_zero

theorem faults_avg (p : ℝ) (μ : Ensemble V) (g : Operation V) (f : State V → ℝ) :
    (16*p/15) * (advance μ (g.mark true)).avg f +
      (1-16*p/15) * (advance μ (g.mark false)).avg f =
    μ.avg (fun ψ =>
      let φ := applyGate g.edge g.U ψ
      (1-p) * f φ + p/15 * ∑ a ∈ univ.erase ((0,0) : PairLabel),
        f (applyGate g.edge (faultGate a) φ)) := by
  rw [show advance μ (g.mark true) = (μ.gate g.proper g.U).twirl g.proper from rfl,
    show advance μ (g.mark false) = μ.gate g.proper g.U from rfl]
  simp only [Ensemble.avg,Ensemble.twirl,Ensemble.gate]
  rw [Fintype.sum_prod_type,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← mul_sum, ← sum_erase_add _ _ (mem_univ ((0,0) : PairLabel)),fault_zero,
    applyGate_one]
  ring

theorem flags_average (p : ℝ) (gs : List (Operation V)) (μ : Ensemble V) (x : V → Bool) :
    (∑ b : Fin gs.length → Bool, flagWeight p b *
      ((marked gs b).foldl advance μ).law x) = μ.avg (fun ψ => noisy p gs ψ x) := by
  induction gs generalizing μ with
  | nil =>
    simp only [List.length_nil, marked,List.foldl_nil,noisy]
    simp [flagWeight,iid, Ensemble.law,Ensemble.avg]
  | cons g gs ih =>
    change (∑ b : Fin (gs.length+1) → Bool, flagWeight p b *
      ((marked (g :: gs) b).foldl advance μ).law x) = _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (gs.length+1) => Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [flag_cons]
    simp only [Fin.consEquiv_apply,marked,Fin.cons_zero,Fin.cons_succ,
      List.foldl_cons,↓reduceIte,Bool.false_eq_true,mul_assoc,← mul_sum,ih]
    exact faults_avg p μ g (fun ψ => noisy p gs ψ x)

theorem noisy_eq_flags (p : ℝ) (gs : List (Operation V)) :
    noisy p gs (ketZero V) =
      push (flagWeight p) (fun b : Fin gs.length → Bool => (run (marked gs b)).law) := by
  funext x
  simpa only [push,run,Ensemble.avg,Ensemble.start,Fintype.sum_unique,one_mul] using
    (flags_average p gs (Ensemble.start V) x).symm

theorem noisy_nonneg {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) (15/16))
    (gs : List (Operation V)) (x : V → Bool) : 0 ≤ noisy p gs (ketZero V) x := by
  rw [noisy_eq_flags]
  exact sum_nonneg fun b _ => mul_nonneg (flag_nonneg h b) ((run (marked gs b)).law_nonneg x)

theorem noisy_sum (p : ℝ) (gs : List (Operation V)) :
    ∑ x, noisy p gs (ketZero V) x = 1 := by
  rw [noisy_eq_flags]
  unfold push
  rw [sum_comm]
  simp only [← mul_sum,Ensemble.law_sum,mul_one,flag_sum]

end
end Paper.Empirical.Binary
