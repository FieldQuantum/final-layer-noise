import Paper.Seeded.PrecisionBounds

/-!
# Invariance of the exact circuit under independent gate phases

In the change of Haar ensemble between U(4) and SU(4), each gate may
acquire a different scalar of modulus one. The scalar on the final state
is their product. This comparison is made before encoding the gates.
Rounding individual matrix entries need not preserve phase equivalence.
-/

set_option autoImplicit false
namespace Paper.Seeded.PhaseCircuit

open Finset FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete Paper.Seeded.FinitePrecision

noncomputable section

/-- Two gate arrays differ only by phases, one for each gate occurrence. -/
def SamePhase {ι : Type} (U V : ι → Gate EdgeSpace) : Prop :=
  ∀ j, ∃ z : ℂ, ‖z‖ = 1 ∧ (V j).val = z • (U j).val

private theorem gate_step {W : Type} [DecidableEq W] (e : W × W)
    {U V : Gate EdgeSpace} {z : ℂ} (h : V.val = z • U.val) (a : ℂ) (ψ : State W) :
    applyGate e V (a • ψ) = (z * a) • applyGate e U ψ := by
  funext x
  simp only [applyGate, h, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro b _
  ring

/-- Track the incoming scalar through a list of gate indices in circuit order. -/
private theorem list_step {W ι : Type} [DecidableEq W] (e : ι → W × W)
    {U V : ι → Gate EdgeSpace} {z : ι → ℂ} (h : ∀ j, (V j).val = z j • (U j).val)
    (ks : List ι) (a : ℂ) (ψ : State W) :
    applyGateList (ks.map fun k => ((e k).1, (e k).2, V k)) (a • ψ) =
      ((ks.map z).prod * a) •
        applyGateList (ks.map fun k => ((e k).1, (e k).2, U k)) ψ := by
  induction ks generalizing a ψ with
  | nil => simp [applyGateList]
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, applyGateList, List.foldl_cons] at ih ⊢
    rw [gate_step _ (h j), ih, mul_left_comm, mul_assoc]

variable {L d : ℕ} {U V : Fin (circuitEdges L d).length → Gate EdgeSpace}

/-- The exact global phase is the product over the actual scheduled gates. -/
theorem state_eq_of_phases {z : Fin (circuitEdges L d).length → ℂ}
    (h : ∀ j, (V j).val = z j • (U j).val) :
    circuitState L d V = (∏ j, z j) • circuitState L d U := by
  have he := list_step (circuitEdges L d).get h
    (List.finRange (circuitEdges L d).length) 1 (ketZero (Site L))
  rw [one_smul, mul_one, ← List.prod_toFinset z (List.nodup_finRange _),
    List.toFinset_finRange] at he
  exact he

theorem state_eq (h : SamePhase U V) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ circuitState L d V = z • circuitState L d U := by
  choose z hz he using h
  exact ⟨∏ j, z j, by simp [norm_prod, hz], state_eq_of_phases he⟩

theorem born_eq (h : SamePhase U V) : circuitBorn L d V = circuitBorn L d U := by
  obtain ⟨z,hz,he⟩ := state_eq h
  funext x
  simp only [circuitBorn, bornProb, he, Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]

/-- Fixed left factors, in particular the output rotations, commute with the phases. -/
theorem SamePhase.mul_left {ι : Type} {A B : ι → Gate EdgeSpace}
    (h : SamePhase A B) (F : ι → Gate EdgeSpace) :
    SamePhase (fun j => F j * A j) (fun j => F j * B j) := by
  intro j
  obtain ⟨z,hz,he⟩ := h j
  refine ⟨z,hz,?_⟩
  simp only [Submonoid.coe_mul, he, Matrix.mul_smul]

/-- Rotation in the actual readout model, including the untouched-wire fallback. -/
theorem rotated_phase (N : QubitChannel) (h : SamePhase U V) :
    SamePhase (rotated N U) (rotated N V) := by
  unfold FinitePrecision.rotated
  split
  · exact h.mul_left _
  · exact h

theorem rotated_born_eq (N : QubitChannel) (h : SamePhase U V) :
    circuitBorn L d (rotated N V) = circuitBorn L d (rotated N U) :=
  born_eq (rotated_phase N h)

/-- A global phase cancels between the two state factors of every POVM entry.
This proof does not require a lower bound on the circuit size or depth. -/
theorem noisyBorn_eq (N : QubitChannel) (h : SamePhase U V) :
    noisyBorn N (circuitState L d V) = noisyBorn N (circuitState L d U) := by
  obtain ⟨z,hz,he⟩ := state_eq h
  have hz' : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hz]
    simp
  funext x
  unfold noisyBorn
  rw [he]
  apply congrArg Complex.re
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  have hc (u v m : ℂ) : star z * u * m * (z * v) = u * m * v := by
    rw [show star z * u * m * (z * v) = (star z * z) * (u * m * v) by ring, hz', one_mul]
  exact hc _ _ _

end
end Paper.Seeded.PhaseCircuit
