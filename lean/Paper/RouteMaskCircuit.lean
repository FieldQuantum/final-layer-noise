import Paper.RouteMaskExpansion
import Paper.CycleCircuit
import Paper.LightCone

/-!
# The trace formula for the circuit input in SM S5

The columns of the full circuit matrix are the evolved computational
basis vectors. The mask identity is evaluated on the actual chronological
gate list, starting from the all-zero input. No condition on the size or
depth of the circuit is needed for this identity.
-/

set_option autoImplicit false
namespace Paper.RouteMask
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
open Paper.BasisTrace Paper.NoiseContent
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- On a Hermitian input the complex trace itself is the real sum in
the displayed formula, viewed in the complex numbers. -/
theorem hermitian_expansion (N : QubitChannel) {ρ : Mat (Config I)}
    (hρ : star ρ = ρ) (x : I → Bool) :
    (ρ * tensor (fun i => if x i then effect1 N else effect0 N)).trace =
      ((∑ S : Finset I,
        gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card I - S.card) *
          marginalDist (rotatedLaw (fun _ => eigenUnitary N) ρ)
            (univ \ S) (Paper.Sampler.restrict (univ \ S) x) *
              ∏ i ∈ S, bit (fillBias N) (x i) : ℝ) : ℂ) := by
  let M (_ : I) := N
  have he : star (noisyState M ρ) = noisyState M ρ := by rw [noisyState_star,hρ]
  rw [← mixed_expansion,← measured_entry M]
  exact (Complex.conj_eq_iff_re.mp (by
    simpa only [Matrix.star_apply, Complex.star_def] using
      congrArg (fun A => A (configBoolEquiv I x) (configBoolEquiv I x)) he)).symm

theorem rotated_pure (V : I → Gate Qubit) (ψ : State I) :
    rotatedLaw V (pureDensity ψ) = bornProb (applyAllSingles V ψ) := by
  funext x
  rw [rotatedLaw,rotation_pureDensity]
  simp [measured,pureDensity,bornProb,Complex.star_def,Complex.mul_conj',
    ← Complex.ofReal_pow]

/-- The noisy Born expression and the trace evaluation agree as
complex numbers, including the vanishing imaginary part. -/
theorem pure_trace (N : QubitChannel) (ψ : State I) (x : I → Bool) :
    (pureDensity ψ * tensor (fun i => if x i then effect1 N else effect0 N)).trace =
      (noisyBorn N ψ x : ℂ) := by
  rw [hermitian_expansion N (pureDensity_star ψ),← mixed_expansion]
  exact congrArg Complex.ofReal (computational_entry (fun _ => N) ψ x)

/-- Full matrix of the chronological gate list. -/
def circuitMatrix (gs : List (I × I × Gate EdgeSpace)) : Mat (Config I) :=
  Matrix.of fun a b =>
    applyGateList gs (fun z => if z = b then 1 else 0) a

theorem adjoint_state (gs : List (I × I × Gate EdgeSpace)) (hg : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (ψ : State I) :
    star (circuitMatrix gs) *ᵥ applyGateList gs ψ = ψ := by
  funext b
  have h := LightCone.applyGateList_inner gs hg (fun z => if z = b then 1 else 0) ψ
  simpa [Matrix.mulVec,dotProduct,circuitMatrix,innerState] using h

theorem circuit_unitary (gs : List (I × I × Gate EdgeSpace)) (hg : ∀ g ∈ gs, g.1 ≠ g.2.1) :
    star (circuitMatrix gs) * circuitMatrix gs = 1 ∧
      circuitMatrix gs * star (circuitMatrix gs) = 1 := by
  have h : star (circuitMatrix gs) * circuitMatrix gs = 1 := by
    ext a b
    rw [Matrix.one_apply]
    exact congrFun (adjoint_state gs hg (fun z => if z = b then 1 else 0)) a
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩

theorem circuit_action (gs : List (I × I × Gate EdgeSpace)) (hg : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (ψ : State I) :
    circuitMatrix gs *ᵥ ψ = applyGateList gs ψ := by
  calc
    _ = circuitMatrix gs *ᵥ (star (circuitMatrix gs) *ᵥ applyGateList gs ψ) :=
      congrArg (circuitMatrix gs).mulVec (adjoint_state gs hg ψ).symm
    _ = _ := by rw [mulVec_mulVec,(circuit_unitary gs hg).2,one_mulVec]

theorem density_action (gs : List (I × I × Gate EdgeSpace)) (hg : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (ψ : State I) :
    circuitMatrix gs * pureDensity ψ * star (circuitMatrix gs) =
      pureDensity (applyGateList gs ψ) := by
  rw [← circuit_action gs hg]
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_apply, pureDensity, Matrix.of_apply,
    Matrix.mulVec, dotProduct, star_sum, StarMul.star_mul, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {σ : ℕ → Fin 4} {L d : ℕ}

/-- The actual circuit input is U applied to the all-zero projector,
with the conjugate transpose of that same U on the right. -/
theorem circuit_density (U : CycleCircuit.Gates σ L d) :
    let W := circuitMatrix (zipGates (CycleCircuit.edges σ L d) U)
    W * pureDensity (ketZero (Site L)) * star W = pureDensity (CycleCircuit.state σ L d U) := by
  apply density_action
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact (CycleCircuit.edges_proper (List.get_mem _ k)).1

/-- The complete chain from the measured probability to the trace and
then to the displayed sum over lost sites. -/
theorem circuit_expansion (N : QubitChannel) (U : CycleCircuit.Gates σ L d)
    (x : Site L → Bool) :
    let W := circuitMatrix (zipGates (CycleCircuit.edges σ L d) U)
    let ρ := W * pureDensity (ketZero (Site L)) * star W
    let P := (ρ * tensor (fun i => if x i then effect1 N else effect0 N)).trace
    let ψ := CycleCircuit.state σ L d U
    P = (noisyBorn N ψ x : ℂ) ∧
      P = ((∑ S : Finset (Site L),
        gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card (Site L) - S.card) *
          marginalDist (bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ))
            (univ \ S) (Paper.Sampler.restrict (univ \ S) x) *
              ∏ i ∈ S, bit (fillBias N) (x i) : ℝ) : ℂ) := by
  dsimp only
  rw [circuit_density U]
  refine ⟨pure_trace N _ _,?_⟩
  rw [hermitian_expansion N (pureDensity_star _),rotated_pure]

end
end Paper.RouteMask
