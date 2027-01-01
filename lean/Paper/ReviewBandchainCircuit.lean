import Paper.ReviewBandchainExchange

/-!
# Physical Walsh coefficients and the component-exchange lemma (SM S3)

The circuit and exterior record remain fixed. The local-moment
factorization is derived from the spatial light-cone separation. For
a lattice with only one block, separated sets have one empty member.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CycleCircuit.Reveal Paper.CycleCircuit.WalshCost Paper.CoarseGrid
noncomputable section

variable {L d : ℕ} {F M : Finset (Site L)} {i j : ↥M}

theorem marginal_circuit (M : Finset (Site L)) (U : Gates standard L d) :
    Sampler.marginalDist (circuitBorn L d U) M = CircuitDisintegration.marginalDist L d M U := by
  funext y
  unfold Sampler.marginalDist Sampler.marginalOn CircuitDisintegration.marginalDist
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  rw [mem_filter,mem_filter,Sampler.agreeOn_pad_iff Subset.rfl]

theorem walsh_expectation (M : Finset (Site L)) (U : Gates standard L d) (A : Finset ↥M) :
    walsh (Sampler.marginalDist (circuitBorn L d U) M) A =
      (innerState (circuitState L d U) (applyZ (A.image Subtype.val) (circuitState L d U))).re := by
  rw [marginal_circuit,CircuitDisintegration.walsh_marginalDist,circuitBorn,
    walsh_bornProb_eq_expectZ]

theorem moment_empty (M : Finset (Site L)) (U : Gates standard L d) :
    walsh (Sampler.marginalDist (circuitBorn L d U) M) ∅ = 1 := by
  rw [marginal_circuit,walsh]
  simpa [character] using CircuitDisintegration.marginalDist_sum L d M U

theorem coarse_moments (hd : 1 ≤ d) (M : Finset (Site L)) (U : Gates standard L d) :
    LocalMoments (fun v : ↥M => coarseBlock L d v.val)
      (walsh (Sampler.marginalDist (circuitBorn L d U) M)) := by
  by_cases hN : 2 ≤ N_of_Ld L d
  · rw [marginal_circuit]
    simp only [coarseBlock,if_pos hN]
    exact Exposed.local_moments hd (by omega) M U
  intro A B h
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [empty_union,moment_empty,one_mul]
  rcases B.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · rw [union_empty,moment_empty,mul_one]
  exact (h x hx y hy (by simp [coarseBlock,hN,touch])).elim

/-- The weighted ordered sum equals the scaled joint determinant for
each individual gate list and record. -/
theorem circuit_exchange (hd : 1 ≤ d) (U : Gates standard L d)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool)
    (g : Finset ↥M → ℝ)
    (hg : let block := fun v : ↥M => coarseBlock L d v.val
          ∀ A, block i ∈ A.image block → block j ∈ A.image block →
            linked touch (A.image block) (block i) (block j) → g A = 1) :
    let p := circuitBorn L d U
    D (WalshCost.exterior (walsh (Sampler.marginalDist p M))
        (Sampler.restrict M (Sampler.pad F z)) i j) i j (unionWeight g) =
      determinant (scaled p F i.val j.val z) :=
  exchange_record _ hM hij hi hj z g (coarse_moments hd M U) hg

/-- Product measurement bases can be absorbed before applying the
pointwise identity. This does not require averaging over a Haar law. -/
theorem measurement_exchange (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (S : Index standard L d → SU4)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool)
    (g : Finset ↥M → ℝ)
    (hg : let block := fun v : ↥M => coarseBlock L d v.val
          ∀ A, block i ∈ A.image block → block j ∈ A.image block →
            linked touch (A.image block) (block i) (block j) → g A = 1) :
    let p := measurement standard L d W S
    D (WalshCost.exterior (walsh (Sampler.marginalDist p M))
        (Sampler.restrict M (Sampler.pad F z)) i j) i j (unionWeight g) =
      determinant (scaled p F i.val j.val z) := by
  have hL := size_of_endpoints (show i.val ≠ j.val from fun e => hij (Subtype.ext e))
  let U : Gates standard L d := fun k => absorbFactor (edges standard L d)
    (edges_touching_nonempty standard_cyclic hL hd) W k * embed S k
  have h : measurement standard L d W S = circuitBorn L d U := by
    rw [measurement,state_absorb_singles standard_cyclic hL hd]
    rfl
  rw [h]
  exact circuit_exchange (by omega) U hM hij hi hj z g hg

end
end Paper.ReviewBandchain
