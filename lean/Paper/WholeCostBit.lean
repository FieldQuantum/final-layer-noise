import Paper.EmpiricalWindow
import Paper.CycleCircuitHoleDefs

/-!
# The signed prediction table of Methods, loss-norm and whole-blocks

The entries are conditional probabilities of the bit one. Summing out an
arbitrary set of losses precedes taking absolute values. Zero-probability
records contribute zero for the conditional convention of Paper.Sampler.
-/
set_option autoImplicit false
namespace Paper.WholeCost
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
open Paper.CycleCircuit Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}

/-- An entry before the summation over deleted outcomes. -/
theorem signed_entry {B Y : Finset V} (hp : ∀ x, 0 ≤ p x) (hBY : Disjoint B Y)
    (i : V) (b : ↥B → Bool) (y : ↥Y → Bool) :
    let z := padPair B Y b y
    bitResidual p B Y i b y = marginalOn p (B ∪ Y) z *
      (condBitOn p (B ∪ Y) i z true - condBitOn p B i z true) := by
  let z := padPair B Y b y
  have he : univ.filter (fun x => agreeOn B (pad B b) x ∧ agreeOn Y (pad Y y) x) =
      univ.filter (agreeOn (B ∪ Y) z) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,agreeOn,mem_union]
    constructor
    · rintro ⟨hb,hy⟩ v (hv | hv)
      · simpa [z,padPair,pad,hv] using hb v hv
      · simpa [z,padPair,pad,hv,disjoint_right.mp hBY hv] using hy v hv
    · intro h
      refine ⟨fun v hv => ?_,fun v hv => ?_⟩
      · simpa [z,padPair,pad,hv] using h v (Or.inl hv)
      · simpa [z,padPair,pad,hv,disjoint_right.mp hBY hv] using h v (Or.inr hv)
  have hb : agreeOn B (pad B b) z := fun _ hv => by simp [z,padPair,pad,hv]
  dsimp only
  rw [bitResidual,he,condBitOn_congr hb]
  have hz := bit_centered p hp (B ∪ Y) i z
  rw [← add_zero (marginalOn _ _ _ * _), ← hz,add_comm,marginalOn,sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

variable {L d : ℕ} {σ : ℕ → Fin 4} {B Y E E' : Finset (Site L)}

/-- The exact error for a fixed set of deleted sites, for an arbitrary
fixed product basis and cyclic matching schedule. -/
def lossNorm (σ : ℕ → Fin 4) (d : ℕ) (R : Site L → Gate Qubit)
    (B Y : Finset (Site L)) (i : Site L) (E : Finset (Site L)) :=
  ∫ U, residualNorm (sumOut E (bitResidual (measurement σ L d R U) B Y i))
    ∂productHaar (Index σ L d)

/-- Integrability and exact conversion from bit prediction to the spin
comparison, averaged over the independent gates. -/
theorem lossNorm_eq (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (hBY : Disjoint B Y) (i : Site L) (E : Finset (Site L)) :
    Integrable (fun U => residualNorm (sumOut E (bitResidual (measurement σ L d R U) B Y i)))
      (productHaar (Index σ L d)) ∧
    lossNorm σ d R B Y i E = meanResidual σ L d B (Y \ E) i / 2 := by
  have h := specialSpin_transfer hσ hL hd R
    (hBY.mono_right (show Y \ E ⊆ Y from sdiff_subset)) i
  have he (U : Index σ L d → SU4) :
      residualNorm (sumOut E (bitResidual (measurement σ L d R U) B Y i)) =
        spinCost B (Y \ E) i (measurement σ L d R U) / 2 := by
    rw [bit_projection,BlockDeletion.sumOut_eq_spin (p := measurement σ L d R U)
      (bornProb_nonneg _) hBY]
    rfl
  unfold lossNorm
  simp_rw [he]
  exact ⟨h.1.div_const _, by rw [integral_div]; exact congrArg (· / 2) h.2⟩

/-- Additional losses contract the signed table in the entrywise one-norm. -/
theorem lossNorm_mono (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (hBY : Disjoint B Y) (i : Site L) (hE : E ⊆ E') :
    lossNorm σ d R B Y i E' ≤ lossNorm σ d R B Y i E :=
  integral_mono (lossNorm_eq hσ hL hd R hBY i E').1 (lossNorm_eq hσ hL hd R hBY i E).1
    (fun _ => residual_monotone hE _)

/-- Methods, Eq. loss-norm. For the retained set complementary to S the
mean bit error equals the norm after deleting S ∩ Y. Every prescribed
subset of those deletions gives an upper bound. -/
theorem loss_norm (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (hBY : Disjoint B Y) (i : Site L)
    (S E : Finset (Site L)) (hE : E ⊆ S ∩ Y) :
    (∫ U, ∑ x, measurement σ L d R U x *
      |condBitOn (measurement σ L d R U) (B ∪ ((univ \ S) ∩ Y)) i x true -
        condBitOn (measurement σ L d R U) B i x true| ∂productHaar (Index σ L d)) =
      lossNorm σ d R B Y i (S ∩ Y) ∧
    lossNorm σ d R B Y i (S ∩ Y) ≤ lossNorm σ d R B Y i E := by
  have he : (univ \ S) ∩ Y = Y \ (S ∩ Y) := by ext x; simp; tauto
  rw [he]
  refine ⟨integral_congr_ae (Filter.Eventually.of_forall fun U => ?_),
    lossNorm_mono hσ hL hd R hBY i hE⟩
  exact (bit_projection_mean (P := measurement σ L d R U)
    (bornProb_nonneg _) hBY (S ∩ Y) i).symm

end
end Paper.WholeCost
