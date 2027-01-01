import Paper.RoutePriorCompact

/-!
# S4. The compact comparison on a physical block

The older losses are held fixed while the exterior record is chosen.
The same record identities apply to the untouched, singly erased, and
completely erased block. Only the selected erasure sets change.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SphereAxis Paper.HaarMeasure Paper.SpecialUnitary
open Paper.Sampler
open Paper.SingleSiteConcrete (pauliA pauliB)
open Paper.ReviewMaskavg (Frame cycleFactors cycle_action)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {M m L d : ℕ} {σ : ℕ → Fin 4} {r η : ℝ}
variable {B C V Y E : Finset (Site L)} {i : Site L}

/-- Each exterior table at fixed original gates has one separately
affine response. A rotation inserts the antipodal directions determined
by the measured signs. -/
theorem rotated_records (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (enum : Fin m ≃ ↥V) (hB : Disjoint V B) (hC : Disjoint V C) (hi : i ∉ V)
    (U : Index σ L d → SU4) :
    let T := fun K => recordTable B C V enum i (born σ L d (embed K))
    ∃ g : ((↥B → Bool) × (↥C → Bool)) → Frame m → ℝ,
      (∀ z, AffineAxes concreteAxisLaw (g z)) ∧
      ∀ x z, T (leftAction (cycleFactors hσ hL hd V enum) x U) z =
        fun s => g z (orient concreteAxisLaw s x) := by
  intro T
  let ψ := state σ L d (embed U)
  let c := recordPauliCoeff B C V enum i ψ
  let a := fun (P : Fin m → Fin 4) k => pauliA (P k)
  let b := fun (P : Fin m → Fin 4) k => pauliB (P k)
  refine ⟨fun z x => response concreteAxisLaw (c z) a b x / 2^m,
    fun z => affine_div (response_affine measurable_dirU2 (c z) a b) _,?_⟩
  intro x z
  unfold T
  rw [cycle_action]
  exact (recordTable_rotated enum hB hC hi x ψ z).trans
    (born_score concreteAxisLaw (c z) a b x)

/-- An ordinary Haar residual is the integral of the same statistic
under the product of special-unitary gate measures. -/
theorem residual_integral (σ : ℕ → Fin 4) (d : ℕ) (B C : Finset (Site L)) (i : Site L) :
    let g := fun U => residualNorm (residualTable (born σ L d (embed U)) B C i)
    Integrable g (productHaar (Index σ L d)) ∧
      (∫ U, g U ∂productHaar (Index σ L d)) = meanResidual σ L d B C i := by
  simpa only [one_mul] using born_transfer (σ := σ) (d := d)
    (fun p => residualNorm (residualTable p B C i)) (integrable_residualNorm B C i) 1

/-- Remove the inserted rotations from all three exterior sums, with the
compactness constant chosen before any physical records. -/
theorem compact_block (hu : CompactRate M r η)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hB : Disjoint V B) (hC : Disjoint V C) (hi : i ∉ V)
    (hpos : 0 < V.card) (hM : V.card ≤ M) :
    (∑ x ∈ V, meanResidual σ L d B (C ∪ V.erase x) i) / (V.card:ℝ) ≤
      (1-η)*meanResidual σ L d B (C ∪ V) i + η/r*meanResidual σ L d B C i := by
  let e : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let T := fun U => recordTable B C V e i (born σ L d (embed U))
  have he := compact_deletion hσ hL hd V e hu hpos hM T (rotated_records hσ hL hd e hB hC hi)
  dsimp only [T] at he
  simp_rw [sum_tableNorm_recordTable e hC.symm i,
    sum_eraseOne_recordTable e hC.symm i,sum_eraseAll_recordTable e hC.symm i] at he
  have ht := he (residual_integral σ d B (C ∪ V) i).1
    (fun k => (residual_integral σ d B (C ∪ V.erase (e k).val) i).1)
    (residual_integral σ d B C i).1
  simp_rw [fun D => (residual_integral σ d B D i).2] at ht
  rw [← sum_coe_sort V (fun x => meanResidual σ L d B (C ∪ V.erase x) i),
    ← Equiv.sum_comp e]
  exact ht

/-- Eq. prior-loss obtained directly from the compact uniform gap. -/
theorem compact_prior_loss (hu : CompactRate M r η)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hV : V ⊆ Y \ E) (hpos : 0 < V.card) (hM : V.card ≤ M) :
    (∑ x ∈ V, meanResidual σ L d B (Y \ insert x E) i) / (V.card:ℝ) ≤
      (1-η)*meanResidual σ L d B (Y \ E) i + η/r*meanResidual σ L d B (Y \ (E ∪ V)) i := by
  let C := (Y \ E) \ V
  have hs := hV.trans sdiff_subset
  have hfull : C ∪ V = Y \ E := union_comm _ _ |>.trans (union_sdiff_of_subset hV)
  have hall : C = Y \ (E ∪ V) := by ext x; simp [C]; tauto
  have hone (x : Site L) (hx : x ∈ V) : C ∪ V.erase x = Y \ insert x E := by
    ext y
    by_cases he : y = x
    · subst y
      simp [C,hx]
    · simpa [he] using Finset.ext_iff.mp hfull y
  have h := compact_block (C := C) hu hσ hL hd (hBY.symm.mono_left hs)
    disjoint_sdiff_self_right (fun h => hi (hs h)) hpos hM
  rw [hfull,hall] at h
  refine le_trans (le_of_eq ?_) h
  refine congrArg (fun z : ℝ => z / (V.card:ℝ)) (sum_congr rfl fun x hx => ?_)
  rw [← hall,hone x hx]

end
end Paper.RoutePrior
