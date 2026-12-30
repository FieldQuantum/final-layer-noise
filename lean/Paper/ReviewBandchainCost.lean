import Paper.ReviewBandchainCircuit
import Paper.ReviewBandchainKernel

/-!
# The uniform exterior average for the physical Walsh cost (SM S3)

The product measure used for the sign-flip estimates has two additional
bits. Integrating those bits out gives the precise uniform average on F
for every ordered support weight. All integrability requirements of
subadditivity are discharged for the circuit distribution.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.CycleCircuit
open Paper.CycleCircuit.WalshCost Paper.CircuitDisintegration Paper.BandChain
open Paper.HaarMeasure
noncomputable section

variable {V : Type} [DecidableEq V] {F M : Finset V} {i j : ↥M}

theorem uniform_insert {f : (V → Bool) → ℝ} (hf : Reads F f) {v : V}
    (hv : v ∉ F) : records (insert v F) f = 2 * records F f := by
  rw [records_insert hv]
  unfold records
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have he (b : Bool) := (hf (reads_update hv (Sampler.pad F z) b)).symm
  simp [he,two_mul]

theorem uniform_forget {f : (V → Bool) → ℝ} (h : Reads F f)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) :
    (1 / (2:ℝ)^M.card) * records M f = (1 / (2:ℝ)^F.card) * records F f := by
  have hni : i.val ∉ insert j.val F :=
    fun h => (mem_insert.mp h).elim (fun e => hij (Subtype.ext e)) hi
  rw [hM,uniform_insert (h.mono (subset_insert _ _)) hni,uniform_insert h hj,
    card_insert_of_not_mem hni,card_insert_of_not_mem hj,pow_succ,pow_succ]
  ring

theorem reads_exterior (m : Finset ↥M → ℝ) (g : SupportPair ↥M → ℝ)
    (hM : M = insert i.val (insert j.val F)) :
    Reads F (fun x => Real.sqrt |D (WalshCost.exterior m (Sampler.restrict M x) i j) i j g|) := by
  intro x y h
  have he : reset (Sampler.restrict M x) i j = reset (Sampler.restrict M y) i j := by
    funext w
    by_cases hwj : w = j
    · subst w
      simp [reset]
    by_cases hwi : w = i
    · subst w
      simp [reset,hwj]
    have hw : w.val ∈ insert i.val (insert j.val F) := (congrArg (w.val ∈ ·) hM).mp w.property
    rw [mem_insert,mem_insert] at hw
    have hf : w.val ∈ F := (hw.resolve_left (fun e => hwi (Subtype.ext e))).resolve_left
      (fun e => hwj (Subtype.ext e))
    simp only [reset,Function.update_of_ne hwj,Function.update_of_ne hwi,Sampler.restrict,h _ hf]
  simp only [WalshCost.exterior,he]

theorem exterior_average (m : Finset ↥M → ℝ) (g : SupportPair ↥M → ℝ)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) :
    (∫ z, Real.sqrt |D (WalshCost.exterior m z i j) i j g| ∂unifBool ↥M) =
    ∫ z, Real.sqrt |D (WalshCost.exterior m (Sampler.restrict M (Sampler.pad F z)) i j)
        i j g| ∂unifBool ↥F := by
  have h := uniform_forget (reads_exterior m g hM) hM hij hi hj
  have he (z : ↥M → Bool) : Sampler.restrict M (Sampler.pad M z) = z := by
    funext v
    simp [Sampler.restrict,Sampler.pad,v.property]
  rw [integral_unifBool,integral_unifBool,Fintype.card_coe,Fintype.card_coe]
  simpa only [records,he] using h

section Physical
variable {L d : ℕ} {A B : Finset (Site L)} {s t : ↥A}

def physicalMoments (A : Finset (Site L)) (d : ℕ)
    (u : (Fin (circuitEdges L d).length → Gate EdgeSpace) × (↥A → Bool)) :=
  walsh (CircuitDisintegration.marginalDist L d A u.1)

theorem physical_integrable (d : ℕ) (s t : ↥A) (g : SupportPair ↥A → ℝ) :
    Integrable (root (physicalMoments A d) Prod.snd s t g) (circuitFlipMeasure L d A) :=
  root_integrable (circuitSignedWalsh_flipLaw L d A)
    (fun i => (measurable_pi_apply i).comp measurable_snd) s t g

theorem physical_subadditive (d : ℕ) (s t : ↥A) (g h : SupportPair ↥A → ℝ) :
    cost (circuitFlipMeasure L d A) (physicalMoments A d) Prod.snd s t (g+h) ≤
      cost (circuitFlipMeasure L d A) (physicalMoments A d) Prod.snd s t g +
      cost (circuitFlipMeasure L d A) (physicalMoments A d) Prod.snd s t h :=
  subadditivity s t (physical_integrable d s t g) (physical_integrable d s t h)

theorem physical_cost (d : ℕ) (g : SupportPair ↥A → ℝ)
    (hA : A = insert s.val (insert t.val B)) (hst : s ≠ t)
    (hs : s.val ∉ B) (ht : t.val ∉ B) :
    cost (circuitFlipMeasure L d A) (physicalMoments A d) Prod.snd s t g =
      ∫ U, ∫ z, Real.sqrt |D (WalshCost.exterior
        (walsh (Sampler.marginalDist (circuitBorn L d U) A))
        (Sampler.restrict A (Sampler.pad B z)) s t) s t g| ∂unifBool ↥B
        ∂circuitHaar (Fin (circuitEdges L d).length) := by
  have h := physical_integrable d s t g
  unfold circuitFlipMeasure at h
  rw [cost,circuitFlipMeasure,integral_prod _ h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have he := exterior_average
    (walsh (Sampler.marginalDist (circuitBorn L d U) A)) g hA hst hs ht
  dsimp only [root,physicalMoments]
  rw [marginal_circuit] at he ⊢
  exact he

end Physical

end
end Paper.ReviewBandchain
