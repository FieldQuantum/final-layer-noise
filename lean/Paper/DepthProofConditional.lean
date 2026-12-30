import Paper.ShellCutConditional

/-!
# The conditional second-moment supremum for a common physical cut

The cut input can be a joint state across all rectangles and exterior
registers. Its distribution is integrated only after the retained gates
have been averaged. This gives the supremum version of SM S11, including
an empty support family.
-/

set_option autoImplicit false

namespace Paper.DepthProof.Conditional
open FinalLayer Finset MeasureTheory Paper.HaarMeasure Paper.Circuit
open Paper.CircuitDisintegration Paper.CycleCircuit Paper.ShellCut
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)
abbrev Gates := ↥C.retained → Gate EdgeSpace

def evolve (U : Gates C) (ψ : State (Site L)) : State (Site L) :=
  applyGateList (C.indices.attach.map fun k =>
    let e := (edges σ L d).get k.1
    (e.1, e.2, U ⟨k.1,C.index_mem.mp k.2⟩)) ψ

theorem unit_evolve (U : Gates C) {ψ : State (Site L)} (hn : normSqState ψ = 1) :
    normSqState (evolve C U ψ) = 1 := by
  rw [evolve,applyGateList_normSq _ _ ψ,hn]
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact (edges_proper (List.get_mem _ k.1)).1

theorem continuous_evolve {α : Type*} [TopologicalSpace α] {U : α → Gates C}
    {ψ : α → State (Site L)} (hU : Continuous U) (hψ : Continuous ψ)
    (x : Config (Site L)) : Continuous (fun t => evolve C (U t) (ψ t) x) := by
  let pair (k : {k : Index σ L d // k ∈ C.indices}) := (edges σ L d).get k.1
  let gates (l : List {k : Index σ L d // k ∈ C.indices}) (t : α) :=
    l.map fun k => ((pair k).1,(pair k).2,U t ⟨k.1,C.index_mem.mp k.2⟩)
  suffices ∀ (l : List {k : Index σ L d // k ∈ C.indices}) x, Continuous (fun t =>
      applyGateList (gates l t) (ψ t) x) from this C.indices.attach x
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun x => (continuous_apply x).comp hψ
  | append_singleton l k ih =>
    intro y
    have he (t : α) : applyGateList (gates (l ++ [k]) t) (ψ t) y =
        applyGate (pair k) (U t ⟨k.1,C.index_mem.mp k.2⟩)
          (applyGateList (gates l t) (ψ t)) y := by
      simp [gates,applyGateList,List.foldl_append]
    simp_rw [he]
    exact continuous_applyGate _ ((continuous_apply (⟨k.1,C.index_mem.mp k.2⟩ : ↥C.retained)).comp hU) ih y

def observed (T : Finset (Site L)) (ψ : State (Site L)) (U : Gates C) : ℝ :=
  (innerState (evolve C U ψ) (applyZ T (evolve C U ψ))).re

theorem continuous_observed (T : Finset (Site L)) :
    Continuous (fun p : State (Site L) × Gates C => observed C T p.1 p.2) := by
  have hc := continuous_evolve C (α := State (Site L) × Gates C)
    continuous_snd continuous_fst
  unfold observed innerState applyZ
  exact Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
    (Complex.continuous_conj.comp (hc x)).mul (continuous_const.mul (hc x)))

theorem observed_le (T : Finset (Site L)) {ψ : State (Site L)} (hn : normSqState ψ = 1)
    (U : Gates C) : |observed C T ψ U| ≤ 1 := by
  rw [observed,← walsh_bornProb_eq_expectZ]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (bornProb_sum _ (unit_evolve C U hn)).le
  refine sum_le_sum fun x _ => ?_
  have hc : |character x T| = 1 := by
    rw [character,abs_prod]
    exact prod_eq_one fun v _ => by cases x v <;> simp [signBit]
  rw [abs_mul,hc,abs_of_nonneg (bornProb_nonneg _ _),mul_one]


theorem square_le (T : Finset (Site L)) {ψ : State (Site L)} (hn : normSqState ψ = 1)
    (U : Gates C) : (observed C T ψ U)^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) (observed_le C T hn U) 2

theorem integrable_square (T : Finset (Site L)) {ψ : State (Site L)} (hn : normSqState ψ = 1) :
    Integrable (fun U => (observed C T ψ U)^2) (circuitHaar ↥C.retained) := by
  apply integrable_of_bounded_measurable (C := 1)
  · exact ((continuous_observed C T).comp
      (continuous_const.prodMk continuous_id)).measurable.pow_const _
  · intro U
    rw [abs_of_nonneg (sq_nonneg (observed C T ψ U))]
    exact square_le C T hn U

theorem integrable_average (T : Finset (Site L))
    {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (ψ : Ξ → State (Site L)) (hn : ∀ ξ, normSqState (ψ ξ) = 1)
    (hm : ∀ x, Measurable (fun ξ => ψ ξ x)) :
    Integrable (fun ξ => ∫ U, (observed C T (ψ ξ) U)^2 ∂circuitHaar ↥C.retained) μ := by
  have hmψ : Measurable ψ := measurable_pi_lambda _ hm
  have hi : Integrable (fun p : Ξ × Gates C => (observed C T (ψ p.1) p.2)^2)
      (μ.prod (circuitHaar ↥C.retained)) := by
    apply integrable_of_bounded_measurable (C := 1)
    · exact ((continuous_observed C T).measurable.comp
        ((hmψ.comp measurable_fst).prodMk measurable_snd)).pow_const _
    · intro p
      rw [abs_of_nonneg (sq_nonneg (observed C T (ψ p.1) p.2))]
      exact square_le C T (hn p.1) p.2
  exact hi.integral_prod_left

variable (M : Finset (Site L)) (keep : Finset ↥(C.allowed ∩ M) → Prop)

def pureCost (ψ : State (Site L)) :=
  ∫ U, ∑ S ∈ univ.filter keep, (observed C (S.image Subtype.val) ψ U)^2
    ∂circuitHaar ↥C.retained

theorem pureCost_le {ψ : State (Site L)} (hn : normSqState ψ = 1) :
    pureCost C M keep ψ ≤ (univ.filter keep).card := by
  unfold pureCost
  rw [integral_finset_sum _ fun S _ => integrable_square C _ hn]
  have hcap (T : Finset (Site L)) :
      (∫ U, (observed C T ψ U)^2 ∂circuitHaar ↥C.retained) ≤ 1 := by
    apply (integral_mono (integrable_square C T hn)
      (integrable_const (1:ℝ)) (fun U => square_le C T hn U)).trans
    simp
  apply le_trans (b := ∑ _ ∈ univ.filter keep, (1:ℝ))
  · exact sum_le_sum (fun S _ => hcap (S.image Subtype.val))
  · simp


/-- An upper bound over joint normalized cut inputs suffices uniformly
over the conditional distribution produced by the exterior circuit. -/
theorem projected_le {B : ℝ}
    (h : ∀ ψ, normSqState ψ = 1 → pureCost C M keep ψ ≤ B) :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep)))^2 ≤ B := by
  obtain ⟨Ξ,mΞ,μ,hμ,ψ,hn,hm,hb,havg,hs⟩ := disintegration M C keep
  apply ((congrArg (fun t : ℝ => t^2) havg).le.trans (avg_square hb)).trans
  apply hs.le.trans
  let T := univ.filter keep
  let f := fun S : Finset ↥(C.allowed ∩ M) => fun ξ =>
    ∫ U, (observed C (S.image Subtype.val) (ψ ξ) U)^2 ∂circuitHaar ↥C.retained
  change (∑ S ∈ T, ∫ ξ, f S ξ ∂μ) ≤ B
  have hi (S : Finset ↥(C.allowed ∩ M)) (_ : S ∈ T) : Integrable (f S) μ :=
    integrable_average C _ ψ hn hm
  rw [← integral_finset_sum T hi]
  have hf (ξ : Ξ) : ∑ S ∈ T, f S ξ ≤ B := by
    have hh := h (ψ ξ) (hn ξ)
    rw [pureCost,integral_finset_sum _ fun S _ => integrable_square C _ (hn ξ)] at hh
    exact hh
  apply (integral_mono (integrable_finset_sum T hi) (integrable_const B) hf).trans
  simp

/-- Supremum over possibly entangled pure inputs, including the auxiliary
register. The same joint state serves every support in the projection. -/
theorem pure_sup :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep)))^2 ≤
      sSup ((pureCost C M keep) '' {ψ | normSqState ψ = 1}) := by
  refine projected_le C M keep (fun ψ hn => le_csSup ?_ ⟨ψ,hn,rfl⟩)
  refine ⟨(univ.filter keep).card,?_⟩
  rintro r ⟨φ,hφ,rfl⟩
  exact pureCost_le C M keep hφ


/-- A mixed state represented by a finite pure-state ensemble. Each pure
state is a joint vector on the entire cut and auxiliary register. -/
structure Ensemble (L : ℕ) where
  n : ℕ
  p : Fin n → ℝ
  ψ : Fin n → State (Site L)
  nonneg : ∀ j, 0 ≤ p j
  prob : ∑ j, p j = 1
  unit : ∀ j, normSqState (ψ j) = 1

def Ensemble.single (ψ : State (Site L)) (hn : normSqState ψ = 1) : Ensemble L where
  n := 1
  p _ := 1
  ψ _ := ψ
  nonneg _ := le_rfl.trans zero_le_one
  prob := by simp
  unit _ := hn

/-- The trace of the evolved observable in the given decomposition. -/
def mixedObservation (T : Finset (Site L)) (ρ : Ensemble L) (U : Gates C) : ℝ :=
  ∑ j, ρ.p j * observed C T (ρ.ψ j) U

def mixedCost (ρ : Ensemble L) :=
  ∫ U, ∑ S ∈ univ.filter keep, (mixedObservation C (S.image Subtype.val) ρ U)^2
    ∂circuitHaar ↥C.retained

theorem mixedCost_le (ρ : Ensemble L) : mixedCost C M keep ρ ≤ (univ.filter keep).card := by
  have hm (T : Finset (Site L)) (U : Gates C) : |mixedObservation C T ρ U| ≤ 1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ ρ.prob.le
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_of_nonneg (ρ.nonneg j)]
    exact mul_le_of_le_one_right (ρ.nonneg j) (observed_le C T (ρ.unit j) U)
  unfold mixedCost
  apply le_trans (b := ∫ _ : Gates C, ((univ.filter keep).card:ℝ) ∂circuitHaar ↥C.retained)
  · refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
      sum_nonneg fun _ _ => sq_nonneg _) (integrable_const _) ?_
    apply Filter.Eventually.of_forall
    intro U
    apply le_trans (b := ∑ _ ∈ univ.filter keep, (1:ℝ))
    · refine sum_le_sum fun S _ => ?_
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hm (S.image Subtype.val) U) 2
    · simp
  · simp

/-- The conditional inequality of SM S11 in supremum form. The retained
gates are integrated inside the supremum, the observed supports inside
the gate integral, and the ensemble average inside each square. -/
theorem conditional_sup :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep)))^2 ≤
      sSup (Set.range (mixedCost C M keep)) := by
  apply projected_le
  intro ψ hn
  have hb : BddAbove (Set.range (mixedCost C M keep)) := by
    refine ⟨(univ.filter keep).card,?_⟩
    rintro r ⟨ρ,rfl⟩
    exact mixedCost_le C M keep ρ
  have he : pureCost C M keep ψ = mixedCost C M keep (Ensemble.single ψ hn) := by
    simp [pureCost,mixedCost,mixedObservation,Ensemble.single]
  exact le_csSup hb ⟨Ensemble.single ψ hn,he.symm⟩

end
end Paper.DepthProof.Conditional
