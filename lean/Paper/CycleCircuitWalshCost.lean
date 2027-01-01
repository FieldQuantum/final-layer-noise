import Paper.CycleCircuitWalshProduct

/-!
# The S3 cost functional on arbitrary real ordered multipliers
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.WalshCost
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.CircuitDisintegration
open scoped Classical
noncomputable section

variable {I Ω : Type} [DecidableEq I] [Fintype I]

variable [MeasurableSpace Ω] {ν : Measure Ω}
  {m : Ω → Finset I → ℝ} {z : Ω → I → Bool}

def root (m : Ω → Finset I → ℝ) (z : Ω → I → Bool) (i j : I)
    (g : SupportPair I → ℝ) (u : Ω) :=
  Real.sqrt |D (exterior (m u) (z u) i j) i j g|

def cost (ν : Measure Ω) (m : Ω → Finset I → ℝ) (z : Ω → I → Bool) (i j : I)
    (g : SupportPair I → ℝ) :=
  ∫ u, root m z i j g u ∂ν

theorem homogeneity (ν : Measure Ω) (m : Ω → Finset I → ℝ) (z : Ω → I → Bool)
    (i j : I) (g : SupportPair I → ℝ) (a : ℝ) :
    cost ν m z i j (a • g) = Real.sqrt |a| * cost ν m z i j g := by
  unfold cost
  rw [←integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [root,D,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,abs_mul,
    Real.sqrt_mul (abs_nonneg a)]

theorem subadditivity (i j : I) {g h : SupportPair I → ℝ}
    (hg : Integrable (root m z i j g) ν) (hh : Integrable (root m z i j h) ν) :
    cost ν m z i j (g+h) ≤ cost ν m z i j g + cost ν m z i j h := by
  unfold cost
  rw [←integral_add hg hh]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) (hg.add hh)
      (Filter.Eventually.of_forall fun u => ?_)
  simp only [root,D,Pi.add_apply,add_mul,sum_add_distrib]
  exact root_triangle _ _

theorem cost_union (ν : Measure Ω) (m : Ω → Finset I → ℝ) (z : Ω → I → Bool)
    (i j : I) (g : Finset I → ℝ) :
    cost ν m z i j (unionWeight g) =
    ∫ u, rootCost (fun u => signed (m u) (z u)) i j g u ∂ν := by
  unfold cost root
  simp_rw [abs_reset]
  rfl

variable [IsProbabilityMeasure ν]

theorem product_bound (hf : FlipLaw ν (fun u => signed (m u) (z u)))
    (hz : ∀ i, Measurable (fun u => z u i)) {i j : I} (hij : i ≠ j)
    (g h : Finset I → ℝ) :
    Integrable (root m z i j (productWeight g h)) ν ∧
    cost ν m z i j (productWeight g h) ≤
      8 * Real.sqrt (avgNorm ν (table m z g) * avgNorm ν (table m z h)) := by
  obtain ⟨hp,h₁⟩ := endpoint_bound hf hz g hij false false
  obtain ⟨hq,h₂⟩ := endpoint_bound hf hz g hij false true
  obtain ⟨hr,h₃⟩ := endpoint_bound hf hz h hij true false
  obtain ⟨hs,h₄⟩ := endpoint_bound hf hz h hij true true
  unfold cost root
  simp_rw [exterior_factor _ _ _ _ hij]
  exact pattern_sqrt (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _) hp hq hr hs h₁ h₂ h₃ h₄

theorem root_integrable (hf : FlipLaw ν (fun u => signed (m u) (z u)))
    (hz : ∀ i, Measurable (fun u => z u i)) (i j : I) (g : SupportPair I → ℝ) :
    Integrable (root m z i j g) ν := by
  have hc (z : I → Bool) (S : Finset I) : character z S * character z S = 1 := by
    rw [character,←prod_mul_distrib]
    exact prod_eq_one fun k _ => by cases z k <;> simp [signBit]
  have hs (S : Finset I) (f : (I → Bool) → (I → Bool)) :
      Statistic (fun u => character (f (z u)) S) := by
    refine ⟨(measurable_of_finite (fun x => character (f x) S)).comp (measurable_pi_lambda _ hz),
      1,fun u => ?_⟩
    exact abs_le.mpr (by constructor <;> nlinarith [hc (f (z u)) S])
  have hm (S : Finset I) : Statistic (fun u => exterior (m u) (z u) i j S) := by
    have he : (fun u => exterior (m u) (z u) i j S) =
        (fun u => signed (m u) (z u) S * character (z u) S * character (reset (z u) i j) S) := by
      funext u
      simp only [exterior,signed,mul_assoc (m u S) (character (z u) S),hc,mul_one]
    rw [he]
    exact stat_mul (stat_mul (hf.bounded S) (hs S id)) (hs S (fun z => reset z i j))
  have h : Statistic (fun u => D (exterior (m u) (z u) i j) i j g) :=
    stat_sum (fun p => stat_mul (stat_const (g p))
      (stat_mul (stat_mul (stat_mul (hm p.1) (hm p.2)) (stat_const (walshSign i p.2)))
        (stat_const (walshSign j p.2 - walshSign j p.1))))
  obtain ⟨b,hb⟩ := h.bound
  apply bounded_int (Real.continuous_sqrt.measurable.comp (meas_abs h.meas)) (B := Real.sqrt b)
  intro u
  change |Real.sqrt (|D (exterior (m u) (z u) i j) i j g|)| ≤ Real.sqrt b
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hb u)

end
end Paper.CycleCircuit.WalshCost
