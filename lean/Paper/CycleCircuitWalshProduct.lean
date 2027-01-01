import Paper.CycleCircuitWalshSigns

/-!
# Product multipliers and the exact geometric mean

Both Walsh copies use the same random parameter. The limiting argument
also covers projected series whose mean absolute value is zero.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.WalshCost
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.CircuitDisintegration
open scoped Classical
noncomputable section

variable {I Ω : Type} [DecidableEq I] [Fintype I]

open Filter Topology

variable [MeasurableSpace Ω] {ν : Measure Ω}

theorem pattern_sqrt {a b : ℝ} {p q r s : Ω → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : Integrable p ν) (hq : Integrable q ν) (hr : Integrable r ν) (hs : Integrable s ν)
    (h₁ : (∫ u, |p u| ∂ν) ≤ 4*a) (h₂ : (∫ u, |q u| ∂ν) ≤ 4*a)
    (h₃ : (∫ u, |r u| ∂ν) ≤ 4*b) (h₄ : (∫ u, |s u| ∂ν) ≤ 4*b) :
    Integrable (patternCost p q r s) ν ∧
    (∫ u, patternCost p q r s u ∂ν) ≤ 8 * Real.sqrt (a*b) := by
  have H (ε : ℝ) (he : 0 < ε) :
      Integrable (patternCost p q r s) ν ∧
      (∫ u, patternCost p q r s u ∂ν) ≤ 8 * Real.sqrt ((a+ε)*(b+ε)) := by
    have hA : exp (log (a+ε)) = a+ε := exp_log (by positivity)
    have hB : exp (log (b+ε)) = b+ε := exp_log (by positivity)
    have hx := pattern_cost (a := log (a+ε)) (b := log (b+ε))
      ⟨hp,by rw [hA]; linarith⟩ ⟨hq,by rw [hA]; linarith⟩
      ⟨hr,by rw [hB]; linarith⟩ ⟨hs,by rw [hB]; linarith⟩
    have hroot (x : ℝ) : Real.sqrt (exp x) = exp (x/2) := by
      have he : exp x = exp (x/2)^2 := by rw [sq,←exp_add,add_halves]
      rw [he,Real.sqrt_sq (exp_pos _).le]
    rw [←hA,←hB,←exp_add,hroot]
    exact hx
  refine ⟨(H 1 zero_lt_one).1,?_⟩
  have ht : Tendsto (fun ε : ℝ => 8 * Real.sqrt ((a+ε)*(b+ε))) (𝓝[>] 0)
      (𝓝 (8 * Real.sqrt (a*b))) := by
    have ht : ContinuousAt (fun ε : ℝ => 8 * Real.sqrt ((a+ε)*(b+ε))) 0 := by fun_prop
    simpa using (ht.continuousWithinAt (s := Set.Ioi 0)).tendsto
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => (H ε hε).2)

def value (m : Finset I → ℝ) (g : Finset I → ℝ) (z : I → Bool) :=
  ∑ S, m S * character z S * g S

theorem factor (m : Finset I → ℝ) (g h : Finset I → ℝ) (z : I → Bool) (i j : I) :
    D (signed m z) i j (productWeight g h) =
      value m g z * value m h (invertBit (invertBit z i) j) -
      value m g (invertBit z j) * value m h (invertBit z i) := by
  unfold D value
  rw [Fintype.sum_prod_type,sum_mul,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  simp only [productWeight,kernel,signed,character_flip]
  ring

def setBits (z : I → Bool) (i j : I) (a b : Bool) :=
  Function.update (Function.update z i a) j b

omit [Fintype I] in
theorem invert_left {i j : I} (hij : i ≠ j) (z : I → Bool) :
    invertBit (reset z i j) i = setBits z i j true false := by
  unfold reset setBits invertBit
  rw [Function.update_of_ne hij,Function.update_self,Function.update_comm hij]
  simp
  rw [Function.update_comm hij]

omit [Fintype I] in
theorem invert_right (i j : I) (z : I → Bool) (a : Bool) :
    invertBit (setBits z i j a false) j = setBits z i j a true := by
  simp [invertBit,setBits]

theorem exterior_factor (m : Finset I → ℝ) (g h : Finset I → ℝ)
    (z : I → Bool) {i j : I} (hij : i ≠ j) :
    D (exterior m z i j) i j (productWeight g h) =
      value m g (setBits z i j false false) * value m h (setBits z i j true true) -
      value m g (setBits z i j false true) * value m h (setBits z i j true false) := by
  rw [exterior,factor,invert_left hij,invert_right]
  change value m g (setBits z i j false false) * _ -
    value m g (invertBit (setBits z i j false false) j) * _ = _
  rw [invert_right]

variable {m : Ω → Finset I → ℝ} {z : Ω → I → Bool}

def table (m : Ω → Finset I → ℝ) (z : Ω → I → Bool) (g : Finset I → ℝ) :=
  scaleCoeff (fun u => signed (m u) (z u)) g

def endpoint (m : Ω → Finset I → ℝ) (z : Ω → I → Bool)
    (g : Finset I → ℝ) (i j : I) (a b : Bool) (u : Ω) :=
  value (m u) g (setBits (z u) i j a b)

omit [MeasurableSpace Ω] in
theorem endpoint_value (g : Finset I → ℝ) {i j : I} (hij : i ≠ j) (a b : Bool) (u : Ω) :
    let T := table m z g
    endpoint m z g i j a b u =
      if z u i = a then
        if z u j = b then series T u else series (switchBit T j) u
      else if z u j = b then series (switchBit T i) u
      else series (switchBit (switchBit T i) j) u := by
  have he (x : I → Bool) (k : I) (a : Bool) :
      Function.update x k a = if x k = a then x else invertBit x k := by
    by_cases h : x k = a
    · rw [if_pos h,←h]
      simp
    · rw [if_neg h,invertBit]
      have h' : a = !x k := by cases a <;> cases hk : x k <;> simp_all
      rw [h']
  have hji : invertBit (z u) i j = z u j := Function.update_of_ne hij.symm _ _
  unfold endpoint setBits
  rw [he (z u),he]
  by_cases hl : z u i = a <;> by_cases hr : z u j = b <;>
    simp only [hl,hr,if_pos,if_neg,if_false,if_true,hji,value,series,table,signed,switchBit,
      scaleCoeff,character_flip]
  all_goals refine sum_congr rfl fun S _ => ?_
  all_goals ring

theorem ite_integrable {c : Ω → Prop} [DecidablePred c] (hc : MeasurableSet {u | c u})
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun u => if c u then f u else g u) ν := by
  have he : (fun u => if c u then f u else g u) = {u | c u}.piecewise f g := by
    funext u
    by_cases h : c u <;> simp [Set.piecewise,h]
  rw [he]
  exact Integrable.piecewise hc hf.integrableOn hg.integrableOn

variable [IsProbabilityMeasure ν]

theorem endpoint_bound (hf : FlipLaw ν (fun u => signed (m u) (z u)))
    (hz : ∀ i, Measurable (fun u => z u i)) (g : Finset I → ℝ)
    {i j : I} (hij : i ≠ j) (a b : Bool) :
    Integrable (endpoint m z g i j a b) ν ∧
    (∫ u, |endpoint m z g i j a b u| ∂ν) ≤ 4 * avgNorm ν (table m z g) := by
  have hT : FlipLaw ν (table m z g) := flip_scaled hf g
  have hi := flip_scaled hT (walshSign i)
  have hj := flip_scaled hT (walshSign j)
  have hij' := flip_scaled hi (walshSign j)
  have hm (k : I) (c : Bool) : MeasurableSet {u | z u k = c} :=
    (hz k) (measurableSet_singleton c)
  have he : endpoint m z g i j a b = fun u =>
      if z u i = a then
        if z u j = b then series (table m z g) u else series (switchBit (table m z g) j) u
      else if z u j = b then series (switchBit (table m z g) i) u
      else series (switchBit (switchBit (table m z g) i) j) u :=
    funext (endpoint_value g hij a b)
  have heint : Integrable (endpoint m z g i j a b) ν := by
    rw [he]
    exact ite_integrable (hm i a)
      (ite_integrable (hm j b) (stat_int (flip_stat hT)) (stat_int (flip_stat hj)))
      (ite_integrable (hm j b) (stat_int (flip_stat hi)) (stat_int (flip_stat hij')))
  refine ⟨heint,corner_norm hT (i := i) (j := j) heint ?_⟩
  intro u
  rw [he]
  dsimp only
  split_ifs <;> tauto

end
end Paper.CycleCircuit.WalshCost
