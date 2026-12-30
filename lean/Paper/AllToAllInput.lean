import Paper.AllToAllDensity
import Mathlib.MeasureTheory.Integral.Pi

/-! # The product of independent Haar-rotated input states

The first column of each U(2) gate is the single-qubit input. A one-qubit
Haar calculation gives the diagonal Pauli moments. The same sign symmetry
as at the circuit output removes every off-diagonal moment. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.HaarMeasure
noncomputable section

def localMoment (a : PLabel) (W : Gate Qubit) : ℝ :=
  (conjugate W (pauli a) 0 0).re

theorem localMoment_real (a : PLabel) (W : Gate Qubit) :
    conjugate W (pauli a) 0 0 = (localMoment a W : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  have h : star (conjugate W (pauli a)) = conjugate W (pauli a) := by
    rw [conjugate,StarMul.star_mul,StarMul.star_mul,pauli_star,star_star,mul_assoc]
  exact congrArg (fun M : Mat Qubit => M 0 0) h

theorem continuous_localMoment (a : PLabel) : Continuous (localMoment a) := by
  unfold localMoment conjugate
  exact Complex.continuous_re.comp (by fun_prop)

def inputTest : MatrixTest Qubit where
  toFun A := (A (0,0) (0,0)).re
  map_zero' := rfl
  map_add' _ _ := rfl

theorem input_probe (a : PLabel) (W : Gate Qubit) :
    probe inputTest (pauli a) W = localMoment a W ^ 2 := by
  rw [probe,copies_tensor]
  change (conjugate W (pauli a) 0 0 * conjugate W (pauli a) 0 0).re = _
  rw [localMoment_real]
  simp [sq]

theorem localMoment_average (a : PLabel) :
    (∫ W, localMoment a W ^ 2 ∂haarU2) = relaxedSite true a := by
  by_cases ha : a = 0
  · subst a
    simp [localMoment,conjugate,pauli_zero,unitary.coe_star_mul_self,
      Matrix.one_apply,relaxedSite]
  have hc (p : PLabel) : Continuous (probe inputTest (pauli p)) := by
    simp_rw [show probe inputTest (pauli p) = fun W => localMoment p W ^ 2
      from funext (input_probe p)]
    exact (continuous_localMoment p).pow 2
  have h := concrete_haar_qubit inputTest hc a ha
  simp_rw [input_probe] at h
  rw [h]
  norm_num [inputTest,relaxedSite,ha,copySwap,Matrix.one_apply]

variable {V : Type} [DecidableEq V] [Fintype V]

def productInput (W : V → Gate Qubit) : State V := applyAllSingles W (ketZero V)

theorem input_amplitude (W : V → Gate Qubit) (x : Config V) :
    productInput W x = ∏ i, (W i).val (x i) 0 := by
  simp [productInput,applyAllSingles_apply,ketZero]

theorem continuous_productInput : Continuous (productInput (V := V)) := by
  refine continuous_pi fun x => ?_
  simp_rw [input_amplitude]
  exact continuous_finset_prod _ fun i _ =>
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_subtype_val.comp (continuous_apply i)))

theorem moment_product (W : V → Gate Qubit) (p : Word V) :
    moment (productInput W) p = ∏ i, localMoment (p i) (W i) := by
  let A := W⁻¹ * (pauliGate ∘ p) * W
  have he : applyAllSingles (pauliGate ∘ p) (productInput W) =
      applyAllSingles W (productInput A) := by
    simp only [productInput,A,all_compose,← mul_assoc,mul_inv_cancel,one_mul]
  rw [moment_inner,he,productInput,all_inner]
  have hz : innerState (ketZero V) (productInput A) =
      ((∏ i, localMoment (p i) (W i) : ℝ) : ℂ) := by
    rw [innerState,Complex.ofReal_prod]
    simp [ketZero,input_amplitude]
    exact prod_congr rfl fun i _ => localMoment_real (p i) (W i)
  rw [hz,Complex.ofReal_re]

def inputHaar (V : Type) [Fintype V] : Measure (V → Gate Qubit) :=
  Measure.pi (fun _ : V => haarU2)

instance (V : Type) [Fintype V] : IsProbabilityMeasure (inputHaar V) := by
  unfold inputHaar
  infer_instance

theorem input_square (p : Word V) :
    (∫ W, moment (productInput W) p ^ 2 ∂inputHaar V) =
      expand (seed univ) p := by
  simp_rw [moment_product,← prod_pow]
  letI : MeasureSpace (Gate Qubit) := ⟨haarU2⟩
  letI : SigmaFinite (volume : Measure (Gate Qubit)) :=
    inferInstanceAs (SigmaFinite haarU2)
  have h : (∫ W, ∏ i, localMoment (p i) (W i) ^ 2 ∂inputHaar V) =
      ∏ i, ∫ W, localMoment (p i) W ^ 2 ∂haarU2 :=
    integral_fintype_prod_eq_prod V (E := fun _ => Gate Qubit)
      (fun i W => localMoment (p i) W ^ 2)
  rw [h,expand,← relaxed_expansion]
  simp [relaxed,color,localMoment_average]

theorem input_mixed (p q : Word V) :
    (∫ W, moment (productInput W) p * moment (productInput W) q ∂inputHaar V) =
      if p = q then expand (seed univ) p else 0 := by
  split
  · rename_i he
    subst q
    simpa only [sq] using input_square p
  rename_i hn
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  obtain ⟨a,ha⟩ := opposite_sign hv
  let A := localPauli v a
  have hmp : MeasurePreserving (MeasurableEquiv.mulLeft A) (inputHaar V) (inputHaar V) :=
    measurePreserving_pi (fun _ => haarU2) (fun _ => haarU2)
      (fun i => measurePreserving_mul_left haarU2 (A i))
  have hshift (W : V → Gate Qubit) : productInput (MeasurableEquiv.mulLeft A W) =
      applyAllSingles A (productInput W) := (all_compose _ _ _).symm
  have h := hmp.integral_comp' (fun W => moment (productInput W) p * moment (productInput W) q)
  simp only [hshift,A,moment_local] at h
  simp_rw [mul_mul_mul_comm (commSign a (p v)) _ (commSign a (q v)),ha] at h
  rw [integral_const_mul] at h
  linarith

/-- The independent random product input has the constant swap seed. -/
theorem input_density (u v : TwoStrings V) :
    (∫ W, tensorEntry (density (productInput W)) u v ∂inputHaar V) =
      (1/4 : ℂ)^Fintype.card V * ∑ H, (seed univ H : ℂ) * partialSwap H u v := by
  refine density_of_mixed _ _ ?_ input_mixed _ _
  intro p q
  have hc := ((continuous_moment p).mul (continuous_moment q)).comp
    (continuous_productInput (V := V))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The one-site instance is exactly (I + F)/6 in computational coordinates. -/
theorem input_single (u v : TwoStrings Unit) :
    (∫ W, tensorEntry (density (productInput W)) u v ∂inputHaar Unit) =
      ((1 : Mat (TwoStrings Unit)) u v + copySwap (Config Unit) u v) / 6 := by
  rw [input_density]
  have hs : (univ : Finset (Finset Unit)) = {∅, univ} := by decide
  rw [hs,sum_insert (by decide),sum_singleton]
  have h₁ : exchangeSites ∅ u = u := by ext i <;> simp [exchangeSites,patched]
  have h₂ : exchangeSites univ u = u.swap := by ext i <;> simp [exchangeSites,patched]
  have h₃ : (v = u.swap) ↔ (u = v.swap) := by
    constructor <;> intro h <;> rw [h,Prod.swap_swap]
  simp only [partialSwap,Matrix.of_apply,h₁,h₂,h₃,eq_comm (a := v) (b := u),
    seed_univ,copySwap,Matrix.one_apply,Fintype.card_unit]
  push_cast
  ring

end
end Paper.AllToAll
