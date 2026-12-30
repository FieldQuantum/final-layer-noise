import Paper.RouteRectanglesTransfer
import Paper.ReviewWholeCauchy

/-!
# The four endpoint values and the physical two-product estimate

Averaging over the four replacements of the endpoint bits preserves the
uniform law for every circuit, before taking the circuit expectation.
Both Cauchy–Schwarz bounds use the same gate and exterior coordinates.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CycleCircuit.WalshCost (lawMean value endpoint endpoint_bound setBits D exterior
  exterior_factor productWeight)
open Paper.ReviewWhole (recordEquiv outside fillEnds joint_cauchy)
open Paper.ShellCut (flipMeasure)
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

theorem four_corners {i j : I} (hij : i ≠ j) (f : (I → Bool) → ℝ) :
    (∑ ab : Bool × Bool, ∫ z, f (setBits z i j ab.1 ab.2) ∂unifBool I) =
      4 * ∫ z, f z ∂unifBool I := by
  have h (z : ↥(outside i j) → Bool) (a b c e : Bool) :
      setBits (fillEnds i j z a b) i j c e = fillEnds i j z c e := by
    funext x
    by_cases hj : x = j
    · subst x
      simp [setBits,fillEnds]
    by_cases hi : x = i
    · subst x
      simp [setBits,fillEnds,hij]
    simp [setBits,fillEnds,hi,hj]
  simp_rw [integral_unifBool]
  rw [←mul_sum,mul_left_comm (4:ℝ),sum_comm]
  congr 1
  rw [← Equiv.sum_comp (recordEquiv hij).symm
    (fun z => ∑ ab : Bool × Bool, f (setBits z i j ab.1 ab.2)),
    ← Equiv.sum_comp (recordEquiv hij).symm f,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [recordEquiv,Equiv.coe_fn_symm_mk,h,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem one_corner {i j : I} (hij : i ≠ j) (f : (I → Bool) → ℝ) (a b : Bool) :
    (∫ z, |f (setBits z i j a b)| ∂unifBool I) ≤ 4 * ∫ z, |f z| ∂unifBool I := by
  rw [←four_corners hij (fun z => |f z|)]
  exact single_le_sum (f := fun ab : Bool × Bool =>
    ∫ z, |f (setBits z i j ab.1 ab.2)| ∂unifBool I)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (mem_univ (a,b))

variable {σ : ℕ → Fin 4} {L d : ℕ} {M : Finset (Site L)}

def corner (i j : ↥M) (g : Finset ↥M → ℝ) (a b : Bool)
    (m : Finset ↥M → ℝ) (z : ↥M → Bool) := value m g (setBits z i j a b)

def physicalMean (σ : ℕ → Fin 4) (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L))
    (F : (Finset ↥M → ℝ) → (↥M → Bool) → ℝ) :=
  ∫ S, lawMean M F (measurement σ L d R S) ∂productHaar (Index σ L d)

theorem physical_corner (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (g : Finset ↥M → ℝ) (a b : Bool) :
    0 ≤ physicalMean σ d R M (fun m z => |corner i j g a b m z|) ∧
      physicalMean σ d R M (fun m z => |corner i j g a b m z|) ≤ 4 * L1 σ d R M g := by
  have hi := (endpoint_bound (flip σ d M) (signs σ d M) g hij a b).1
  have hc := transfer hσ hL hd R (fun m z => |corner i j g a b m z|) hi.abs
  unfold physicalMean L1
  refine ⟨integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _,?_⟩
  rw [←integral_const_mul]
  exact integral_mono hc.1 ((L1_eq hσ hL hd R g).1.const_mul 4)
    (fun S => one_corner hij (value (walsh (Local.Plan.subLaw M (measurement σ L d R S))) g) a b)

theorem physical_cauchy (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (g h : Finset ↥M → ℝ) (a b c e : Bool) :
    let F := corner i j g a b
    let G := corner i j h c e
    let A := physicalMean σ d R M (fun m z => |F m z|)
    let B := physicalMean σ d R M (fun m z => |G m z|)
    let P := fun m z => √|F m z * G m z|
    Integrable (fun S => lawMean M P (measurement σ L d R S)) (productHaar (Index σ L d)) ∧
      physicalMean σ d R M P ≤ √(A * B) ∧ √(A * B) ≤ 4*√(L1 σ d R M g * L1 σ d R M h) := by
  intro F G A B P
  have hf := (endpoint_bound (flip σ d M) (signs σ d M) g hij a b).1
  have hg := (endpoint_bound (flip σ d M) (signs σ d M) h hij c e).1
  obtain ⟨hi,hp⟩ := joint_cauchy hf hg
  have ht := transfer hσ hL hd R P hi
  refine ⟨ht.1,?_,?_⟩
  · unfold A B physicalMean
    rw [ht.2,(transfer hσ hL hd R (fun m z => |F m z|) hf.abs).2,
      (transfer hσ hL hd R (fun m z => |G m z|) hg.abs).2]
    exact hp
  · obtain ⟨hp₀,hp₁⟩ := physical_corner hσ hL hd R hij g a b
    obtain ⟨hq₀,hq₁⟩ := physical_corner hσ hL hd R hij h c e
    refine (Real.sqrt_le_sqrt (mul_le_mul hp₁ hq₁ hq₀ (hp₀.trans hp₁))).trans_eq ?_
    rw [mul_mul_mul_comm,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num)]

/-- The two opposed pairs of corners give the factors four and eight. -/
theorem physical_terms (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (g h : Finset ↥M → ℝ) :
    let P := fun m z => √|corner i j g false false m z * corner i j h true true m z|
    let Q := fun m z => √|corner i j g false true m z * corner i j h true false m z|
    let A := physicalMean σ d R M P
    let B := physicalMean σ d R M Q
    let C := √(L1 σ d R M g * L1 σ d R M h)
    Lcost σ d R M i j (productWeight g h) ≤ A+B ∧ A ≤ 4*C ∧ B ≤ 4*C ∧ A+B ≤ 8*C := by
  intro P Q A B C
  obtain ⟨hp,hp₁,hp₂⟩ := physical_cauchy hσ hL hd R hij g h false false true true
  obtain ⟨hq,hq₁,hq₂⟩ := physical_cauchy hσ hL hd R hij g h false true true false
  have ha : A ≤ 4*C := hp₁.trans hp₂
  have hb : B ≤ 4*C := hq₁.trans hq₂
  refine ⟨?_,ha,hb,by linarith only [ha,hb]⟩
  unfold A B physicalMean Lcost
  rw [←integral_add hp hq]
  apply integral_mono (Lcost_eq hσ hL hd R i j (productWeight g h)).1 (hp.add hq)
  intro S
  simp only [Pi.add_apply,lawMean,integral_unifBool,←mul_add,←sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
  rw [exterior_factor _ g h z hij,sub_eq_add_neg]
  simpa only [abs_neg] using root_triangle
    (corner i j g false false (walsh (Local.Plan.subLaw M (measurement σ L d R S))) z *
      corner i j h true true (walsh (Local.Plan.subLaw M (measurement σ L d R S))) z)
    (-(corner i j g false true (walsh (Local.Plan.subLaw M (measurement σ L d R S))) z *
      corner i j h true false (walsh (Local.Plan.subLaw M (measurement σ L d R S))) z))

end
end Paper.RouteRectangles
