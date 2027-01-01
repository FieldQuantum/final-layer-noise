import Paper.DepthProofHaarSplit

/-!
# The partial swap as reduced purity at an active slice

The swap pairing is a contraction of a two-copy matrix. Splitting basis
strings into a subset and its complement evaluates that contraction as
the trace of the square of the reduced matrix. The identity holds before
taking the auxiliary Haar average.
-/
set_option autoImplicit false

namespace Paper.DepthProof.Moment

open FinalLayer Finset MeasureTheory Paper.AllToAll Paper.Circuit
noncomputable section

section Register
variable {V : Type} [DecidableEq V] [Fintype V]

def splitString (H : Finset V) :
    Config V ≃ Config ↥H × Config {i : V // i ∉ H} :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ H) (fun _ => Qubit)

def reducedOn (H : Finset V) (ρ : Mat (Config V)) : Mat (Config ↥H) :=
  Matrix.of fun x y => ∑ z, ρ ((splitString H).symm (x,z)) ((splitString H).symm (y,z))

theorem swap_trace (H : Finset V) (ρ : Mat (Config V)) :
    (∑ z : TwoStrings V, tensorEntry ρ (exchangeSites H z) z) =
      ((reducedOn H ρ)^2).trace := by
  let J := (splitString H).symm
  have he (i j : Config ↥H) (x y : Config {k : V // k ∉ H}) :
      exchangeSites H (J (i,x),J (j,y)) = (J (j,x),J (i,y)) := by
    ext k <;> by_cases h : k ∈ H <;>
      simp [J,splitString,Equiv.piEquivPiSubtypeProd,exchangeSites,patched,h]
  rw [Fintype.sum_prod_type,← Equiv.sum_comp J,pow_two,Matrix.trace]
  simp only [Fintype.sum_prod_type,Matrix.diag_apply,Matrix.mul_apply,reducedOn,
    Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  simp_rw [← Equiv.sum_comp J (fun y => tensorEntry ρ (exchangeSites H (_,y)) (_,y))]
  simp only [Fintype.sum_prod_type,he,tensorEntry]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

theorem trace_contraction (H : Finset V) (M : Mat (TwoStrings V)) :
    (M * partialSwap H).trace = ∑ z, M (exchangeSites H z) z := by
  rw [Matrix.trace_mul_comm,Matrix.trace]
  apply sum_congr rfl
  intro z _
  simp [Matrix.mul_apply,partialSwap]

theorem product_swap (H : Finset V) (W : V → Gate Qubit) :
    (∑ z : TwoStrings V, tensorEntry (density (productInput W)) (exchangeSites H z) z) = 1 := by
  let ψ := productInput W
  have hnorm : (∑ x, ψ x * star (ψ x)) = 1 := by
    have h := congrArg (fun r : ℝ => (r:ℂ)) (Auxiliary.product_normalized W)
    simp only [ψ,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum]
    simpa only [Complex.ofReal_one,normSqState] using h
  have hmul (x y : Config V) :
      ψ (patched H x y) * ψ (patched H y x) = ψ x * ψ y := by
    simp only [ψ,input_amplitude,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ H <;> simp [patched,hi,mul_comm]
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ x, ψ x * star (ψ x)) * ∑ y, ψ y * star (ψ y) := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      change (ψ (patched H x y) * star (ψ x)) * (ψ (patched H y x) * star (ψ y)) = _
      rw [mul_mul_mul_comm,hmul,mul_mul_mul_comm (ψ x) (ψ y)]
    _ = _ := by rw [hnorm,mul_one]

end Register

open Paper.SwapScheduleConcrete

variable {V : Labels}

def unitEquiv (V : Labels) : TwoStrings ↥V ≃ Double V where
  toFun := withUnit
  invFun z := (z.1.1,z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem basis_trace (H : Finset ↥V) (M : Mat (Double V)) :
    (M * basis V (sites H)).trace =
      ∑ z, M (withUnit (exchangeSites H z)) (withUnit z) := by
  rw [Matrix.trace_mul_comm,Matrix.trace,← Equiv.sum_comp (unitEquiv V)]
  apply sum_congr rfl
  intro z _
  rw [Matrix.diag_apply,Matrix.mul_apply,← Equiv.sum_comp (unitEquiv V)]
  simp only [unitEquiv,Equiv.coe_fn_mk,basis_entry,partialSwap,Matrix.of_apply,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]

private theorem integrable_tensor (ks : List (↥V × ↥V)) (u v : TwoStrings ↥V) :
    Integrable (fun ξ => tensorEntry (density (Auxiliary.evolve ks ξ)) u v)
      (Auxiliary.law ks) := by
  have hc (x : Config ↥V) : Continuous (fun ξ => Auxiliary.evolve ks ξ x) :=
    (continuous_apply x).comp (Auxiliary.continuous_evolve ks)
  have h (x y : Config ↥V) :
      Continuous (fun ξ => density (Auxiliary.evolve ks ξ) x y) :=
    (hc x).mul (hc y).star
  exact ((h u.1 v.1).mul (h u.2 v.2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem HaarMoment.average_purity {a : Labels → ℝ} {es : List Edge} (h : HaarMoment V es a)
    (Y : Labels) (hY : Y ⊆ V) :
    ∃ ks : List (↥V × ↥V), ks.map project = es ∧ (∀ e ∈ ks, e.1 ≠ e.2) ∧
      (omega V a * basis V Y).trace =
        ∫ ξ, ((reducedOn (wires V Y) (density (Auxiliary.evolve ks ξ)))^2).trace
          ∂Auxiliary.law ks := by
  obtain ⟨ks,hk,hp,he⟩ := h
  refine ⟨ks,hk,hp,?_⟩
  have hs : sites (wires V Y) = Y := image_wires hY
  have ht := basis_trace (wires V Y) (omega V a)
  rw [hs] at ht
  rw [ht]
  simp_rw [← swap_trace]
  rw [integral_finset_sum _ fun _ _ => integrable_tensor ks _ _]
  exact sum_congr rfl fun _ _ => (he _ _).symm

/-- Explicit one-wire normalizations for the two output choices. -/
theorem output_single (v : Point) (S : Labels) :
    let F := basis {v} {v}
    let Y := basis {v} S
    (1 : Mat (Double {v})).trace = 4 ∧ F.trace = 2 ∧
      (4:ℂ)⁻¹ * (Y * ((2/3:ℂ) • (1 + F))).trace = 1 ∧
      ((4:ℂ)⁻¹ * Y.trace).re ≤ 1 := by
  have hI : basis {v} ∅ = 1 := by simp [basis,wires,ShellCut.F_empty]
  have hi := normalized_pairing {v} ∅ ∅
  have hf := normalized_pairing {v} {v} ∅
  have hy := normalized_pairing {v} S ∅
  have ht := normalized_pairing {v} S {v}
  rw [hI,Matrix.mul_one] at hi hf hy
  simp [overlap,matchFactor] at hf
  rw [card_singleton,pow_one,overlap,prod_singleton,matchFactor,if_pos (by simp),Complex.ofReal_one] at hi
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 4*hi
  · linear_combination 4*hf
  · rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_add,
      smul_eq_mul]
    by_cases h : v ∈ S <;> simp [overlap,matchFactor,h] at hy ht <;>
      linear_combination 2/3*hy + 2/3*ht
  · by_cases h : v ∈ S <;> simp [overlap,matchFactor,h] at hy <;> rw [hy] <;> norm_num

end
end Paper.DepthProof.Moment
