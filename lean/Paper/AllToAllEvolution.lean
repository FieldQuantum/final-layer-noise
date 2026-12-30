import Paper.AllToAllAbsorb

/-! # S8 two-copy evolution, including the initial product twirl

At positive depth the product input and the all-zero input give exactly
the same second moment, by right invariance of the physical gate law.
At zero depth the product ensemble gives the uniform swap seed. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.SpecialUnitary
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

def productEntry (W : V → Gate Qubit) (σ : Schedule V d) (u v : TwoStrings V) : ℂ :=
  ∫ S, tensorEntry (density
    (applyGateList (zipGates (edges σ) (embed S)) (productInput W))) u v
    ∂productHaar (Fin (edges σ).length)

theorem productEntry_pos (hd : 0 < d) (W : V → Gate Qubit)
    (σ : Schedule V d) (u v : TwoStrings V) :
    productEntry W σ u v =
      ∫ S, tensorEntry (density (state (edges σ) (embed S))) u v
        ∂productHaar (Fin (edges σ).length) :=
  absorb_input_integral (edges σ) (proper_edges σ) (schedule_covers hd σ) W
    (fun A => tensorEntry A u v)

theorem productEntry_zero (W : V → Gate Qubit) (σ : Schedule V 0) (u v : TwoStrings V) :
    productEntry W σ u v = tensorEntry (density (productInput W)) u v := by
  have h {es : List (V × V)} (he : es = []) (U : GateTable es) :
      applyGateList (zipGates es U) (productInput W) = productInput W := by
    subst es
    simp [zipGates, applyGateList]
  simp [productEntry,h (edges_zero σ)]

def productSecondMoment (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) :
    Mat (TwoStrings V) :=
  Matrix.of fun u v => ∫ W,
    (Fintype.card (Schedule V d) : ℂ)⁻¹ * ∑ σ : Schedule V d, productEntry W σ u v
    ∂inputHaar V

theorem productSecondMoment_pos (V : Type) [LinearOrder V] [Fintype V] (hd : 0 < d) :
    productSecondMoment V d = secondMoment V d := by
  ext u v
  simp [productSecondMoment,productEntry_pos hd,secondMoment]

theorem weights_zero (H : Finset V) : weights 0 H = (2/3 : ℝ)^Fintype.card V := by
  unfold weights
  simp_rw [edges_zero]
  haveI : Nonempty (Schedule V 0) := ⟨Fin.elim0⟩
  rw [avg_const]
  exact seed_univ H

/-- Exact matrix identity in the product-input formulation of S8.
The weights are the averages over the independently sampled matchings. -/
theorem two_copy_evolution (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) :
    productSecondMoment V d = (1/4 : ℂ)^Fintype.card V •
      ∑ H : Finset V, (weights d H : ℂ) • partialSwap H := by
  by_cases hd : 0 < d
  · exact (productSecondMoment_pos V hd).trans (secondMoment_eq V hd)
  have h : d = 0 := by omega
  subst d
  ext u v
  have hc : Fintype.card (Schedule V 0) = 1 := by simp [Schedule,Fintype.card_fun]
  simp only [productSecondMoment,Matrix.of_apply,productEntry_zero,sum_const,
    card_univ,hc,Nat.cast_one,one_smul,inv_one,one_mul,input_density,Matrix.smul_apply,
    Matrix.sum_apply,smul_eq_mul,weights_zero,seed_univ]

end
end Paper.AllToAll
