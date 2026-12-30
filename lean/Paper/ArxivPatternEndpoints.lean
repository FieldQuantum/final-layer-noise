import Paper.ArxivPatternBase

/-!
# SM S3, endpoint normalization for a single pattern (lines 1183–1217)

The exterior record omits both endpoints. A fixed pair of bits selects one
of the four slices of the Boolean cube. The restricted Walsh sum is signed,
so we compare absolute values without assuming positivity or a lower bound
on any record probability.
-/

set_option autoImplicit false
namespace Paper.ArxivPattern
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CircuitDisintegration Paper.CycleCircuit
open Paper.ReviewWhole (outside fillEnds recordEquiv bitD)
open scoped Classical
noncomputable section

section Endpoints
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}

/-- One endpoint slice carries weight 1/4. Its absolute mass is bounded by
the sum over the four slices, with equality neither required nor assumed. -/
theorem endpoint_mean (hij : i ≠ j) (f : (I → Bool) → ℝ) (a b : Bool) :
    (∑ z, |f (fillEnds i j z a b) / (2:ℝ)^Fintype.card I|) =
      (1/4:ℝ) * (∫ z, |f (fillEnds i j z a b)| ∂unifBool ↥(outside i j)) ∧
    (1/4:ℝ) * (∫ z, |f (fillEnds i j z a b)| ∂unifBool ↥(outside i j)) ≤
      ∫ x, |f x| ∂unifBool I := by
  have hc : (2:ℝ)^Fintype.card I = (2:ℝ)^Fintype.card ↥(outside i j) * 4 := by
    have hc' : (2:ℕ)^Fintype.card I = (2:ℕ)^Fintype.card ↥(outside i j) * (2*2) := by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod] using
        Fintype.card_congr (recordEquiv hij)
    rw [show (2:ℕ)*2 = 4 by rfl] at hc'
    exact_mod_cast hc'
  have hs : (∑ z, |f (fillEnds i j z a b)|) ≤ ∑ x, |f x| := by
    rw [← Equiv.sum_comp (recordEquiv hij).symm (fun x => |f x|), Fintype.sum_prod_type]
    refine sum_le_sum fun z _ => ?_
    exact single_le_sum (f := fun ab : Bool × Bool => |f (fillEnds i j z ab.1 ab.2)|)
      (fun _ _ => abs_nonneg _) (mem_univ (a, b))
  rw [integral_unifBool, integral_unifBool]
  have he : (∑ z, |f (fillEnds i j z a b) / (2:ℝ)^Fintype.card I|) =
      (1/4:ℝ) * (1 / (2:ℝ)^Fintype.card ↥(outside i j) * ∑ z, |f (fillEnds i j z a b)|) := by
    simp only [abs_div, abs_of_pos (show 0 < (2:ℝ)^Fintype.card I from by positivity),
      ← sum_div]
    rw [hc]
    ring
  refine ⟨he, ?_⟩
  rw [← he]
  simp only [abs_div, abs_of_pos (show 0 < (2:ℝ)^Fintype.card I from by positivity),
    ← sum_div]
  rw [div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Endpoints

variable {L d K : ℕ} {M : Finset (Site L)} {i j : ↥M}

/-- The pattern-restricted signed density, relative to the uniform law. -/
def density (d K : ℕ) (U A : Labels) (p : (↥M → Bool) → ℝ) (x : ↥M → Bool) : ℝ :=
  WalshCost.value (walsh p) (indicator d K U A) x

theorem density_projection {U A : Labels} (hA : A ⊆ U) (p : (↥M → Bool) → ℝ) :
    density d K U A p =
      series (cellTests (signedWalsh p) (ReviewSlide.cellTestList L d K M U A)) := by
  rw [projection _ hA]
  rfl

/-- Walsh inversion with only the specified terms retained. The
normalization is that of the whole measured register. -/
def restricted (d K : ℕ) (U A : Labels) (p : (↥M → Bool) → ℝ) (i j : ↥M)
    (a b : Bool) (z : ↥(outside i j) → Bool) : ℝ :=
  (∑ S ∈ univ.filter (fun S => cells d K U S = A), signedWalsh p (fillEnds i j z a b) S) /
    (2:ℝ)^Fintype.card ↥M

theorem restricted_eq (d K : ℕ) (U A : Labels) (p : (↥M → Bool) → ℝ)
    (i j : ↥M) (a b : Bool) (z : ↥(outside i j) → Bool) :
    restricted d K U A p i j a b z =
      density d K U A p (fillEnds i j z a b) / (2:ℝ)^Fintype.card ↥M := by
  simp [restricted, sum_filter, density, WalshCost.value, indicator, signedWalsh, mul_ite]

/-- With no tests this is the original endpoint entry by Walsh inversion. -/
theorem unrestricted (d K : ℕ) (p : (↥M → Bool) → ℝ) (i j : ↥M)
    (a b : Bool) (z : ↥(outside i j) → Bool) :
    restricted d K ∅ ∅ p i j a b z = p (fillEnds i j z a b) := by
  simp [restricted, cells, walsh_invert]

theorem density_at_ends (d K : ℕ) (U A : Labels) (p : (↥M → Bool) → ℝ)
    (i j : ↥M) (a b : Bool) (z : ↥(outside i j) → Bool) :
    density d K U A p (fillEnds i j z a b) =
      2^Fintype.card ↥M * restricted d K U A p i j a b z := by
  rw [restricted_eq, mul_div_cancel₀ _ (by positivity)]

theorem restricted_mass (d K : ℕ) (U A : Labels) (p : (↥M → Bool) → ℝ)
    (hij : i ≠ j) (a b : Bool) :
    (∑ z, |restricted d K U A p i j a b z|) =
      (1/4:ℝ) * (∫ z, |density d K U A p (fillEnds i j z a b)| ∂unifBool ↥(outside i j)) ∧
    (1/4:ℝ) * (∫ z, |density d K U A p (fillEnds i j z a b)| ∂unifBool ↥(outside i j)) ≤
      ∫ x, |density d K U A p x| ∂unifBool ↥M := by
  simp only [restricted_eq]
  exact endpoint_mean hij _ a b

/-- The four entries in the determinant have specified endpoint bits.
Each product uses a common exterior record and a common measurement law. -/
theorem restricted_determinant (d K : ℕ) (U A B : Labels) (p : (↥M → Bool) → ℝ)
    (hij : i ≠ j) (z : ↥(outside i j) → Bool) :
    bitD (walsh p) i j (fun q => if (cells d K U q.1, cells d K U q.2) = (A, B)
      then 1 else 0) z =
      restricted d K U A p i j false false z * restricted d K U B p i j true true z -
      restricted d K U A p i j false true z * restricted d K U B p i j true false z := by
  rw [joint_eq, bitD, WalshCost.exterior_factor _ _ _ _ hij]
  simp only [restricted_eq, density, fillEnds, WalshCost.setBits, div_mul_div_comm,
    ← sub_div, sq]

end
end Paper.ArxivPattern
