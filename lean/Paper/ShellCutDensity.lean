import Paper.ShellCutOperator

/-!
# Mixed and entangled cut states

A trace-one positive matrix is allowed on the entire cut register.
The signed swap calculation is done after multiplying the local
coefficient bounds. No independence of the cut state is required.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset Matrix FinalLayer
open scoped ComplexOrder Matrix.L2OpNorm Kronecker
noncomputable section

section Density
variable {D : Type} [Fintype D] [DecidableEq D] {ρ : Mat D}

theorem density_trace_bound (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Mat D) :
    ‖(ρ * A).trace‖ ≤ ‖A‖ := by
  let U := hρ.1.eigenvectorUnitary
  let l := hρ.1.eigenvalues
  let Λ := diagonal (fun i => (l i : ℂ))
  have hd : ρ = U.val * Λ * star U.val := hρ.1.spectral_theorem
  have hsum : ∑ i, l i = 1 := by
    rw [hd, trace_mul_cycle, unitary.coe_star_mul_self, one_mul] at ht
    have h' := congrArg Complex.re ht
    simpa only [Λ,trace_diagonal,Complex.re_sum,Complex.ofReal_re,Complex.one_re] using h'
  let B := star U.val * A * U.val
  have hn : ‖B‖ = ‖A‖ := by
    rw [show B = star U.val * A * U.val from rfl,
      CStarRing.norm_mul_mem_unitary _ U.prop,
      CStarRing.norm_mem_unitary_mul _ (unitary.star_mem U.prop)]
  have he : (ρ * A).trace = (Λ * B).trace := by
    rw [hd, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [B,Matrix.mul_assoc]
  rw [he]
  simp only [Λ, Matrix.trace,diag_apply,diagonal_mul]
  calc
    _ ≤ ∑ i, ‖(l i : ℂ) * B i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, l i * ‖A‖ := by
      refine sum_le_sum fun i _ => ?_
      have hl : 0 ≤ l i := hρ.eigenvalues_nonneg i
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left ((WalshProduct.entry_le_opNorm B i i).trans_eq hn) hl
    _ = ‖A‖ := by rw [← Finset.sum_mul,hsum,one_mul]

omit [DecidableEq D] in
theorem density_pair (hρ : ρ.PosSemidef) : (ρ ⊗ₖ ρ).PosSemidef := by
  obtain ⟨A,hA⟩ := posSemidef_iff_eq_transpose_mul_self.mp hρ
  refine posSemidef_iff_eq_transpose_mul_self.mpr ⟨A ⊗ₖ A,?_⟩
  have hm : (A ⊗ₖ A)ᴴ = Aᴴ ⊗ₖ Aᴴ := by
    ext i j
    simp [kroneckerMap_apply,star_mul']
  rw [hA,hm,Matrix.mul_kronecker_mul]

end Density

variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
  {ρ : Mat (Register W B)}

theorem signed_trace_real (hρ : ρ.PosSemidef) (p : Word W) (z : B → ℝ) :
    (ρ * jointPauli p z).trace = ((ρ * jointPauli p z).trace.re : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,
    (jointPauli_hermitian p z).eq,hρ.1.eq,trace_mul_comm]

theorem swap_trace_expansion (ρ : Mat (Register W B)) (H : Finset W) (z : B → ℝ) :
    ((ρ ⊗ₖ ρ) * jointSwap H z).trace =
      ∑ p, (swapCoeff H p : ℂ) * (ρ * jointPauli p z).trace ^ 2 := by
  rw [← jointSwap_expansion,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul,← Matrix.mul_kronecker_mul,trace_smul,trace_kronecker,
    smul_eq_mul,sq]

theorem density_swap [Nonempty B] (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (H : Finset W) {z : B → ℝ} (hz : ∀ b, |z b| = 1) :
    ∑ p, swapCoeff H p * (ρ * jointPauli p z).trace.re ^ 2 ≤ 1 := by
  have ht' : (ρ ⊗ₖ ρ).trace = 1 := by rw [trace_kronecker,ht,one_mul]
  have hb := density_trace_bound (density_pair hρ) ht' (jointSwap H z)
  have he : ((ρ ⊗ₖ ρ) * jointSwap H z).trace =
      ((∑ p, swapCoeff H p * (ρ * jointPauli p z).trace.re ^ 2 : ℝ) : ℂ) := by
    rw [swap_trace_expansion,Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← signed_trace_real hρ p z]
  rw [he,jointSwap_norm H hz, Complex.norm_real,Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

/-- Pair the pointwise retained coefficients with a single mixed density
matrix on the union of all the boxes and the auxiliary register. -/
theorem density_restricted [Nonempty B] (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {z : B → ℝ} (hz : ∀ b, |z b| = 1)
    (U : Finset W) (e : ℕ → W × W) (t : ℕ) (he : ∀ j < t, (e j).1 ≠ (e j).2)
    {c : Word W → ℝ} (hc : ∀ p, c p ≤ relaxed U p) :
    let b := evolve (fun j => {e j}) c t
    (∑ q, b q * (ρ * jointPauli q z).trace.re ^ 2) ≤
      ∑ H ∈ retainedLabels b, swapFlow U e t H := by
  intro b
  refine (sum_le_sum (s := univ) fun q _ => mul_le_mul_of_nonneg_right
    (restricted_bound U e t he hc q) (sq_nonneg _)).trans ?_
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun H _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (flow_nonneg U e t H) (density_swap hρ ht H hz)

namespace Cut

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d) (M : Finset (Paper.Circuit.Site L))
  (keep : Finset ↥(C.allowed ∩ M) → Prop) (h : Nonempty C.Wire)

theorem mixed_input (a : C.Pattern M) {ρ : Mat (Register C.Wire C.Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let b := C.inputCoeff M keep h a
    (∑ q, b q * (ρ * jointPauli q (C.sign M a)).trace.re ^ 2) ≤
      ∑ H ∈ retainedLabels b, swapFlow C.relaxedSites (C.edge h) C.activeList.length H :=
  density_restricted hρ ht (C.sign_abs M a) _ _ _ (C.edge_proper h)
    (fun p => (selected_bound C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a) p).2)

end Cut

/-- Rank-one density of the actual conditional input vector, with
the auxiliary indices retained. -/
def jointDensity (ψ : Config W → B → ℂ) : Mat (Register W B) :=
  of fun a b => ψ a.1 a.2 * star (ψ b.1 b.2)

omit [DecidableEq B] in
theorem jointDensity_pos (ψ : Config W → B → ℂ) : (jointDensity ψ).PosSemidef := by
  let V : Matrix (Register W B) Unit ℂ := of fun x _ => ψ x.1 x.2
  have he : jointDensity ψ = V * Vᴴ := by
    ext x y
    simp [jointDensity,V,Matrix.mul_apply]
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq B] in
theorem jointDensity_trace (ψ : Config W → B → ℂ)
    (hn : ∑ x, ∑ a, ‖ψ x a‖ ^ 2 = 1) : (jointDensity ψ).trace = 1 := by
  simp only [Matrix.trace,diag_apply,jointDensity,of_apply,Fintype.sum_prod_type,
    Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum,hn,
    Complex.ofReal_one]

/-- The reduced form used by the conditional Haar calculation is the
trace of the signed Pauli against the full rank-one cut density. -/
theorem jointDensity_pauli (ψ : Config W → B → ℂ) (z : B → ℝ) (p : Word W) :
    (jointDensity ψ * jointPauli p z).trace = form (reduced ψ z) p := by
  rw [trace_mul_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,jointDensity,jointPauli,of_apply,
    Fintype.sum_prod_type,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,
    form,reduced,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
  ring

theorem measuredSquare_trace {Ξ : Type} (ψ : Ξ → Config W → B → ℂ)
    (z : B → ℝ) (p : Word W) (ξ : Ξ) :
    measuredSquare ψ z p ξ =
      (jointDensity (ψ ξ) * jointPauli p z).trace.re ^ 2 := by
  rw [jointDensity_pauli]
  rfl

end
end Paper.ShellCut
