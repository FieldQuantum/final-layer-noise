import Paper.EmpiricalUnsigned
import Paper.ReviewSlidePauli

/-!
# Figure 4b and SM S10. Multiplicity of an unsigned two-qubit action

Uniform sampling of unsigned actions agrees with uniform sampling of
Clifford gates up to global phase for statistics insensitive to the
signs. Each unsigned action has exactly sixteen projective lifts. The
proof expands the relative unitary in the complex Pauli basis.
-/

set_option autoImplicit false

namespace Paper.RouteClifford

open Finset FinalLayer Paper.Empirical.Binary
noncomputable section

def Phased (U V : Gate EdgeSpace) : Prop :=
  ∃ z : ℂ, star z * z = 1 ∧ U.val = z • V.val

private theorem phased_forward {U V : Gate EdgeSpace}
    (hu : CliffordGate U) (hv : CliffordGate V) (h : Phased U V) :
    forward U = forward V := by
  obtain ⟨z,hz,he⟩ := h
  have hc (M : Mat EdgeSpace) : conjugate U M = conjugate V M := by
    rw [conjugate, he, star_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hz, one_smul]
    rfl
  funext a
  apply forward_eq hu
  rw [Transports, hc]
  exact forward_spec hv a

private theorem relative_diagonal {U V : Gate EdgeSpace}
    (hu : CliffordGate U) (hv : CliffordGate V) (he : forward U = forward V)
    (b : PairLabel) : Transports (U * V⁻¹) b b := by
  let a := backward U b
  have hf : forward V a = b := by
    rw [← he]
    exact backward_injective hu (backward_forward hu _)
  have hv' := forward_spec hv a
  rw [hf] at hv'
  have hu' : Transports U b a := backward_spec hu b
  have h : conjugate U (pauli2 b) = conjugate V (pauli2 b) ∨
      conjugate U (pauli2 b) = -conjugate V (pauli2 b) := by
    rcases hu' with g | g <;> rcases hv' with f | f <;> simp [g, f]
  have hc : conjugate V⁻¹ (conjugate V (pauli2 b)) = pauli2 b := by
    rw [← compose_gate, mul_inv_cancel]
    simp [conjugate]
  rw [Transports, compose_gate]
  rcases h with h | h
  · exact Or.inl (by rw [h, hc])
  · exact Or.inr (by rw [h, show conjugate V⁻¹ (-conjugate V (pauli2 b)) =
      -conjugate V⁻¹ (conjugate V (pauli2 b)) by simp [conjugate], hc])

private theorem diagonal_sign {W : Gate EdgeSpace} {a : PairLabel}
    (h : Transports W a a) :
    ∃ r : ℝ, pauli2 a * W.val * pauli2 a = r • W.val := by
  obtain ⟨r,hr⟩ : ∃ r : ℝ, conjugate W (pauli2 a) = r • pauli2 a := by
    rcases h with he | he
    · exact ⟨1, by simpa using he⟩
    · exact ⟨-1, by simpa using he⟩
  refine ⟨r, ?_⟩
  calc
    _ = W.val * conjugate W (pauli2 a) * pauli2 a := by
      rw [conjugate, ← mul_assoc W.val (star W.val * pauli2 a),
        ← mul_assoc W.val (star W.val), show W.val * star W.val = 1 from W.prop.2,
        one_mul]
    _ = _ := by
      rw [hr, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, pauli2_sq, mul_one]

private theorem coefficient_sign {W : Gate EdgeSpace} {a b : PairLabel} {r : ℝ}
    (he : pauli2 a * W.val * pauli2 a = r • W.val)
    (hb : (pauli2 b * W.val).trace ≠ 0) : pairPhase a b = r := by
  have eq := congrArg (fun M : Mat EdgeSpace => (pauli2 b * M).trace) he
  dsimp only at eq
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    pairPhase_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Complex.real_smul, Complex.real_smul] at eq
  exact Complex.ofReal_injective (mul_right_cancel₀ hb eq)

private theorem phase_swap (a b : PairLabel) : pairPhase a b = pairPhase b a := by
  have h (i j : PLabel) : phase i j = phase j i := by
    by_cases he : i = j
    · rw [he]
    · simp [phase, he, Ne.symm he, and_comm]
  rw [pairPhase, pairPhase, h a.1 b.1, h a.2 b.2]

/-- A unitary fixing all Pauli labels without regard to signs has only
one nonzero Pauli coefficient. -/
theorem diagonal_pauli {W : Gate EdgeSpace} (h : ∀ a, Transports W a a) :
    ∃ s : PairLabel, Phased W (faultGate s) := by
  have hr := Paper.ReviewSlide.Pauli.resolution pauli2 pair_frame W.val
  obtain ⟨s,hs⟩ : ∃ s : PairLabel, (pauli2 s * W.val).trace ≠ 0 := by
    by_contra! hz
    simp only [hz, zero_smul, sum_const_zero] at hr
    have hw := (smul_eq_zero.mp hr.symm).resolve_left (by norm_num)
    have hh : W.val * star W.val = 1 := W.prop.2
    rw [hw, zero_mul] at hh
    exact zero_ne_one hh
  have hz (b : PairLabel) (hb : b ≠ s) : (pauli2 b * W.val).trace = 0 := by
    by_contra hn
    apply hb
    apply pairPhase_ext
    intro a
    obtain ⟨r,he⟩ := diagonal_sign (h a)
    rw [phase_swap b a, phase_swap s a, coefficient_sign he hn, coefficient_sign he hs]
  rw [sum_eq_single s (fun b _ hb => by rw [hz b hb, zero_smul]) (by simp)] at hr
  let z := (pauli2 s * W.val).trace / 4
  have hw : W.val = z • pauli2 s := by
    rw [show z = _ from div_eq_inv_mul _ _, ← smul_smul, hr]
    norm_num [smul_smul]
  have hh : star W.val * W.val = 1 := W.prop.1
  rw [hw, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli2_star, pauli2_sq] at hh
  have hi := congrArg (fun A : Mat EdgeSpace => A (0,0) (0,0)) hh
  exact ⟨s,z,by simpa using hi,hw⟩

def signedGate (a : Generator.Action) (s : PairLabel) :=
  faultGate s * representative a

theorem signed_clifford (a : Generator.Action) (s : PairLabel) :
    CliffordGate (signedGate a s) :=
  clifford_mul (clifford_fault s) (representative_clifford a)

theorem signed_forward (a : Generator.Action) (s : PairLabel) :
    forward (signedGate a s) = a.1 := by
  funext i
  rw [signedGate, Generator.forward_mul (clifford_fault _) (representative_clifford _),
    representative_forward]
  exact forward_eq (clifford_fault _) (fault_conjugate s _)

private theorem phase_cancel {U V : Gate EdgeSpace} {s t : PairLabel}
    (h : Phased U (faultGate s * V)) (g : Phased U (faultGate t * V)) : s = t := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨u,_,hf⟩ := g
  have hh := congrArg (fun A : Mat EdgeSpace => A * star V.val) (he.symm.trans hf)
  change (z • (pauli2 s * V.val)) * star V.val = (u • (pauli2 t * V.val)) * star V.val at hh
  rw [Matrix.smul_mul, Matrix.smul_mul, mul_assoc, mul_assoc,
    show V.val * star V.val = 1 from V.prop.2, mul_one, mul_one] at hh
  by_contra hn
  have ht := congrArg (fun A : Mat EdgeSpace => (pauli2 s * A).trace) hh
  dsimp only at ht
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Paper.ReviewSlide.Pauli.orthogonal_pair, Paper.ReviewSlide.Pauli.orthogonal_pair,
    if_pos rfl, if_neg hn, smul_zero, smul_eq_mul] at ht
  have hz' := (mul_eq_zero.mp ht).resolve_right (by norm_num)
  simp [hz'] at hz

/-- One representative for each two-qubit Clifford modulo complex phase,
indexed by its unsigned action and an arbitrary two-qubit Pauli. -/
theorem signed_complete {U : Gate EdgeSpace} (hu : CliffordGate U) :
    ∃! i : Generator.Action × PairLabel, Phased U (signedGate i.1 i.2) := by
  let a := asAction U hu
  let V := representative a
  have hf : forward U = forward V := (representative_forward a).symm
  obtain ⟨s,z,hz,he⟩ := diagonal_pauli (relative_diagonal hu (representative_clifford a) hf)
  have hs : Phased U (signedGate a s) := by
    refine ⟨z,hz,?_⟩
    have h := congrArg (fun A : Mat EdgeSpace => A * V.val) he
    change ((U * V⁻¹) * V).val = (z • (faultGate s).val) * V.val at h
    rw [mul_assoc, inv_mul_cancel, mul_one, Matrix.smul_mul] at h
    exact h
  refine ⟨(a,s),hs,?_⟩
  rintro ⟨b,t⟩ ht
  have hb : b = a := by
    apply Subtype.ext
    exact ((phased_forward hu (signed_clifford b t) ht).trans (signed_forward b t)).symm
  subst b
  exact Prod.ext rfl (phase_cancel ht hs)

theorem signed_count : Nat.card (Generator.Action × PairLabel) = 11520 := by
  rw [Nat.card_prod, Generator.action_count, Nat.card_eq_fintype_card]
  simp [PairLabel, PLabel]

end
end Paper.RouteClifford
