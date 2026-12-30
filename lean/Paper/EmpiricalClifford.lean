import Paper.AllToAllMoments
import Paper.EmpiricalRank

/-!
# SM S10. From Clifford gates to the binary rank calculation

A Clifford gate is specified locally by its action on the sixteen Hermitian
two-qubit Paulis. Conjugating a word through the actual two-qubit gate
application transports its squared expectation. At the zero input this
square is precisely 0 or 1. The rank test therefore applies to each circuit,
without an assumption about the random distribution over Clifford gates.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.AllToAll Paper.Sampler
open scoped Kronecker
noncomputable section

def CliffordGate (U : Gate EdgeSpace) : Prop :=
  ∀ a : PairLabel, ∃ b : PairLabel, conjugate U (pauli2 a) = pauli2 b ∨
    conjugate U (pauli2 a) = -pauli2 b

theorem clifford_one : CliffordGate 1 := by
  intro a
  exact ⟨a, Or.inl (by simp [conjugate])⟩

theorem clifford_mul {U W : Gate EdgeSpace} (hu : CliffordGate U) (hw : CliffordGate W) :
    CliffordGate (U * W) := by
  intro a
  obtain ⟨b, hb⟩ := hu a
  obtain ⟨c, hc⟩ := hw b
  refine ⟨c, ?_⟩
  rw [compose_gate]
  rcases hb with hb | hb
  · rwa [hb]
  · rw [hb, show conjugate W (-pauli2 b) = -conjugate W (pauli2 b) by simp [conjugate]]
    rcases hc with hc | hc
    · exact Or.inr (by rw [hc])
    · exact Or.inl (by rw [hc, neg_neg])

private theorem single_conjugate (a b : PLabel) :
    pauli a * pauli b * pauli a = pauli b ∨
    pauli a * pauli b * pauli a = -pauli b := by
  by_cases ha : a = 0
  · exact Or.inl (by rw [ha, pauli_zero, one_mul, mul_one])
  by_cases hb : b = 0
  · exact Or.inl (by rw [hb, pauli_zero, mul_one, pauli_sq])
  by_cases he : a = b
  · exact Or.inl (by rw [he, pauli_sq, one_mul])
  exact Or.inr (by rw [pauli_anti a b ha hb he, neg_mul, mul_assoc, pauli_sq, mul_one])

def faultGate (a : PairLabel) : Gate EdgeSpace :=
  ⟨pauli2 a, unitary.mem_iff.mpr (by rw [pauli2_star, pauli2_sq]; exact ⟨rfl,rfl⟩)⟩

theorem fault_conjugate (a b : PairLabel) :
    conjugate (faultGate a) (pauli2 b) = pauli2 b ∨
    conjugate (faultGate a) (pauli2 b) = -pauli2 b := by
  simp only [conjugate, faultGate, pauli2_star]
  unfold pauli2
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rcases single_conjugate a.1 b.1 with h | h <;>
    rcases single_conjugate a.2 b.2 with g | g <;> rw [h,g]
  · exact Or.inl rfl
  · right; ext; simp [Matrix.kronecker_apply]
  · right; ext; simp [Matrix.kronecker_apply]
  · left; ext; simp [Matrix.kronecker_apply]

theorem clifford_fault (a : PairLabel) : CliffordGate (faultGate a) :=
  fun b => ⟨b, fault_conjugate a b⟩

variable {V : Type} [DecidableEq V] [Fintype V]

theorem transport_explicit (ψ : State V) {e : V × V} (he : e.1 ≠ e.2)
    {U : Gate EdgeSpace} (p : Word V) {b : PairLabel}
    (hb : conjugate U (pauli2 (readPair p e)) = pauli2 b ∨
      conjugate U (pauli2 (readPair p e)) = -pauli2 b) :
    pauliSquare (applyGate e U ψ) p = pauliSquare ψ (writePair p e b) := by
  have h := edgeTrace2_rotateCopies (pure ψ) (fun _ => 1) p he U
  have ht : rotateCopies U (pauli2 (readPair p e) ⊗ₖ pauli2 (readPair p e)) =
      pauli2 b ⊗ₖ pauli2 b := by
    rw [copies_tensor]
    rcases hb with hb | hb
    · rw [hb]
    · rw [hb]
      ext
      simp [Matrix.kronecker_apply]
  rw [ht, edgeTrace2_pauli2 _ _ he] at h
  change (form (reduced (applyGateAux e U (pure ψ)) (fun _ => 1)) p).re ^ 2 =
    (form (reduced (pure ψ) (fun _ => 1)) (writePair p e b)).re ^ 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rw [h]
  · rw [h, Complex.neg_re, neg_sq]

theorem transport_square (ψ : State V) {e : V × V} (he : e.1 ≠ e.2)
    {U : Gate EdgeSpace} (hu : CliffordGate U) (p : Word V) :
    ∃ q : Word V, pauliSquare (applyGate e U ψ) p = pauliSquare ψ q := by
  obtain ⟨b,hb⟩ := hu (readPair p e)
  exact ⟨writePair p e b, transport_explicit ψ he p hb⟩

theorem clifford_square (gs : List (V × V × Gate EdgeSpace))
    (hg : ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ CliffordGate g.2.2) (p : Word V) :
    pauliSquare (applyGateList gs (ketZero V)) p = 0 ∨
      pauliSquare (applyGateList gs (ketZero V)) p = 1 := by
  induction gs using List.reverseRecOn generalizing p with
  | nil =>
    rw [show applyGateList [] (ketZero V) = ketZero V from rfl, pauliSquare_zero]
    unfold productOn zeroSite
    rw [Finset.prod_ite_zero]
    split
    · exact Or.inr prod_const_one
    · exact Or.inl rfl
  | append_singleton gs g ih =>
    obtain ⟨he, hc⟩ := hg g (by simp)
    obtain ⟨q,hq⟩ := transport_square (applyGateList gs (ketZero V))
      (e := (g.1, g.2.1)) he hc p
    have hh : applyGateList (gs ++ [g]) (ketZero V) =
        applyGate (g.1,g.2.1) g.2.2 (applyGateList gs (ketZero V)) := by
      simp [applyGateList]
    rw [hh,hq]
    exact ih (fun a ha => hg a (by simp [ha])) q

theorem clifford_spectrum (gs : List (V × V × Gate EdgeSpace))
    (hg : ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ CliffordGate g.2.2) :
    DiscreteSpectrum (bornProb (applyGateList gs (ketZero V))) := by
  intro A hA
  have h := clifford_square gs hg (wordZ A)
  rw [pauliSquare_wordZ] at h
  exact h.resolve_left (pow_ne_zero _ hA)

variable {L d : ℕ}

/-- Exact rank formula at any depth, any retained set, and any width for
the four-matching circuit. -/
theorem clifford_rank (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) (T : Finset (Site L)) (w : ℕ) :
    let p := circuitBorn L d U
    let e := ∑ i ∈ T, rankSite (directions p) T w i
    (∑ i ∈ T, bitError p T w i) = e ∧ tv (marginalDist p T) (rowSampler p T w) ≤ e := by
  intro p e
  have hd : DiscreteSpectrum p := by
    apply clifford_spectrum
    intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨(circuitEdges_proper (List.get_mem _ j)).1, hu j⟩
  have hn := circuitBorn_nonneg L d U
  have hs := circuitBorn_sum L d U
  have he := rank_sum hn hs hd T w
  exact ⟨he, (row_tv_bit_bound hn hs T w).trans_eq he⟩

end
end Paper.Empirical.Binary
