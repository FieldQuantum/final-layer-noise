import FinalLayer.GateUpdate
import FinalLayer.Rectangles

/-! Propagation of formal Pauli coefficients through matchings. Every
nonidentity input has a successor in the same edge or on the idle wire.
The argument tracks each marked cell individually, allowing paths to merge. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


open scoped Kronecker

def pairKernel (p q : PairLabel) : ℝ :=
  if p = (0,0) then (if q = (0,0) then 1 else 0)
  else if q = (0,0) then 0 else 1/15

theorem kernel_nonneg (p q : PairLabel) : 0 ≤ pairKernel p q := by
  unfold pairKernel
  split_ifs <;> norm_num

theorem kernel_support {p q : PairLabel} (h : 0 < pairKernel p q) (hp : p ≠ (0,0)) :
    q ≠ (0,0) := by
  rintro rfl
  rw [pairKernel,if_neg hp,if_pos rfl] at h
  exact lt_irrefl _ h

theorem kernel_haar [MeasurableSpace (Gate EdgeSpace)] [MeasurableMul₂ (Gate EdgeSpace)]
    {μ : Measure (Gate EdgeSpace)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F : MatrixTest EdgeSpace) (hi : ∀ p, Integrable (probe F (pauli2 p)) μ)
    (p : PairLabel) :
    (∫ U, probe F (pauli2 p) U ∂μ) =
      ∑ q, pairKernel p q * F (pauli2 q ⊗ₖ pauli2 q) := by
  by_cases hp : p = (0,0)
  · subst p
    simp only [probe,pauli2_zero,Matrix.one_kronecker_one,copies_one,pairKernel,↓reduceIte]
    simp only [ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',mem_univ,↓reduceIte,
      pauli2_zero,Matrix.one_kronecker_one]
    simp
  rw [haar_pauli_update F hi p hp,← Finset.add_sum_erase _ _ (mem_univ ((0,0) : PairLabel))]
  rw [show pairKernel p (0,0) = 0 by rw [pairKernel,if_neg hp,if_pos rfl],zero_mul,zero_add,Finset.sum_div]
  apply sum_congr rfl
  intro q hq
  rw [pairKernel,if_neg hp,if_neg (mem_erase.mp hq).1]
  ring

variable {V : Type} [DecidableEq V]
abbrev Word (V : Type) := V → PLabel
abbrev Matching (V : Type) := Finset (V × V)

def idleWire (E : Matching V) (x : V) := ∀ e ∈ E, x ≠ e.1 ∧ x ≠ e.2

def readPair (p : Word V) (e : V × V) := (p e.1,p e.2)

def layerKernel (E : Matching V) (p q : Word V) : ℝ := by
  classical
  exact if ∀ x, idleWire E x → p x = q x then
    ∏ e ∈ E, pairKernel (readPair p e) (readPair q e) else 0

omit [DecidableEq V] in
theorem layer_positive (E : Matching V) (p q : Word V) : 0 ≤ layerKernel E p q := by
  unfold layerKernel
  split
  · exact prod_nonneg fun _ _ => kernel_nonneg _ _
  exact le_rfl

def nearby (E : Matching V) (x y : V) :=
  x = y ∨ (x,y) ∈ E ∨ (y,x) ∈ E

theorem successor_site {E : Matching V} {p q : Word V}
    (h : 0 < layerKernel E p q) (x : V) (hx : p x ≠ 0) :
    ∃ y, nearby E x y ∧ q y ≠ 0 := by
  classical
  unfold layerKernel at h
  split at h
  case isFalse => exact (lt_irrefl _ h).elim
  case isTrue hi =>
    by_cases hI : idleWire E x
    · exact ⟨x,Or.inl rfl,by rwa [← hi x hI]⟩
    unfold idleWire at hI
    push_neg at hI
    obtain ⟨⟨a,b⟩,he,he'⟩ := hI
    have hp : 0 < pairKernel (readPair p (a,b)) (readPair q (a,b)) := by
      apply lt_of_le_of_ne (kernel_nonneg _ _)
      intro hz
      exact h.ne (prod_eq_zero he hz.symm).symm
    have hpq : readPair p (a,b) ≠ (0,0) := by
      by_cases ha : x = a
      · subst a
        simp [readPair,hx]
      have hb : x = b := he' ha
      subst b
      simp [readPair,hx]
    have hq := kernel_support hp hpq
    have hnear : nearby E x a ∧ nearby E x b := by
      by_cases ha : x = a
      · subst a
        exact ⟨Or.inl rfl,Or.inr (Or.inl he)⟩
      have hb : x = b := he' ha
      subst b
      exact ⟨Or.inr (Or.inr he),Or.inl rfl⟩
    by_cases ha : q a = 0
    · exact ⟨b,hnear.2,fun hb => hq (Prod.ext ha hb)⟩
    exact ⟨a,hnear.1,ha⟩

variable [Fintype V]

def evolve (E : ℕ → Matching V) (c : Word V → ℝ) : ℕ → Word V → ℝ
  | 0 => c
  | t+1 => fun q => ∑ p, evolve E c t p * layerKernel (E t) p q

theorem evolve_mono (E : ℕ → Matching V) {c b : Word V → ℝ} (h : ∀ p, c p ≤ b p)
    (t : ℕ) (q : Word V) : evolve E c t q ≤ evolve E b t q := by
  induction t generalizing q with
  | zero => exact h q
  | succ t ih =>
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (ih p) (layer_positive _ _ _)

theorem evolve_nonneg (E : ℕ → Matching V) {c : Word V → ℝ} (h : ∀ p, 0 ≤ c p)
    (t : ℕ) (q : Word V) : 0 ≤ evolve E c t q := by
  induction t generalizing q with
  | zero => exact h q
  | succ t ih =>
    exact sum_nonneg fun p _ => mul_nonneg (ih p) (layer_positive _ _ _)

def cone (E : ℕ → Matching V) (A : Set V) : ℕ → Set V
  | 0 => A
  | t+1 => {y | ∃ x ∈ cone E A t, nearby (E t) x y}

theorem trace_support (E : ℕ → Matching V) {c : Word V → ℝ} (A : Set V)
    (h : ∀ p, 0 < c p → ∃ x ∈ A, p x ≠ 0)
    (t : ℕ) (q : Word V) (hq : 0 < evolve E c t q) :
    ∃ y ∈ cone E A t, q y ≠ 0 := by
  induction t generalizing q with
  | zero => exact h q hq
  | succ t ih =>
    rw [evolve] at hq
    have hprev : ∃ p, 0 < evolve E c t p * layerKernel (E t) p q := by
      by_contra! hn
      exact not_le_of_gt hq (sum_nonpos fun p _ => hn p)
    obtain ⟨p,hp⟩ := hprev
    have hk := layer_positive (E t) p q
    have hl : 0 < layerKernel (E t) p q := lt_of_le_of_ne hk fun he => by
      rw [← he,mul_zero] at hp
      exact lt_irrefl _ hp
    obtain ⟨x,hx,hp'⟩ := ih p (pos_of_mul_pos_left hp hk)
    obtain ⟨y,hy,hq'⟩ := successor_site hl x hp'
    exact ⟨y,⟨x,hx,hy⟩,hq'⟩

end
end FinalLayer
