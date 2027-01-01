import Paper.ChannelsConcrete
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Generality of the Kraus model in S5

A complex-linear channel can be specified by preservation of the trace
and positivity after adjoining an arbitrary finite ancilla.  Its Choi
matrix is obtained by applying the two-dimensional amplification to an
unnormalized Bell projector.  A Gram decomposition gives at most four
Kraus matrices and provides the concrete input to the S5 theorems.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Matrix Finset FinalLayer Paper.ChannelsConcrete
open scoped Matrix ComplexOrder
noncomputable section

abbrev QMap := Mat Qubit →ₗ[ℂ] Mat Qubit

def amplify (Φ : QMap) (n : ℕ) (X : Mat (Fin n × Qubit)) : Mat (Fin n × Qubit) :=
  Matrix.of fun a b => Φ (Matrix.of fun i j => X (a.1,i) (b.1,j)) a.2 b.2

def CPTP (Φ : QMap) : Prop :=
  (∀ X, (Φ X).trace = X.trace) ∧ ∀ n X, X.PosSemidef → (amplify Φ n X).PosSemidef

def elementary (i j : Qubit) : Mat Qubit :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

theorem elementary_trace (i j : Qubit) :
    (elementary i j).trace = if i = j then 1 else 0 := by
  simp [elementary,Matrix.trace,Matrix.diag,ite_and]

theorem elementary_expand (A : Mat Qubit) :
    A = ∑ i, ∑ j, A i j • elementary i j := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply,elementary]

theorem sandwich_elementary (K : Mat Qubit) (i j a b : Qubit) :
    (K * elementary i j * star K) a b = K a i * star (K b j) := by
  simp [Matrix.mul_apply, Matrix.star_apply, elementary, ite_and]

def choi (Φ : QMap) : Mat EdgeSpace :=
  Matrix.of fun a b => Φ (elementary a.1 b.1) a.2 b.2

def bell : Matrix Unit EdgeSpace ℂ :=
  Matrix.of fun _ x => if x.2 = x.1 then 1 else 0

theorem choi_bell (Φ : QMap) : choi Φ = amplify Φ 2 (bellᴴ * bell) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have he : (Matrix.of fun u v => (bellᴴ * bell) (a,u) (b,v)) = elementary a b := by
    ext u v
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,bell,elementary,ite_and]
    split_ifs <;> rfl
  simp only [amplify,choi,Matrix.of_apply,he]

theorem choi_positive {Φ : QMap} (h : CPTP Φ) : (choi Φ).PosSemidef := by
  rw [choi_bell]
  exact h.2 _ _ (posSemidef_conjTranspose_mul_self bell)

/-- A Gram row produces one Kraus matrix by conjugating and reshaping. -/
def reshape (B : Mat EdgeSpace) (t : Fin (Fintype.card EdgeSpace)) : Mat Qubit :=
  Matrix.of fun a i => star (B ((Fintype.equivFin EdgeSpace).symm t) (i,a))

variable {Φ : QMap} {B : Mat EdgeSpace}

theorem gram_entry (h : choi Φ = Bᴴ * B) (i j a b : Qubit) :
    Φ (elementary i j) a b = ∑ t, reshape B t a i * star (reshape B t b j) := by
  change choi Φ (i,a) (j,b) = _
  rw [h,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,reshape,Matrix.of_apply,star_star]
  exact ((Fintype.equivFin EdgeSpace).symm.sum_comp
    (fun v => star (B v (i,a)) * B v (j,b))).symm

theorem gram_complete (ht : ∀ X, (Φ X).trace = X.trace) (h : choi Φ = Bᴴ * B) :
    ∑ t, star (reshape B t) * reshape B t = 1 := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply]
  simp only [eq_comm (a := i) (b := j)]
  rw [Finset.sum_comm,← elementary_trace,← ht]
  simp only [Matrix.trace,Matrix.diag,gram_entry h]
  refine sum_congr rfl fun a _ => ?_
  exact sum_congr rfl fun t _ => by ring

theorem gram_map (h : choi Φ = Bᴴ * B) (X : Mat Qubit) :
    Φ X = ∑ t, reshape B t * X * star (reshape B t) := by
  have he (i j : Qubit) : Φ (elementary i j) =
      ∑ t, reshape B t * elementary i j * star (reshape B t) := by
    ext a b
    simp only [Matrix.sum_apply,sandwich_elementary,gram_entry h]
  conv_lhs => rw [elementary_expand X]
  conv_rhs => arg 2; ext t; rw [elementary_expand X]
  simp only [map_sum,map_smul,he,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => Finset.sum_comm

theorem kraus_of_choi (ht : ∀ X, (Φ X).trace = X.trace) (hp : (choi Φ).PosSemidef) :
    ∃ N : QubitChannel, N.k = 4 ∧ ∀ X, applyChannel N X = Φ X := by
  obtain ⟨B,h⟩ := posSemidef_iff_eq_transpose_mul_self.mp hp
  exact ⟨⟨_,reshape B,gram_complete ht h⟩,by simp [EdgeSpace,Qubit],
    fun X => (gram_map h X).symm⟩

theorem kraus_of_cptp (h : CPTP Φ) :
    ∃ N : QubitChannel, N.k = 4 ∧ ∀ X, applyChannel N X = Φ X :=
  kraus_of_choi h.1 (choi_positive h)

end
end Paper.ReviewBlockorder
