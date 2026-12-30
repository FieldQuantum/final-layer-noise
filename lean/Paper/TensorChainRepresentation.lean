import Paper.TensorChainLocal
import Paper.OracleInputError

/-!
# A single representation theorem for partial contractions

The sublists for distinct times are independent. The summands of each
dot product can be drawn from any subset, covering partial sums in either
direction. These obligations concern the complex values represented by the
integer operations. The numerators actually used by the machine already
have the smaller bounds in TensorCost.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Dyadic
open Finset FinalLayer Paper.Circuit Paper.TensorCost
open Paper.IntegerQuery (WordGate)
noncomputable section

variable {L d : ℕ}

structure Common (ls : Layers L d) (r : ℕ) (A : Finset (Site L)) (w : ℕ)
    (i : Site L) (x : Site L → Bool) (s : Bool) : Prop where
  idle : ∀ v h (u : List GaussianInt), u.Sublist (idleTerms ls v h) →
    Representable L d r (u.map GaussianInt.toComplex).prod
  products : ∀ j < L, ∀ (a b : Fin (dim w d i)) (u : List GaussianInt)
      (gs : Fin d → List (WordGate L)), u.Sublist (wireTerms ls A w i x s j a) →
      (∀ t, (gs t).Sublist (slice ls j t)) →
      Representable L d r ((u.map GaussianInt.toComplex).prod *
        ∏ t, coefficientProduct r w i (j := j) a b t (gs t))
  entries : ∀ j < L, ∀ a b, Representable L d r (decoded ls r A w i x s j a b)
  vectors : ∀ j ≤ L, ∀ b, Representable L d r (vector ls r A w i x s j b)
  sums : ∀ j < L, ∀ b I, Representable L d r
      (∑ a ∈ I, vector ls r A w i x s j a * decoded ls r A w i x s j a b)
  endSums : ∀ I : Finset (Fin (dim w d i)), Representable L d r
      (∑ a ∈ I, vector ls r A w i x s L a * (if a.val = 0 then 1 else 0))
  result : Representable L d r (transfer (dim w d i) L (decoded ls r A w i x s)).1

variable (ls : Layers L d) (r : ℕ) (A : Finset (Site L)) (w : ℕ)
  (i : Site L) (x : Site L → Bool) (s : Bool)

theorem common_denominator (hm : WordsBounded ls r)
    (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) :
    Common ls r A w i x s where
  idle v h _ hu := idle_denominator ls r v h hu
  products _ hj a b _ _ hu hg := chunk_denominator ls r A w i x s hm hc a b hj hu hg
  entries _ hj a b := entry_denominator ls r A w i x s hm hc a b hj
  vectors := vector_denominator ls r A w i x s hm hc
  sums := partial_denominator ls r A w i x s hm hc
  endSums := terminal_denominator ls r A w i x s hm hc
  result := transfer_denominator ls r A w i x s hm hc

theorem decoded_joint (hm : ∀ t, Matching (ls t))
    (hn : ∀ t, ∀ g ∈ ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (transfer (dim w d i) L (decoded ls r A w i x s)).1 =
      (FinitePrecision.joint (bornProb (OracleInput.decoded r (List.ofFn ls).flatten))
        A i x s : ℂ) := by
  have h := transfer_scale ls r A w i x s
  rw [transfer_eq_numerator ls A w i x s hm hn hs, map_natCast] at h
  have hr := congrArg Complex.ofReal
    (OracleInput.numerator_eq (List.ofFn ls).flatten r A i x s)
  push_cast at hr
  have he (g : ℕ) : unitScale r ^ g = ((2:ℂ)^IntegerQuery.exponent r g)^2 := by
    rw [scale_exp, Nat.mul_assoc 2, Nat.mul_comm 2, pow_mul]
    rfl
  rw [hr, he] at h
  exact mul_right_cancel₀
    (show ((2:ℂ)^IntegerQuery.exponent r (List.ofFn ls).flatten.length)^2 ≠ 0 by norm_num)
    h.symm

end
end Paper.TensorChain.Dyadic
