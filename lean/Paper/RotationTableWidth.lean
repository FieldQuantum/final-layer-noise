import Paper.RotationTableExpr

/-!
# Uniform intermediate bounds for the integer rotation table

The bound covers both components of every expression node, including the
addition before nearest division. Matrix entries are counted for every gate
occurrence, even if neither endpoint is being rotated.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.GatePrecision
open Paper.FinitePrecision Paper.OracleInput

variable {L d r u v : ℕ}

theorem SingleClose.size {W : Gate Qubit} {z : SingleCode} (h : SingleClose r W z)
    (a b : Qubit) : max (z a b).1.natAbs (z a b).2.natAbs ≤ 2^(r+2) := by
  have aux (k : ℤ) (hk : |(k : ℝ) / (2 : ℝ)^(r+1)| ≤ 2) :
      k.natAbs ≤ 2^(r+2) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^(r+1)),
      div_le_iff₀ (by positivity), ← Int.cast_abs, ← Int.cast_natAbs, mul_comm, ← pow_succ] at hk
    exact_mod_cast hk
  exact max_le (aux _ ((Complex.abs_re_le_norm _).trans (h.norm a b)))
    (aux _ ((Complex.abs_im_le_norm _).trans (h.norm a b)))

theorem literal_bounded {a : Pair} (h : max a.1.natAbs a.2.natAbs ≤ 2^u) :
    (literal a).Bounded u := max_le_iff.mp h

theorem PairExpr.Bounded.plus {x y : PairExpr} (hx : x.Bounded u) (hy : y.Bounded u) :
    (plus x y).Bounded (u+1) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

theorem PairExpr.Bounded.times {x y : PairExpr} (hx : x.Bounded u) (hy : y.Bounded v) :
    (times x y).Bounded (u+v+1) :=
  ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2), (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩

theorem four_bounded {f : EdgeSpace → PairExpr} (hf : ∀ c, (f c).Bounded u) :
    (four f).Bounded (u+2) :=
  ((hf _).plus (hf _)).plus ((hf _).plus (hf _))

theorem rescale_bounded {x : Expr} (hx : x.Bounded (3*r+40)) :
    (rescale r x).Bounded (3*r+41) := by
  let h := Expr.word (2^(2*r+31))
  have hh : h.Bounded (2*r+31) := by
    change ((2 : ℤ)^(2*r+31)).natAbs ≤ 2^(2*r+31)
    rw [Int.natAbs_pow]
    exact le_rfl
  have htwo : (Expr.word 2).Bounded 1 := by rw [Expr.Bounded]; decide
  apply (hx.add (hh.mono (by omega))).quot ((htwo.mul hh).mono (by omega))
  change (0 : ℤ) < 2 * 2^(2*r+31)
  positivity

/-- Every intermediate signed component, including the quotient operands,
has magnitude at most 2^(3r+41). -/
theorem entryExpr_bounded {A B : Gate Qubit} {U : Gate EdgeSpace}
    {x y : SingleCode} {z : Code}
    (hx : SingleClose (r+10) A x) (hy : SingleClose (r+10) B y)
    (hz : Close (r+10) U z) (a b : EdgeSpace) :
    (entryExpr r x y z a b).Bounded (3*r+41) := by
  let f := fun c : EdgeSpace =>
    times (times (literal (x a.1 c.1)) (literal (y a.2 c.2))) (literal (z c b))
  have hterm (c : EdgeSpace) : (f c).Bounded (3*r+38) := by
    have h := ((literal_bounded (hx.size a.1 c.1)).times
      (literal_bounded (hy.size a.2 c.2))).times (literal_bounded (hz.size c b))
    rw [show r+10+2+(r+10+2)+1+(r+10+2)+1 = 3*r+38 by omega] at h
    exact h
  have hraw := four_bounded hterm
  exact ⟨rescale_bounded hraw.1, rescale_bounded hraw.2⟩

/-- The actual arithmetic expression after the two last-touching tests. -/
def preparedExpr (r : ℕ)
    (htouch : ∀ v, (touchingIndices (circuitEdges L d) v).Nonempty)
    (w : Site L → SingleCode) (z : Input L d) (k : Fin (circuitEdges L d).length) :
    EdgeSpace → EdgeSpace → PairExpr :=
  let e := (circuitEdges L d).get k
  entryExpr r
    (if lastGate (circuitEdges L d) e.1 (htouch e.1) = k then w e.1 else identityCode (r+10))
    (if lastGate (circuitEdges L d) e.2 (htouch e.2) = k then w e.2 else identityCode (r+10))
    (z k)

variable (r : ℕ) (htouch : ∀ v, (touchingIndices (circuitEdges L d) v).Nonempty)
  (w : Site L → SingleCode) (z : Input L d)

theorem preparedExpr_value (k : Fin (circuitEdges L d).length) (a b : EdgeSpace) :
    (preparedExpr r htouch w z k a b).value = prepare r htouch w z k a b :=
  entryExpr_value r _ _ _ a b

theorem preparedExpr_ops (k : Fin (circuitEdges L d).length) (a b : EdgeSpace) :
    (preparedExpr r htouch w z k a b).1.ops = 42 ∧
    (preparedExpr r htouch w z k a b).2.ops = 42 :=
  entryExpr_ops r _ _ _ a b

/-- All entries of all occurrences. The count includes re-evaluation of
shared operands and covers only the integer arithmetic after endpoint selection. -/
def arithmeticOps : ℕ :=
  ∑ k, ∑ a, ∑ b, ((preparedExpr r htouch w z k a b).1.ops +
    (preparedExpr r htouch w z k a b).2.ops)

theorem arithmeticOps_eq :
    arithmeticOps r htouch w z = 1344 * (circuitEdges L d).length := by
  simp only [arithmeticOps, fun k a b => (preparedExpr_ops r htouch w z k a b).1,
    fun k a b => (preparedExpr_ops r htouch w z k a b).2,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    EdgeSpace, Qubit, Fintype.card_prod]
  ring

theorem arithmeticOps_le : arithmeticOps r htouch w z ≤ 1344 * (d * (L*L)) := by
  rw [arithmeticOps_eq]
  exact Nat.mul_le_mul_left _ (gate_count L d)

theorem preparedExpr_bounded {U : Gates L d} {W : Site L → Gate Qubit}
    (hU : Answers U (r+10) z) (hW : ∀ v, SingleClose (r+10) (W v) (w v))
    (k : Fin (circuitEdges L d).length) (a b : EdgeSpace) :
    (preparedExpr r htouch w z k a b).Bounded (3*r+41) := by
  have hsel (v : Site L) (P : Prop) [Decidable P] :
      SingleClose (r+10) (if P then W v else 1)
        (if P then w v else identityCode (r+10)) := by
    by_cases h : P
    · simpa only [if_pos h] using hW v
    · simpa only [if_neg h] using identity_close (r+10)
  let e := (circuitEdges L d).get k
  exact entryExpr_bounded
    (hsel e.1 (lastGate (circuitEdges L d) e.1 (htouch e.1) = k))
    (hsel e.2 (lastGate (circuitEdges L d) e.2 (htouch e.2) = k)) (hU k) a b

end Paper.RotationTable
