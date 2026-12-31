import Paper.ReleaseEvaluation

/-!
# Cancellation of an exactly common integer factor

For an integer gate list, divide every component by a common factor
only when the factor is positive and all divisions are exact. The
projective change of normalization preserves every integer ticket
comparison, including the zero-denominator rule. This permits small
regression inputs with many layers of exactly encoded gates.
-/
set_option autoImplicit false
namespace Paper.ReleaseScale
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery
variable {L k : ℕ}

def quotient (k : ℕ) (x : Pair) : Pair := (x.1 / (k:ℤ), x.2 / (k:ℤ))

def strip (k : ℕ) (g : WordGate L) : WordGate L :=
  let t := _root_.Vector.ofFn fun a : Fin 4 => _root_.Vector.ofFn fun b : Fin 4 =>
    quotient k (g.2.2 (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))
  (g.1,g.2.1,fun a b => t[(finProdFinEquiv a).val][(finProdFinEquiv b).val])

theorem strip_eq (k : ℕ) (g : WordGate L) (a b : EdgeSpace) :
    (strip k g).2.2 a b = quotient k (g.2.2 a b) := by
  simp only [strip,_root_.Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

def valid (k : ℕ) (g : WordGate L) : Bool :=
  decide (∀ a b, k • quotient k (g.2.2 a b) = g.2.2 a b)

theorem multiply (a b : ℕ) (x y : Pair) :
    mul (a • x) (b • y) = (a*b) • mul x y := by
  ext <;> simp [mul,nsmul_eq_mul] <;> ring

theorem advance_eq {g : WordGate L} (hg : valid k g = true)
    {x y : IntegerQuery.Vector L} {c : ℕ} (hx : ∀ z, x z = c • y z) :
    ∀ z, advance x g z = (k*c) • advance y (strip k g) z := by
  have h := of_decide_eq_true hg
  intro z
  rw [advance,advance,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hx, ← multiply,strip_eq]
  exact congrArg (fun p => mul p _) (h _ _).symm

theorem state_eq {gs : List (WordGate L)} (hg : gs.all (valid k) = true) :
    ∀ x, run gs x = k^gs.length • run (gs.map (strip k)) x := by
  induction gs using List.reverseRecOn with
  | nil => intro x; simp
  | append_singleton gs g ih =>
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hg
    simp only [run,List.map_append,List.map_cons,List.map_nil,List.length_append,
      List.length_cons,List.length_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,pow_succ']
    exact advance_eq hg.2 (ih hg.1)

theorem square_eq (c : ℕ) (x : Pair) : square (c • x) = c^2 * square x := by
  simp [square,nsmul_eq_mul,Int.natAbs_mul,mul_pow,mul_add]

theorem numerator_eq {gs : List (WordGate L)} (hg : gs.all (valid k) = true)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (b : Bool) :
    numerator gs A i x b = (k^gs.length)^2 * numerator (gs.map (strip k)) A i x b := by
  rw [numerator,numerator,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [state_eq hg,square_eq]

theorem tickets_eq {c : ℕ} (hc : 0 < c) (b u v : ℕ) :
    tickets b (c*u) (c*v) = tickets b u v := by
  simp only [tickets, ← Nat.mul_add, Nat.mul_eq_zero, Nat.ne_of_gt hc, false_or, Nat.mul_assoc,
    Nat.mul_div_mul_left _ _ hc]

def reduce (k : ℕ) (gs : List (WordGate L)) : List (WordGate L) :=
  if 0 < k ∧ gs.all (valid k) = true then gs.map (strip k) else gs

theorem draw_eq (k : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (b : ℕ) (s : Fin (2^b)) :
    draw (reduce k gs) A i x b s = draw gs A i x b s := by
  unfold reduce
  split
  · next h =>
      rw [draw,draw,numerator_eq h.2 A i x false,numerator_eq h.2 A i x true,
        tickets_eq (show 0 < (k^gs.length)^2 by have := h.1; positivity)]
  · rfl

end Paper.ReleaseScale
