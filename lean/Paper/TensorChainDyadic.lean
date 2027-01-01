import Paper.TensorCostEvent
import Paper.TensorChainNormalize

/-!
# Common factors for every partial contraction

These identities hold for arbitrary input words, including different
approximations at repeated occurrences of an edge. A transfer entry
receives the denominators of just those gates assigned to its column.
A partial sum in an inner product therefore has a denominator independent
of the summation index or the chosen summation order.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Dyadic
open Finset FinalLayer Paper.Circuit Paper.TensorCost Paper.Contraction
open Paper.IntegerQuery (WordGate)
open Paper.GatePrecision (coeff)
noncomputable section

variable {L d : ℕ}

def unitScale (r : ℕ) : ℂ := ((2:ℂ)^(r+1))^2

theorem scale_exp (r k : ℕ) : unitScale r ^ k = (2:ℂ) ^ (2*(r+1)*k) := by
  rw [Nat.mul_comm 2, pow_mul (2:ℂ) _ k, pow_mul (2:ℂ) (r+1)]
  rfl

def gateValue (r : ℕ) (t : Fin d) (g : WordGate L) (u v : Hist d) : ℂ :=
  coeff r g.2.2 ((u t.succ).1, (v t.succ).1) ((u t.castSucc).1, (v t.castSucc).1) *
    star (coeff r g.2.2 ((u t.succ).2, (v t.succ).2)
      ((u t.castSucc).2, (v t.castSucc).2))

private theorem coeff_scale (r : ℕ) (c : GatePrecision.Code) (a b : EdgeSpace) :
    GaussianInt.toComplex (asGI (c a b)) = coeff r c a b * (2:ℂ)^(r+1) := by
  rw [GaussianInt.toComplex_def₂, ← show ((2:ℝ) : ℂ) = 2 by norm_num, ← Complex.ofReal_pow]
  apply Complex.ext <;> simp only [asGI, coeff, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] <;> field_simp

theorem gate_scale (r : ℕ) (t : Fin d) (g : WordGate L) (u v : Hist d) :
    GaussianInt.toComplex (gate t g u v) = gateValue r t g u v * unitScale r := by
  simp only [gate, map_mul, GaussianInt.toComplex_star, coeff_scale r,
    map_pow, map_ofNat, gateValue, Complex.star_def, unitScale]
  ring

/-- Also valid for sublists of the occurrence list. -/
theorem product_scale (r : ℕ) (t : Fin d) (l : List (WordGate L)) (h : Site L → Hist d) :
    GaussianInt.toComplex ((l.map fun g => gate t g (h g.1) (h g.2.1)).prod) =
      (l.map fun g => gateValue r t g (h g.1) (h g.2.1)).prod * unitScale r ^ l.length := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, gate_scale r, ih, List.length_cons,
      pow_succ]
    ring

variable (ls : Layers L d) (r : ℕ) (A : Finset (Site L))
  (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool)

def decoded : ℕ → Fin (dim w d i) → Fin (dim w d i) → ℂ :=
  column ls (fun v u => GaussianInt.toComplex (wire ls A i x s v u)) (gateValue r) w i

def used (j : ℕ) : ℕ := ∑ k ∈ range j, columnCount ls k

theorem used_succ (j : ℕ) : used ls (j+1) = used ls j + columnCount ls j := sum_range_succ _ _

theorem used_full : used ls L = (List.ofFn ls).flatten.length := sum_columnCount ls

theorem used_mono : Monotone (used ls) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [used_succ]
  exact Nat.le_add_right _ _

theorem column_scale (j : ℕ) (a b : Fin (dim w d i)) :
    GaussianInt.toComplex (plain (chargedKernel ls A w i x s) j a b) =
      decoded ls r A w i x s j a b * unitScale r ^ columnCount ls j := by
  rw [chargedKernel_value]
  unfold kernel decoded column
  rw [map_mul, map_prod]
  simp_rw [fun t => product_scale r t (slice ls j t) (adjacent w d i j a b)]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, columnCount, ← mul_assoc]
  split <;> simp [map_prod]

def vector (n : ℕ) (a : Fin (dim w d i)) : ℂ :=
  (forward (D := fun _ => dim w d i) (fun _ => 1) (decoded ls r A w i x s) n).1[a.val]

theorem vector_succ (n : ℕ) (b : Fin (dim w d i)) :
    vector ls r A w i x s (n+1) b =
      ∑ a, vector ls r A w i x s n a * decoded ls r A w i x s n a b := by
  simp only [vector, forward, Vector.getElem_ofFn, dot_spec]

theorem vector_scale (n : ℕ) (b : Fin (dim w d i)) :
    GaussianInt.toComplex (entryAt (chargedKernel ls A w i x s) n b) =
      vector ls r A w i x s n b * unitScale r ^ used ls n := by
  induction n generalizing b with
  | zero => simp [vector, forward, used, entryAt, chargedForward]
  | succ n ih =>
    rw [entryAt_succ, vector_succ, used_succ, pow_add, map_sum, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [map_mul, ih, column_scale ls r]
    ring

theorem partial_scale (n : ℕ) (b : Fin (dim w d i)) (I : Finset (Fin (dim w d i))) :
    let M := chargedKernel ls A w i x s
    GaussianInt.toComplex (∑ a ∈ I, entryAt M n a * plain M n a b) =
      (∑ a ∈ I, vector ls r A w i x s n a * decoded ls r A w i x s n a b) *
        unitScale r ^ used ls (n+1) := by
  dsimp only
  rw [used_succ, pow_add, map_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [map_mul, vector_scale ls r, column_scale ls r]
  ring

theorem terminal_scale (I : Finset (Fin (dim w d i))) :
    let M := chargedKernel ls A w i x s
    GaussianInt.toComplex (∑ a ∈ I, entryAt M L a * rightBoundary a) =
      (∑ a ∈ I, vector ls r A w i x s L a * (if a.val = 0 then 1 else 0)) *
        unitScale r ^ used ls L := by
  dsimp only
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [map_mul, vector_scale ls r, rightBoundary]
  split <;> simp

theorem transfer_scale :
    GaussianInt.toComplex (chargedTransfer (chargedKernel ls A w i x s) L).1 =
      (transfer (dim w d i) L (decoded ls r A w i x s)).1 *
        unitScale r ^ (List.ofFn ls).flatten.length := by
  rw [transfer_end, terminal_scale ls r, used_full, transfer, contract, dot_spec]
  rfl

end
end Paper.TensorChain.Dyadic
