import Paper.Strip

/-! SM S2. Forward contraction of a chain with arbitrary finite bond dimensions.
The input consists of the two boundary vectors and the column kernels. The
counter charges one semiring operation per addition or multiplication, including
the addition to zero. It excludes kernel construction, indexing and bit costs. -/
set_option autoImplicit false
namespace Paper.Contraction
open Finset

variable {R : Type*} [Semiring R]

/-- A dot product with its arithmetic count. -/
def dot : (m : ℕ) → (Fin m → R) → (Fin m → R) → R × ℕ
  | 0, _, _ => (0, 0)
  | m + 1, a, b =>
    let z := dot m (fun i => a i.castSucc) (fun i => b i.castSucc)
    (z.1 + a (Fin.last m) * b (Fin.last m), z.2 + 2)

theorem dot_spec (m : ℕ) (a b : Fin m → R) :
    dot m a b = (∑ i, a i * b i, 2 * m) := by
  induction m with
  | zero => simp [dot]
  | succ m ih => rw [dot, ih, Fin.sum_univ_castSucc, Nat.mul_succ]

variable {D : ℕ → ℕ} (v : Fin (D 0) → R)
  (M : ∀ j, Fin (D j) → Fin (D (j+1)) → R)

/-- Materialize the new vector before the next transfer, sharing the previous
vector across all output entries. The second component is the cumulative cost. -/
def forward : (n : ℕ) → Vector R (D n) × ℕ
  | 0 => (Vector.ofFn v, 0)
  | n + 1 =>
    let prev := forward n
    let row := Vector.ofFn fun y : Fin (D (n+1)) =>
      dot (D n) (fun i => prev.1[i.val]) (fun i => M n i y)
    (Vector.ofFn (fun y => row[y.val].1), prev.2 + ∑ y : Fin (D (n+1)), row[y.val].2)

/-- One assignment to all bonds strictly before cut n, with specified endpoint. -/
def weight : (n : ℕ) → ((j : Fin n) → Fin (D j.val)) → Fin (D n) → R
  | 0, _, y => v y
  | n + 1, p, y =>
    weight n (Fin.init p) (p (Fin.last n)) * M n (p (Fin.last n)) y

private theorem init_snocEquiv {n : ℕ} (α : Fin (n+1) → Type)
    (x : α (Fin.last n)) (p : ∀ j : Fin n, α j.castSucc) :
    Fin.init (Fin.snocEquiv α (x, p)) = p :=
  congrArg Prod.snd ((Fin.snocEquiv α).symm_apply_apply (x, p))

/-- Each entry of the forward vector sums all paths ending at that entry. -/
theorem forward_eq_sum (n : ℕ) (y : Fin (D n)) :
    (forward v M n).1[y.val] = ∑ p, weight v M n p y := by
  induction n with
  | zero => simp [forward, weight]
  | succ n ih =>
    rw [forward, ← Equiv.sum_comp (Fin.snocEquiv (fun i : Fin (n+1) => Fin (D i.val))),
      Fintype.sum_prod_type]
    simp only [Vector.getElem_ofFn, Fin.eta, dot_spec, ih, sum_mul, Fin.snocEquiv_apply,
      weight, init_snocEquiv, Fin.snoc_last]
    rfl

theorem forward_cost (n : ℕ) :
    (forward v M n).2 = 2 * ∑ j ∈ range n, D j * D (j+1) := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    simp only [forward, Vector.getElem_ofFn, dot_spec, ih, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, sum_range_succ]
    ring

/-- Complete the scalar contraction by applying the right boundary. -/
def contract (n : ℕ) (u : Fin (D n) → R) : R × ℕ :=
  let p := forward v M n
  let z := dot (D n) (fun i => p.1[i.val]) u
  (z.1, p.2 + z.2)

/-- Sum of products over all assignments, including both exterior bonds. -/
theorem contract_eq_sum (n : ℕ) (u : Fin (D n) → R) :
    (contract v M n u).1 =
      ∑ p : (j : Fin (n+1)) → Fin (D j.val),
        weight v M n (Fin.init p) (p (Fin.last n)) * u (p (Fin.last n)) := by
  rw [contract, ← Equiv.sum_comp (Fin.snocEquiv (fun i : Fin (n+1) => Fin (D i.val))),
    Fintype.sum_prod_type]
  simp only [dot_spec, forward_eq_sum, sum_mul, Fin.snocEquiv_apply, init_snocEquiv, Fin.snoc_last]
  rfl

theorem contract_cost (n : ℕ) (u : Fin (D n) → R) :
    (contract v M n u).2 = 2 * ((∑ j ∈ range n, D j * D (j+1)) + D n) := by
  simp only [contract, dot_spec, forward_cost, Nat.mul_add]

/-- Uniform bound for variable bond dimensions, including the terminal dot product. -/
theorem contract_bound (n : ℕ) (u : Fin (D n) → R) {B : ℝ}
    (hB : ∀ j ≤ n, (D j : ℝ) ≤ B) :
    ((contract v M n u).2 : ℝ) ≤ 2 * (n * B ^ 2 + B) := by
  rw [contract_cost]
  push_cast
  have h : ∑ j ∈ range n, (D j : ℝ) * D (j+1) ≤ n * B ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ range n, B ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        have h₁ := mem_range.mp hj
        rw [sq]
        exact mul_le_mul (hB j h₁.le) (hB (j+1) h₁) (by positivity)
          ((Nat.cast_nonneg _).trans (hB j h₁.le))
      _ = _ := by simp
  exact mul_le_mul_of_nonneg_left (add_le_add h (hB n le_rfl)) (by norm_num)

open Real FinalLayer Paper.Circuit Paper.Strip Paper.AdaptiveWindow
variable {L d : ℕ}

/-- A D₀-valued label per crossing gate occurrence. Both copies can be
represented by a paired label. This definition specifies only the dimensions. -/
def queryDims (D₀ : ℕ) (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (c : ℕ) : ℕ :=
  D₀ ^ ((wires (queryCone L d U T w i)).filter (crosses c)).length

/-- The cost of a supplied chain on the actual sequence of query cut sizes.
This does not construct those kernels from gates or identify their sum with
the Born probability. -/
theorem query_contract_polynomial {D₀ : ℕ} {K x : ℝ} (hD : 1 ≤ D₀) (hK : 0 ≤ K)
    (hx : 1 ≤ x) (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (i : Site L) :
    let dim := queryDims D₀ U T (window L (K * log x)) i
    let B := exp (log D₀ * d * (5 + 2 * d)) * x ^ ⌈log D₀ * d * (4 * K)⌉₊
    ∀ (a : Fin (dim 0) → R) (A : ∀ j, Fin (dim j) → Fin (dim (j+1)) → R)
      (b : Fin (dim L) → R), ((contract a A L b).2 : ℝ) ≤ 2 * (L * B ^ 2 + B) := by
  intro dim B a A b
  refine contract_bound a A L b (B := B) fun j _ => ?_
  unfold dim queryDims
  rw [Nat.cast_pow]
  exact query_cut_polynomial (D := D₀) (by exact_mod_cast hD) hK hx U T i j

end Paper.Contraction
