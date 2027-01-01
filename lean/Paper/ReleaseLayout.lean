import Paper.ReleaseEncoding

/-!
# Total bit count for the uniform finite-input sampler

Count the tolerance prefix once, one sign and one fixed-width magnitude
per cell of the two tables, and every random bit of the three sweeps.
The public layout and depth-dependent program constants are fixed. This
is an input and randomness bound, not a bound on working memory.
-/
set_option autoImplicit false
namespace Paper.ReleaseEncoding
open Finset Paper.NewBranch Paper.ReleaseUniform
open Paper.RouteCostModel (Call digits call_count)
open Paper.OracleInput (bits scale request digitFactor noise_request)
open Paper.AccuracyInput (read read_spec)
open Paper.UniformAccuracy (FullTape)
variable {σ : ℕ → Fin 4} {L d n M W k : ℕ} {R : ℝ} {b : ℕ → Bool}

def count (σ : ℕ → Fin 4) (L d m M : ℕ) :=
  m + length σ L d M + length σ L d 4 + tapeBits (L*L) M

/-- This counts the ambient bit strings. Some prefixes do not encode
a positive tolerance and some tables fail the approximation test. -/
theorem count_card (σ : ℕ → Fin 4) (L d m M : ℕ) :
    Fintype.card ((Fin m → Bool) × Tables σ L d M × FullTape L M) =
      2 ^ count σ L d m M := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi_const,
    Fintype.card_bool, tape_size, Fintype.card_prod, alphabet, alphabet]
  simp only [count,pow_add,mul_assoc]

def budget (d k W : ℕ) := (k+W) + 2*((16*d+1)*(W+3)) + (1+6*W)

theorem table_length (hn : 1 ≤ L*L) (hd : ∀ i : Call σ L d, digits M i + 1 ≤ W*(L*L)) :
    length σ L d M ≤ (16*d+1)*(W+3)*(L*L)^2 := by
  let n := L*L
  have hsize : Fintype.card (Call σ L d) ≤ (16*d+1)*n :=
    (call_count σ L d).2.2.trans (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left hn _)
  have ht (i : Call σ L d) : digits M i + 1 + 3 ≤ (W+3)*n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (hd i) (Nat.le_mul_of_pos_right 3 hn)
  calc
    _ ≤ ∑ _i : Call σ L d, (W+3)*n := sum_le_sum (fun i _ => ht i)
    _ = Fintype.card (Call σ L d) * ((W+3)*n) := by simp
    _ ≤ ((16*d+1)*n) * ((W+3)*n) := Nat.mul_le_mul_right _ hsize
    _ = _ := by unfold n; ring

theorem scan_length (h : ∃ i, b i = true) (hn : 1 ≤ n)
    (hq : request d n (read b h).1 ≤ W*n) (k : ℕ) :
    cells k h ≤ (k+W)*n := by
  let x := read b h
  have hx : x.1 = 2^(Nat.find h+1) := (read_spec h).1
  have hp : 0 < x.1 := by rw [hx]; positivity
  have hl : Nat.find h + 1 ≤ Nat.log2 (n*x.1) :=
    (Nat.le_log2 (Nat.mul_pos hn hp).ne').mpr (hx.symm.trans_le (Nat.le_mul_of_pos_left _ hn))
  have hq' := (noise_request d n x.1).trans hq
  unfold bits scale at hq'
  rw [Nat.add_mul]
  exact max_le ((Nat.le_mul_of_pos_right k hn).trans (Nat.le_add_right _ _)) (by omega)

/-- Once the rate is feasible, both input and randomness together fit
in a quadratic number of bits, with the constant independent of ε. -/
theorem total (σ : ℕ → Fin 4) (k : ℕ) (h : ∃ i, b i = true) (hL : 1 ≤ L)
    (hr : Resources d (L*L) (read b h).1 R) :
    count σ L d (cells k h) (read b h).1 ≤ budget d k (digitFactor d (factor R)) * (L*L)^2 := by
  let W := digitFactor d (factor R)
  let n := L*L
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hc : cells k h ≤ (k+W)*n^2 :=
    (scan_length h hn hr.1 k).trans (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_self _))
  have hy := table_length hn (fun i : Call σ L d => (digits_le hr i).1)
  have hz := table_length hn (fun i : Call σ L d => (digits_le hr i).2)
  have ht : tapeBits n (read b h).1 ≤ (1+6*W)*n^2 := by
    rw [Nat.add_mul,one_mul]
    exact hr.2.2.trans (Nat.add_le_add_right (Nat.one_le_pow 2 _ hn) _)
  unfold count
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hy) hz) ht).trans_eq
    (by unfold W n budget; ring)

end Paper.ReleaseEncoding
