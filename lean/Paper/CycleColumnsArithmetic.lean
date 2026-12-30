import Paper.CycleColumnsPolynomial
import Paper.TensorChainArithmetic

/-!
# Arithmetic scaling for the physical moving-window sampler

The record at each target may depend on the preceding draws. The sum below
allows an arbitrary such record and charges both conditional numerators for
every retained site. Only coefficient operations are counted here.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.CycleCircuit Paper.CyclePrecision Paper.TensorCost Paper.TensorChain
open Paper.OracleInput (cone rows dimensionBound dimension_le)

variable {σ : ℕ → Fin 4} {L d r : ℕ} {U : Gates σ L d} {ls : Table L}

/-- The clipped evaluator agrees exactly and uses at most (L+2) D^5
coefficient operations on its actual height. -/
theorem arithmetic_spec (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    let A := context T w i
    let z := arithmeticEvent (cone ls A i) A w i x s
    z.1 = numerator (queries ls A i) A i x s ∧ z.2 ≤ (L+2)*dim w d i ^ 5 := by
  intro A z
  have hd := cone_length h A i
  have ha : ∀ v ∈ insert i A, inside w (cone ls A i).length i v.1 := by
    rw [hd]
    unfold A
    rw [context_eq]
    exact observed_inside T w d i
  have hs (g : WordGate L) (hg : g ∈ (cone ls A i).flatten) :
      inside w (cone ls A i).length i g.1.1 ∧ inside w (cone ls A i).length i g.2.1.1 := by
    rw [hd]
    unfold A at hg
    rw [context_eq] at hg
    obtain ⟨h₁, h₂⟩ := cone_inside h T w i g hg
    exact ⟨inside_of_ball h₁, inside_of_ball h₂⟩
  obtain ⟨he,hc⟩ := arithmeticEvent_spec A w i x s (cone ls A i) ha (cone_matching h _ _) hs
  rw [hd] at hc
  exact ⟨he.trans (event_eq h T w i x s), hc⟩

def totalArithmetic (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (records : Site L → Site L → Bool) : ℕ :=
  ∑ i ∈ T, ∑ s : Bool,
    (arithmeticEvent (cone ls (context T w i) i) (context T w i) w i (records i) s).2

private theorem sum_charge (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (records : Site L → Site L → Bool) {Z : ℕ} (hZ : ∀ i : Site L, dim w d i ^ 5 ≤ Z) :
    totalArithmetic ls T w records ≤ 2 * (L*L) * (L+2) * Z := by
  have hc : T.card ≤ L*L := by simpa [Site] using card_le_univ T
  apply le_trans (b := ∑ _i ∈ T, ∑ _s : Bool, (L+2)*Z)
  · exact sum_le_sum fun i _ => sum_le_sum fun s _ =>
      (arithmetic_spec h T w i (records i) s).2.trans (Nat.mul_le_mul_left _ (hZ i))
  · rw [sum_const, sum_const, card_univ, Fintype.card_bool, smul_eq_mul, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hc).trans (le_of_eq (by ring))

theorem total_arithmetic (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (records : Site L → Site L → Bool) :
    totalArithmetic ls T w records ≤ 2 * (L*L) * (L+2) * (stripDim L d w)^5 :=
  sum_charge h T w records (fun i => Nat.pow_le_pow_left (dim_le_stripDim w d i) _)

theorem S2_arithmetic (h : Accurate U r ls) (hd : 1 ≤ d)
    (T : Finset (Site L)) (w : ℕ) (records : Site L → Site L → Bool) :
    totalArithmetic ls T w records ≤ 2 * (L*L) * (L+2) * 2 ^ (60*d*(w+d)) :=
  sum_charge h T w records (exponent_bound w hd)

theorem S2_polynomial (d K : ℕ) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4) (L M r : ℕ) (U : Gates σ L d)
      (ls : Table L), Accurate U r ls →
      ∀ T : Finset (Site L), ∀ records : Site L → Site L → Bool,
        totalArithmetic ls T (rows L K M) records ≤ C*(L*L+M+1)^k := by
  have hp : PolynomialIn (fun n M => 2*n*(n+2)*dimensionBound d K n M ^ 5) := by
    open PolynomialIn in
    exact (((const 2).mul sites).mul (sites.add (const 2))).mul ((dimension d K).pow 5)
  obtain ⟨C,k,hck⟩ := hp
  refine ⟨C,k,?_⟩
  intro σ L M r U ls h T records
  apply (total_arithmetic h T _ records).trans
  apply le_trans _ (hck (L*L) M)
  have hn : L ≤ L*L := by nlinarith
  have hd := dimension_le L d K M
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 2))
    (Nat.pow_le_pow_left hd 5)

end Paper.CycleColumns
