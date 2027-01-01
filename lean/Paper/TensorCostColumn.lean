import Paper.TensorCostEvent
import Paper.TensorCostAddress

/-! Uniform bounds on every intermediate of the column contraction, including
the internal products of local constraints and the indexed digit reader. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.TensorChain Paper.ReadoutSeeds
open Paper.FinitePrecision Paper.OracleInput Paper.IntegerQuery

variable {L d r b j w : ℕ}

def idleTerms (ls : Layers L d) (v : Site L) (u : Hist d) : List GaussianInt :=
  List.ofFn fun t => if idle (ls t) v → u t.castSucc = u t.succ then 1 else 0

theorem binary_prod (l : List GaussianInt) (h : ∀ x ∈ l, x = 0 ∨ x = 1) :
    l.prod = 0 ∨ l.prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    rcases h a List.mem_cons_self with h₀ | h₁
    · exact Or.inl (by rw [h₀, zero_mul])
    · rw [h₁, one_mul]
      exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem idle_partial_mag (ls : Layers L d) (v : Site L) (u : Hist d)
    {z : List GaussianInt} (hz : z.Sublist (idleTerms ls v u)) : mag z.prod ≤ 1 := by
  have h : ∀ x ∈ z, x = 0 ∨ x = 1 := by
    intro x hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (hz.subset hx)
    split <;> simp
  rcases binary_prod _ h with hs|hs <;> simp [hs]

theorem colBits_le (ls : Layers L d) (hc : (List.ofFn ls).flatten.length ≤ d*(L*L))
    (hj : j < L) : colBits ls r j ≤ eventBits L d r := by
  have hs := single_le_sum (f := colBits ls r) (s := range L)
    (fun k _ => Nat.zero_le (colBits ls r k)) (mem_range.mpr hj)
  rw [sum_colBits] at hs
  have hm := Nat.mul_le_mul_left (2*(r+2)+2) hc
  unfold eventBits
  omega

theorem slice_bits_le (ls : Layers L d) (j : ℕ) (t : Fin d) :
    (2*(r+2)+2)*(slice ls j t).length ≤ colBits ls r j := by
  have hs : (slice ls j t).length ≤ columnCount ls j :=
    single_le_sum (f := fun t => (slice ls j t).length) (fun _ _ => Nat.zero_le _) (mem_univ t)
  exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_add_left _ _)

/-- A strict bound on all operands of Gaussian integer instructions in one
column, including every subproduct of the lists the evaluator folds. -/
structure ColumnFits (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (j W : ℕ) : Prop where
  unit : 1 < 2^W
  inputs : ∀ t, ∀ g ∈ ls t, ∀ a b, mag (asGI (g.2.2 a b)) < 2^W
  gates : ∀ t, ∀ g ∈ ls t, ∀ u v, mag (gate t g u v) < 2^W
  idleSteps : ∀ v u (z : List GaussianInt), z.Sublist (idleTerms ls v u) → mag z.prod < 2^W
  wireValues : ∀ v u, mag (wire ls A i x s v u) < 2^W
  wireSteps : ∀ a (z : List GaussianInt), z.Sublist (wireTerms ls A w i x s j a) → mag z.prod < 2^W
  gateSteps : ∀ a b t (z : List GaussianInt), z.Sublist (gateTerms ls w i j a b t) → mag z.prod < 2^W
  layerSteps : ∀ a b (z : List GaussianInt), z.Sublist (layerTerms ls w i j a b) → mag z.prod < 2^W
  entry : ∀ a b, mag (kernel ls A w i x s j a b) < 2^W

theorem column_sizes (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (b : ℕ) (hj : j < L)
    (hm : WordsBounded ls r) (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) :
    ColumnFits ls A w i x s j (digitsIn L d r b) := by
  have hrad := coefficient_room L d r b
  have hW := magnitude_room L d r b
  have hcol : colBits ls r j < digitsIn L d r b :=
    (colBits_le ls hc hj).trans_lt (by omega)
  have hunit : 1 < 2^digitsIn L d r b :=
    (pow_zero (2 : ℕ)).symm.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨hunit, ?_, ?_, fun v u _ hz => (idle_partial_mag _ v u hz).trans_lt hunit,
    fun v u => (wire_mag ls A i x s v u).trans_lt hunit, ?_, ?_, ?_, ?_⟩
  · intro t g hg a c
    exact (hm t g hg a c).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro t g hg u v
    exact (gate_mag t g u v (hm t g hg)).trans_lt (Nat.pow_lt_pow_right (by decide) hrad)
  · intro a z hz
    apply (wire_partial_mag _ _ _ _ _ _ _ a hz).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    unfold colBits at hcol
    omega
  · intro a c t z hz
    exact (gate_partial_mag ls w i j a c hm t hz).trans_lt
      (Nat.pow_lt_pow_right (by decide) ((slice_bits_le ls j t).trans_lt hcol))
  · intro a c z hz
    apply (layer_partial_mag ls w i j a c hm hz).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    unfold colBits at hcol
    omega
  · intro a c
    exact (kernel_mag ls A w i x s j a c hm).trans_lt (Nat.pow_lt_pow_right (by decide) hcol)

structure EventFits (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (r b : ℕ) : Prop where
  storage : cells (stripDim L d w) L d + 64*wordBudget L d w < 2^digitsIn L d r b
  reader : ReaderFits w d i (digitsIn L d r b)
  columns : ∀ j < L, ColumnFits ls A w i x s j (digitsIn L d r b)
  transfer : TransferFits (chargedKernel ls A w i x s) L (eventBits L d r)
  bound : eventBits L d r + b + 2 < digitsIn L d r b
  scratch : 2*digitsIn L d r b + 5 < width L d r b

theorem event_fits (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (b : ℕ) (hw : w ≤ L)
    (hm : WordsBounded ls r) (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) :
    EventFits ls A w i x s r b :=
  ⟨cells_bits _ _ _ _ _, reader_sizes w d r b i hw,
    fun _ hj => column_sizes ls A w i x s b hj hm hc,
    selected_transfer ls A w i x s hm hc, magnitude_room _ _ _ _, digits_margin _ _ _ _⟩

theorem physical_event_fits {U : Gates L d} {ls : Table L} (h : Accurate U r ls)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool)
    (b : ℕ) (hw : w ≤ L) :
    let A := context T w i
    let tab := OracleInput.cone ls A i
    EventFits tab.get A w i x s r b := by
  intro A tab
  refine event_fits _ _ _ _ _ _ _ hw (wordsBounded_cone h A i) ?_
  rw [List.ofFn_get, cone_length h]
  exact cone_count h A i

end Paper.TensorCost
