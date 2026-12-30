import Paper.TensorChainEvent

/-!
# Size of every partial product inside a column

The exponent for a gate occurrence is charged once, to its owner. Summing
over columns therefore costs linear, not quadratic, dependence on the total
number of gates. We bound every sublist product, covering the suffixes in
the recursive product evaluator and the prefixes of a forward loop.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.TensorCost
open Paper.FinitePrecision Paper.OracleInput Paper.Sampler

variable {L d r : ℕ}

/-- Input word bound used by the local Gaussian products. -/
def WordsBounded (ls : Layers L d) (r : ℕ) : Prop :=
  ∀ t, ∀ g ∈ ls t, ∀ a b, max (g.2.2 a b).1.natAbs (g.2.2 a b).2.natAbs ≤ 2^(r+2)

theorem wordsBounded_cone {U : Gates L d} {ls : ReadoutSeeds.Table L}
    (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    WordsBounded (cone ls A i).get r :=
  fun t g hg => cone_code_size h A i g (List.mem_flatten.mpr ⟨_, List.get_mem _ t, hg⟩)

/-- Upper bound on the two component magnitudes of a column, in powers of two. -/
def colBits (ls : Layers L d) (r j : ℕ) : ℕ :=
  L+d+1 + (2*(r+2)+2)*columnCount ls j

theorem sum_colBits (ls : Layers L d) (r : ℕ) :
    ∑ j ∈ range L, colBits ls r j =
      L*(L+d+1) + (2*(r+2)+2)*(List.ofFn ls).flatten.length := by
  unfold colBits
  rw [sum_add_distrib, ← mul_sum, sum_columnCount, sum_const, card_range, smul_eq_mul]

private theorem product_step {x y : GaussianInt} {a b : ℕ}
    (hx : mag x ≤ 2^a) (hy : mag y ≤ 2^b) :
    mag (x*y) ≤ 2^(a+1+b) := by
  apply (mag_mul _ _).trans
  rw [pow_add, pow_succ']
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hy

theorem product_mag {ι : Type*} (l : List ι) (f : ι → GaussianInt) (b : ι → ℕ)
    (h : ∀ x ∈ l, mag (f x) ≤ 2 ^ b x) {u : List GaussianInt} (hu : u.Sublist (l.map f)) :
    mag u.prod ≤ 2 ^ (l.map (fun x => b x+1)).sum := by
  induction l generalizing u with
  | nil =>
    simp only [List.map_nil, List.sublist_nil] at hu
    simp [hu]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ht (y) (hy : y ∈ l) := h y (List.mem_cons_of_mem x hy)
    rcases List.sublist_cons_iff.mp hu with h'|⟨ys, rfl, h'⟩
    · exact (ih ht h').trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    · rw [List.prod_cons]
      exact product_step (h x List.mem_cons_self) (ih ht h')

private theorem product_mag_ofFn {n : ℕ} (f : Fin n → GaussianInt) (b : Fin n → ℕ)
    (h : ∀ x, mag (f x) ≤ 2 ^ b x) {u : List GaussianInt}
    (hu : u.Sublist (List.ofFn f)) :
    mag u.prod ≤ 2 ^ (n + ∑ x, b x) := by
  have ht : u.Sublist ((List.ofFn (id : Fin n → Fin n)).map f) := by
    simpa only [List.map_ofFn, Function.comp_id] using hu
  have hh := product_mag _ _ b (fun x _ => h x) ht
  simpa only [List.map_ofFn, Function.comp_id, List.sum_ofFn, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm] using hh

variable (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
  (x : Site L → Bool) (s : Bool) (j : ℕ) (a b : Fin (dim w d i))

def wireTerms : List GaussianInt :=
  if hj : j < L then
    List.ofFn fun v : Fin L => wire ls A i x s (v, ⟨j,hj⟩) (readWire w d i a v)
  else []

def gateTerms (t : Fin d) : List GaussianInt :=
  (slice ls j t).map fun g =>
    gate t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1)

def layerTerms : List GaussianInt :=
  List.ofFn fun t => (gateTerms ls w i j a b t).prod

theorem kernel_terms :
    kernel ls A w i x s j a b =
      (wireTerms ls A w i x s j a).prod * (layerTerms ls w i j a b).prod := by
  by_cases hj : j < L <;>
    simp [kernel, column, wireTerms, gateTerms, layerTerms, hj, List.prod_ofFn]

theorem wire_partial_mag {u : List GaussianInt}
    (hu : u.Sublist (wireTerms ls A w i x s j a)) :
    mag u.prod ≤ 2 ^ L := by
  unfold wireTerms at hu
  split at hu
  · simpa using product_mag_ofFn _ (fun _ => 0)
      (fun _ => (wire_mag _ _ _ _ _ _ _).trans_eq (pow_zero 2).symm) hu
  · simp only [List.sublist_nil] at hu
    rw [hu, List.prod_nil, mag_one]
    exact Nat.one_le_pow _ _ (by decide)

theorem gate_partial_mag (hc : WordsBounded ls r) (t : Fin d) {u : List GaussianInt}
    (hu : u.Sublist (gateTerms ls w i j a b t)) :
    mag u.prod ≤ 2 ^ ((2*(r+2)+2)*(slice ls j t).length) := by
  unfold gateTerms at hu
  have he := product_mag _ _ (fun _ => 2*(r+2)+1) (fun g hg =>
    gate_mag t g _ _ (hc t g (List.mem_filter.mp hg).1)) hu
  rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm] at he
  exact he

theorem layer_partial_mag (hc : WordsBounded ls r) {u : List GaussianInt}
    (hu : u.Sublist (layerTerms ls w i j a b)) :
    mag u.prod ≤ 2 ^ (d + (2*(r+2)+2)*columnCount ls j) := by
  unfold layerTerms at hu
  rw [columnCount, mul_sum]
  exact product_mag_ofFn _ _ (fun t =>
    gate_partial_mag ls w i j a b hc t (List.Sublist.refl _)) hu

/-- Magnitudes in a fully generated entry of the actual two-column matrix. -/
theorem kernel_mag (hc : WordsBounded ls r) :
    mag (kernel ls A w i x s j a b) ≤ 2 ^ colBits ls r j := by
  rw [kernel_terms, colBits,
    show L+d+1 + (2*(r+2)+2)*columnCount ls j =
      L+1+(d+(2*(r+2)+2)*columnCount ls j) by omega]
  exact product_step (wire_partial_mag ls A w i x s j a (List.Sublist.refl _))
    (layer_partial_mag ls w i j a b hc (List.Sublist.refl _))

end Paper.TensorChain
