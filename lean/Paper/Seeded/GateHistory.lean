import Paper.Seeded.GateHistoryBase

/-!
# Exact path expansion of an integer joint probability

The value for a single gate is derived in both directions, exchanging its
input and output labels. For a prefix of k gates only k free output labels
are summed over. Squaring gives a pair of independent histories. Summing
over the measured configuration becomes a product of site-local tests.
This expansion is an equality in the Gaussian integers, with no bounds or
unitarity requirements on the encoded gate entries.
-/

set_option autoImplicit false
namespace Paper.Seeded.GateHistory
open FinalLayer Finset Paper.Seeded.Circuit Paper.Seeded.IntegerQuery

variable {L n : ℕ}

theorem scalar_mul (a b : Pair) : scalar (mul a b) = scalar a * scalar b := by
  apply Zsqrtd.ext <;> simp [scalar, mul, Zsqrtd.mul_re, Zsqrtd.mul_im]
  ring

theorem scalar_square (a : Pair) :
    (square a : GaussianInt) = scalar a * star (scalar a) := by
  apply Zsqrtd.ext
  · rw [Zsqrtd.natCast_re]
    simp [square, scalar, Zsqrtd.mul_re, Int.natCast_natAbs, sq_abs]
    ring
  · rw [Zsqrtd.natCast_im]
    simp [scalar, Zsqrtd.mul_im]
    ring

theorem scalar_sum {ι : Type} [Fintype ι] (f : ι → Pair) :
    scalar (∑ i, f i) = ∑ i, scalar (f i) := by
  let e : Pair →+ GaussianInt :=
    { toFun := scalar, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum e _ _

private theorem write_port (g : WordGate L) (p : Config (Site L)) :
    write g (port g p) p = p := by
  simp [port, write]

private theorem port_write (g : WordGate L) (hd : g.1 ≠ g.2.1) (a : EdgeSpace)
    (p : Config (Site L)) : port g (write g a p) = a := by
  simp [port, write, hd.symm]

private theorem write_write (g : WordGate L) (a b : EdgeSpace) (p : Config (Site L)) :
    write g a (write g b p) = write g a p := by
  funext v
  by_cases h : v = g.1
  · subst v
    simp [write]
  by_cases h' : v = g.2.1
  · subst v
    simp [write, h]
  simp [write, h, h']

private theorem swap_io (g : WordGate L) (hd : g.1 ≠ g.2.1) (p q : Config (Site L))
    (a : EdgeSpace) :
    write g a q = p ↔ a = port g p ∧ q = write g (port g q) p := by
  constructor
  · rintro rfl
    rw [port_write _ hd, write_write, write_port]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    conv => lhs; arg 3; rw [h]
    rw [write_write, write_port]

/-- For a fixed current configuration, summing over the possible inputs
gives exactly the same result as summing over the possible outputs. -/
private theorem one_gate (g : WordGate L) (hd : g.1 ≠ g.2.1) (p q : Config (Site L))
    (z : GaussianInt) :
    (∑ a : EdgeSpace, scalar (g.2.2 (port g q) a) *
      (if write g a q = p then z else 0)) =
    ∑ b : EdgeSpace, if q = write g b p then z * scalar (g.2.2 b (port g p)) else 0 := by
  have h (b : EdgeSpace) :
      q = write g b p ↔ b = port g q ∧ q = write g b p := by
    constructor
    · intro he
      exact ⟨by rw [he, port_write _ hd], he⟩
    · exact And.right
  conv =>
    rhs
    arg 2
    ext b
    rw [if_congr (h b) rfl rfl, ite_and]
  simp only [swap_io g hd, ite_and, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  split <;> simp [mul_comm]

private def pad (gs : List (WordGate L)) (h : Fin n → EdgeSpace) :
    Fin gs.length → EdgeSpace := fun j => if hj : j.val < n then h ⟨j.val,hj⟩ else (0,0)

private def extend (h : Fin n → EdgeSpace) (a : EdgeSpace) : Fin (n+1) → EdgeSpace :=
  Fin.snoc (α := fun _ => EdgeSpace) h a

private theorem pad_extend (gs : List (WordGate L)) (h : Fin n → EdgeSpace) (a : EdgeSpace)
    (j : Fin gs.length) (hj : j.val < n) :
    pad gs (extend h a) j = pad gs h j := by
  unfold pad
  rw [dif_pos (Nat.lt_succ_of_lt hj), dif_pos hj]
  exact Fin.snoc_castSucc (α := fun _ => EdgeSpace) a h ⟨j.val,hj⟩

private theorem pad_last (gs : List (WordGate L)) (h : Fin n → EdgeSpace) (a : EdgeSpace)
    (hn : n < gs.length) : pad gs (extend h a) ⟨n,hn⟩ = a := by
  unfold pad
  rw [dif_pos (Nat.lt_succ_self n)]
  exact Fin.snoc_last (α := fun _ => EdgeSpace) a h

private theorem state_extend (gs : List (WordGate L)) (h : Fin n → EdgeSpace) (a : EdgeSpace)
    (k : ℕ) (hk : k ≤ n) :
    state gs (pad gs (extend h a)) k = state gs (pad gs h) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state, state, ih (by omega)]
    split
    · rename_i hlt
      rw [pad_extend gs h a ⟨k,hlt⟩ (Nat.lt_of_succ_le hk)]
    · rfl

private theorem state_last (gs : List (WordGate L)) (h : Fin n → EdgeSpace) (a : EdgeSpace)
    (hn : n < gs.length) :
    state gs (pad gs (extend h a)) (n+1) =
      write (gs.get ⟨n,hn⟩) a (state gs (pad gs h) n) := by
  rw [state, state_extend gs h a n le_rfl, dif_pos hn, pad_last]

private def score (gs : List (WordGate L)) (hn : n ≤ gs.length)
    (h : Fin n → EdgeSpace) : GaussianInt :=
  ∏ j : Fin n, factor gs (pad gs h) (j.castLE hn)

private theorem score_extend (gs : List (WordGate L)) (hn : n < gs.length)
    (h : Fin n → EdgeSpace) (a : EdgeSpace) :
    score gs hn (extend h a) =
      score gs hn.le h * scalar ((gs.get ⟨n,hn⟩).2.2 a
        (port (gs.get ⟨n,hn⟩) (state gs (pad gs h) n))) := by
  unfold score
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply prod_congr rfl
    intro j _
    change factor gs (pad gs (extend h a)) (j.castLE hn.le) = _
    unfold factor
    rw [pad_extend gs h a (j.castLE hn.le) j.isLt, state_extend gs h a (j.castLE hn.le).val j.isLt.le]
  · change factor gs (pad gs (extend h a)) ⟨n,hn⟩ = _
    unfold factor
    rw [pad_last, state_extend gs h a n le_rfl]

private theorem prefix_amplitude (gs : List (WordGate L)) (hd : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (hn : n ≤ gs.length) (q : Config (Site L)) :
    scalar (run (gs.take n) q) =
      ∑ h : Fin n → EdgeSpace,
        if q = state gs (pad gs h) n then score gs hn h else 0 := by
  induction n generalizing q with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [run, List.take_zero, List.foldl_nil, state, score, Fintype.prod_empty]
    split <;> rfl
  | succ n ih =>
    let g := gs.get ⟨n,hn⟩
    have hg : g.1 ≠ g.2.1 := hd g (List.get_mem _ _)
    have he : run (gs.take (n+1)) = advance (run (gs.take n)) g := by
      rw [List.take_succ_eq_append_getElem hn]
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [he, advance, scalar_sum]
    change (∑ a : EdgeSpace, scalar (mul (g.2.2 (port g q) a)
      (run (gs.take n) (write g a q)))) = _
    simp only [scalar_mul, ih (Nat.le_of_succ_le hn), mul_sum]
    conv =>
      rhs
      rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => EdgeSpace)),
          Fintype.sum_prod_type, sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [one_gate g hg]
    apply sum_congr rfl
    intro a _
    change _ = if q = state gs (pad gs (extend h a)) (n+1)
        then score gs hn (extend h a) else 0
    rw [state_last gs h a hn, score_extend gs hn]

theorem amplitude (gs : List (WordGate L)) (hd : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (q : Config (Site L)) :
    scalar (run gs q) =
      ∑ h : Fin gs.length → EdgeSpace,
        if q = state gs h gs.length then ∏ j, factor gs h j else 0 := by
  have hp (h : Fin gs.length → EdgeSpace) : pad gs h = h := by
    funext j
    exact dif_pos j.isLt
  have he := prefix_amplitude gs hd le_rfl q
  rw [List.take_length] at he
  simp only [hp, score] at he
  exact he

private theorem bool_amplitude (gs : List (WordGate L)) (hd : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (y : Site L → Bool) :
    scalar (run gs ((configBoolEquiv _) y)) =
      ∑ h : Fin gs.length → EdgeSpace,
        if y = outputBits gs h then ∏ j, factor gs h j else 0 := by
  rw [amplitude gs hd]
  apply sum_congr rfl
  intro h _
  exact if_congr ((configBoolEquiv (Site L)).apply_eq_iff_eq_symm_apply) rfl rfl

private theorem squared_amplitude (gs : List (WordGate L)) (hd : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (y : Site L → Bool) :
    (square (run gs ((configBoolEquiv _) y)) : GaussianInt) =
      ∑ h : Hist gs,
        if y = outputBits gs (fun j => (h j).1) ∧ y = outputBits gs (fun j => (h j).2)
        then ∏ j, weight gs h j else 0 := by
  rw [scalar_square, bool_amplitude gs hd, star_sum]
  conv =>
    rhs
    rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin gs.length)
      (fun _ => EdgeSpace) (fun _ => EdgeSpace)).symm, Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  change _ = if y = outputBits gs h ∧ y = outputBits gs k
    then ∏ j, factor gs h j * star (factor gs k j) else 0
  simp only [ite_and]
  split
  · split <;> simp [star_prod, prod_mul_distrib]
  · simp

private theorem accept_prod (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (h : Hist gs) :
    let y := outputBits gs (fun j => (h j).1)
    let y' := outputBits gs (fun j => (h j).2)
    (∏ v, accept gs A i x s h v) =
      if y = y' ∧ (∀ v ∈ A, y v = x v) ∧ y i = s then 1 else 0 := by
  intro y y'
  change (∏ v, if y v = y' v ∧ (v ∈ A → y v = x v) ∧ (v = i → y v = s)
    then (1 : GaussianInt) else 0) = _
  rw [prod_boole]
  simp only [mem_univ, forall_true_left, forall_and, funext_iff, forall_eq]

/-- Integer numerator as the contraction of paired gate and site factors.
Both configurations at the final time must agree. No masks, outputs or
histories with zero amplitude require special handling. -/
theorem expansion (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (hd : ∀ g ∈ gs, g.1 ≠ g.2.1) :
    (numerator gs A i x s : GaussianInt) =
      ∑ h : Hist gs, (∏ j, weight gs h j) * ∏ v, accept gs A i x s h v := by
  unfold numerator
  rw [Nat.cast_sum]
  change (∑ y ∈ univ.filter (fun y : Site L → Bool => (∀ v ∈ A, y v = x v) ∧ y i = s),
    (square (run gs ((configBoolEquiv _) y)) : GaussianInt)) = _
  simp only [squared_amplitude gs hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [accept_prod]
  simp only [ite_and]
  rw [sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and]
  split <;> split <;> simp_all

end Paper.Seeded.GateHistory
