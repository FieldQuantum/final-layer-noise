import Paper.Seeded.ColumnDP

/-!
# Work and intermediate sizes of the actual column sweep

The work formula counts the terminal table, L transfer tables and the
final row sum. Each transfer cell performs one factor call, one lookup,
one multiply and one addition per label. Lookup is charged for all Q² keys.
Each suffix table is computed only once. The peak bounds include
individual products before cancellation and all accumulator values.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnDP

variable {α : Type}

def work (Q L M : ℕ) : ℕ :=
  Q^2 * 2 + L * (Q^2 * (Q * (M + Q^2 + 4) + 1)) + Q * (Q^2 + 2)

theorem total_ops (g : α → Scalar) (xs : List α) (c : ℕ) (h : ∀ x, (g x).ops = c) :
    (total g xs).ops = xs.length * (c+1) := by
  induction xs with
  | nil => simp [total, load]
  | cons x xs ih =>
    simp only [total, add, List.length_cons, h, ih, Nat.succ_mul]
    omega

theorem build_ops (g : α × α → Scalar) (xs : List (α × α)) (c : ℕ)
    (h : ∀ x, (g x).ops = c) :
    (build g xs).ops = xs.length * (c+1) := by
  induction xs with
  | nil => simp [build]
  | cons x xs ih =>
    simp only [build, List.length_cons, h, ih, Nat.succ_mul]
    omega

theorem build_length (g : α × α → Scalar) (xs : List (α × α)) :
    (build g xs).val.length = xs.length := by
  induction xs <;> simp_all [build]

/-- Both result and peak of a scalar operation are bounded. -/
def Within (x : Scalar) (B : ℕ) : Prop := size x.val ≤ B ∧ x.peak ≤ B

lemma load_bound (v : GaussianInt) (c B : ℕ) (h : size v ≤ B) : Within (load v c) B := ⟨h,h⟩

theorem add_bound {x y : Scalar} {B C : ℕ} (hx : Within x B) (hy : Within y C) :
    Within (add x y) (B+C) := by
  have hz := (size_add _ _).trans (Nat.add_le_add hx.1 hy.1)
  exact ⟨hz, max_le (max_le (hx.2.trans (Nat.le_add_right _ _))
    (hy.2.trans (Nat.le_add_left _ _))) hz⟩

theorem mul_bound {x y : Scalar} {B C : ℕ} (hx : Within x B) (hy : Within y C)
    (hb : 1 ≤ B) (hc : 1 ≤ C) : Within (mul x y) (B*C) := by
  have hz := Nat.mul_le_mul hx.1 hy.1
  exact ⟨(size_mul _ _).trans hz, max_le (max_le
    (hx.2.trans (Nat.le_mul_of_pos_right _ hc))
    (hy.2.trans (Nat.le_mul_of_pos_left _ hb))) hz⟩

theorem total_bound (g : α → Scalar) (xs : List α) (B : ℕ)
    (h : ∀ x, Within (g x) B) : Within (total g xs) (xs.length * B) := by
  induction xs with
  | nil => simp [total, Within, load]
  | cons x xs ih =>
    rw [total, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact add_bound (h x) ih

def TableWithin (t : Run (Table α)) (B : ℕ) : Prop :=
  t.peak ≤ B ∧ ∀ u ∈ t.val, size u.2 ≤ B

theorem build_bound (g : α × α → Scalar) (xs : List (α × α)) (B : ℕ)
    (h : ∀ x, Within (g x) B) : TableWithin (build g xs) B := by
  induction xs with
  | nil => simp [TableWithin, build]
  | cons x xs ih =>
    constructor
    · exact max_le (h x).2 ih.1
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact (h x).1
      · exact ih.2 u hm

lemma product_length (xs : List α) : (xs.product xs).length = xs.length * xs.length :=
  List.length_product xs xs

variable [DecidableEq α]

theorem lookup_bound (t : Table α) (u : α × α) (B : ℕ)
    (h : ∀ v ∈ t, size v.2 ≤ B) : size (lookup u t) ≤ B := by
  induction t with
  | nil => simp [lookup]
  | cons v vs ih =>
    rw [lookup]
    split
    · exact h v (List.mem_cons_self)
    · exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))

variable [Inhabited α]

theorem tables_length (enum : List α) (f : Factor α) (M k n : ℕ) :
    (tables enum f M k n).val.length = enum.length ^ 2 := by
  cases n <;> simp only [tables, appendRun, build_length, product_length, sq]

theorem tables_ops (enum : List α) (f : Factor α) (M k n : ℕ) :
    let Q := enum.length
    (tables enum f M k n).ops = Q^2 * 2 + n * (Q^2 * (Q * (M + Q^2 + 4) + 1)) := by
  intro Q
  induction n generalizing k with
  | zero =>
    rw [tables, build_ops _ _ 1 (fun _ => rfl), product_length]
    simp [Q, sq]
  | succ n ih =>
    rw [tables]
    simp only [appendRun, ih]
    rw [build_ops _ _ (Q * (M + Q^2 + 4)), product_length, Nat.succ_mul]
    · simp only [Q, sq]
      ring
    · intro u
      rw [total_ops _ _ (M + Q^2 + 3)]
      · intro z
        simp only [mul, readCell, load, tables_length, Q]
        omega

theorem execute_ops (enum : List α) (L : ℕ) (f : Factor α) (M : ℕ) :
    (execute enum L f M).ops = work enum.length L M := by
  simp only [execute, appendRun, tables_ops, work]
  rw [total_ops _ _ (enum.length^2+1)]
  · intro y
    simp only [readCell, load, tables_length]

/-- The power depends on the number of processed columns. A loose
uniform factor bound B works even for repeated or empty columns. -/
theorem tables_bound (enum : List α) (f : Factor α) (M k n B : ℕ)
    (he : 1 ≤ enum.length) (hb : 1 ≤ B)
    (hf : ∀ j, k ≤ j → j < k+n → ∀ x y z, size (f j x y z) ≤ B) :
    TableWithin (tables enum f M k n) ((enum.length * B)^n) := by
  induction n generalizing k with
  | zero =>
    rw [tables, pow_zero]
    apply build_bound
    intro x
    apply load_bound
    split <;> simp
  | succ n ih =>
    have prev := ih (k+1) fun j hj hj' => hf j (by omega) (by omega)
    have hp : 1 ≤ (enum.length * B)^n := Nat.one_le_pow n _ (Nat.mul_pos he hb)
    rw [tables]
    let g := fun u : α × α =>
      total (fun z => mul (load (f k u.1 u.2 z) (M+1))
        (readCell (tables enum f M (k+1) n).val (u.2,z))) enum
    have cur : TableWithin (build g (enum.product enum)) ((enum.length*B)^(n+1)) := by
      apply build_bound
      intro u
      rw [pow_succ', Nat.mul_assoc]
      apply total_bound
      intro z
      apply mul_bound _ _ hb hp
      · exact load_bound _ _ _ (hf k le_rfl (by omega) _ _ _)
      · exact load_bound _ _ _ (lookup_bound _ _ _ prev.2)
    refine ⟨max_le (prev.1.trans ?_) cur.1, cur.2⟩
    exact Nat.pow_le_pow_right (Nat.mul_pos he hb) (Nat.le_succ _)

theorem execute_within (enum : List α) (L : ℕ) (f : Factor α) (M B : ℕ)
    (he : 1 ≤ enum.length) (hb : 1 ≤ B)
    (hf : ∀ k < L, ∀ x y z, size (f k x y z) ≤ B) :
    Within (execute enum L f M) ((enum.length * B) ^ (L+1)) := by
  have t := tables_bound enum f M 0 L B he hb
    (fun j _ hj => hf j (by omega))
  have r := total_bound (fun y => readCell (tables enum f M 0 L).val (default,y)) enum
    ((enum.length * B)^L) (fun _ => load_bound _ _ _ (lookup_bound _ _ _ t.2))
  have h : enum.length * (enum.length * B)^L ≤ (enum.length * B)^(L+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb)
  exact ⟨r.1.trans h, max_le
    (t.1.trans (Nat.pow_le_pow_right (Nat.mul_pos he hb) (Nat.le_succ _))) (r.2.trans h)⟩

theorem execute_peak (enum : List α) (L : ℕ) (f : Factor α) (M B : ℕ)
    (he : 1 ≤ enum.length) (hb : 1 ≤ B)
    (hf : ∀ k < L, ∀ x y z, size (f k x y z) ≤ B) :
    (execute enum L f M).peak ≤ (enum.length * B) ^ (L+1) :=
  (execute_within enum L f M B he hb hf).2

end Paper.Seeded.ColumnDP
