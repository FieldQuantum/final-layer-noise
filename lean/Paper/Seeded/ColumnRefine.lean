import Paper.Seeded.ColumnArithmetic
import Paper.Seeded.ColumnDP

/-!
# Bit arithmetic inside the actual transfer schedule

Replace every transfer multiply and every accumulator add by the signed
binary routines. Keep the materialized tables, the linear scans and the
order of all calls unchanged. Non-arithmetic work, including each caller's
factor budget M, is charged at the stipulated rate per word operation.
The result is conditional only on the peak of the corresponding word run.
No uniform bound on inaccessible table entries or unused factors is needed.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnRefine

open Paper.Seeded.ColumnDP (Factor Table size)
open Paper.Seeded.ColumnArithmetic (bitUnits)
open Paper.Seeded.BinaryCost (Run)

variable {α β : Type}

abbrev Scalar := Run GaussianInt

def load (k : ℕ) (v : GaussianInt) (c : ℕ) : Scalar :=
  ⟨v, c * bitUnits k⟩

def add (k : ℕ) (x y : Scalar) : Scalar :=
  let r := ColumnArithmetic.add k x.val y.val
  ⟨r.val, x.ops + y.ops + r.ops⟩

def mul (k : ℕ) (x y : Scalar) : Scalar :=
  let r := ColumnArithmetic.mul k x.val y.val
  ⟨r.val, x.ops + y.ops + r.ops⟩

def total (k : ℕ) (g : α → Scalar) : List α → Scalar
  | [] => load k 0 0
  | x :: xs => add k (g x) (total k g xs)

def build (k : ℕ) (g : α × α → Scalar) : List (α × α) → Run (Table α)
  | [] => ⟨[], 0⟩
  | u :: us =>
    let r := g u
    let t := build k g us
    ⟨(u, r.val) :: t.val, r.ops + t.ops + bitUnits k⟩

def readCell [DecidableEq α] (k : ℕ) (t : Table α) (u : α × α) : Scalar :=
  load k (ColumnDP.lookup u t) (t.length + 1)

def appendRun (x : Run α) (y : Run β) : Run β := ⟨y.val, x.ops + y.ops⟩

section Program
variable [Inhabited α] [DecidableEq α]

def tables (k : ℕ) (enum : List α) (f : Factor α) (M : ℕ) : ℕ → ℕ → Run (Table α)
  | _, 0 => build k (fun u => load k (if u.2 = default then 1 else 0) 1)
      (enum.product enum)
  | j, n+1 =>
    let prev := tables k enum f M (j+1) n
    let cell := fun u : α × α =>
      total k (fun z => mul k (load k (f j u.1 u.2 z) (M+1)) (readCell k prev.val (u.2,z))) enum
    appendRun prev (build k cell (enum.product enum))

def execute (k : ℕ) (enum : List α) (L : ℕ) (f : Factor α) (M : ℕ) : Scalar :=
  let t := tables k enum f M 0 L
  appendRun t (total k (fun y => readCell k t.val (default,y)) enum)

end Program

variable {k : ℕ}

/-- The word peak is an external bound, never an oracle used in 'execute'. -/
def Matches (k : ℕ) (x : Run α) (y : ColumnDP.Run α) : Prop :=
  x.val = y.val ∧ x.ops ≤ y.ops * bitUnits k

def Sim (k : ℕ) (x : Scalar) (y : ColumnDP.Scalar) : Prop :=
  y.peak ≤ 2^k → Matches k x y ∧ size y.val ≤ y.peak

theorem sim_load (k : ℕ) (v : GaussianInt) (c : ℕ) :
    Sim k (load k v c) (ColumnDP.load v c) := fun _ => ⟨⟨rfl, le_rfl⟩, le_rfl⟩

private theorem pay {a b i j c : ℕ}
    (ha : a ≤ i * bitUnits k) (hb : b ≤ j * bitUnits k) (hc : c ≤ bitUnits k) :
    a + b + c ≤ (i+j+1) * bitUnits k := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add ha hb) hc

variable {x y : Scalar} {a b : ColumnDP.Scalar}

theorem sim_add (hx : Sim k x a) (hy : Sim k y b) :
    Sim k (add k x y) (ColumnDP.add a b) := by
  intro h
  have ha := (max_le_iff.mp (max_le_iff.mp h).1).1
  have hb := (max_le_iff.mp (max_le_iff.mp h).1).2
  obtain ⟨⟨ex,cx⟩,vx⟩ := hx ha
  obtain ⟨⟨ey,cy⟩,vy⟩ := hy hb
  have hx' : size x.val ≤ 2^k := ex.symm ▸ vx.trans ha
  have hy' : size y.val ≤ 2^k := ey.symm ▸ vy.trans hb
  obtain ⟨e,c⟩ := ColumnArithmetic.add_spec hx' hy'
  refine ⟨⟨?_,pay cx cy c⟩,le_max_right _ _⟩
  exact e.trans (congrArg₂ (· + ·) ex ey)

theorem sim_mul (hx : Sim k x a) (hy : Sim k y b) :
    Sim k (mul k x y) (ColumnDP.mul a b) := by
  intro h
  have ha := (max_le_iff.mp (max_le_iff.mp h).1).1
  have hb := (max_le_iff.mp (max_le_iff.mp h).1).2
  obtain ⟨⟨ex,cx⟩,vx⟩ := hx ha
  obtain ⟨⟨ey,cy⟩,vy⟩ := hy hb
  have hx' : size x.val ≤ 2^k := ex.symm ▸ vx.trans ha
  have hy' : size y.val ≤ 2^k := ey.symm ▸ vy.trans hb
  obtain ⟨e,c⟩ := ColumnArithmetic.mul_spec hx' hy'
  refine ⟨⟨?_,pay cx cy c⟩,(ColumnDP.size_mul _ _).trans (le_max_right _ _)⟩
  exact e.trans (congrArg₂ (· * ·) ex ey)

theorem sim_total {g : α → Scalar} {g' : α → ColumnDP.Scalar}
    (hg : ∀ u, Sim k (g u) (g' u)) (xs : List α) :
    Sim k (total k g xs) (ColumnDP.total g' xs) := by
  induction xs with
  | nil => exact sim_load k 0 0
  | cons u us ih => exact sim_add (hg u) ih

theorem sim_build {g : α × α → Scalar} {g' : α × α → ColumnDP.Scalar}
    (hg : ∀ u, Sim k (g u) (g' u)) (xs : List (α × α))
    (h : (ColumnDP.build g' xs).peak ≤ 2^k) :
    Matches k (build k g xs) (ColumnDP.build g' xs) := by
  induction xs with
  | nil => simp only [Matches, build, ColumnDP.build, Nat.zero_mul, le_refl, and_self]
  | cons u us ih =>
    rw [build, ColumnDP.build]
    rw [ColumnDP.build] at h
    obtain ⟨⟨e,c⟩,_⟩ := hg u (max_le_iff.mp h).1
    obtain ⟨et,ct⟩ := ih (max_le_iff.mp h).2
    refine ⟨?_, pay c ct le_rfl⟩
    simp only [e,et]

theorem sim_append {u : Run α} {u' : ColumnDP.Run α} {v : Run β} {v' : ColumnDP.Run β}
    (hu : Matches k u u') (hv : Matches k v v') :
    Matches k (appendRun u v) (ColumnDP.appendRun u' v') := by
  refine ⟨hv.1, ?_⟩
  simp only [appendRun, ColumnDP.appendRun, Nat.add_mul]
  exact Nat.add_le_add hu.2 hv.2

variable [Inhabited α] [DecidableEq α]

/-- The previous suffix is computed once. Its equality transports all
lookups into the next table, including the cost of their scans. -/
theorem sim_tables (k : ℕ) (enum : List α) (f : Factor α) (M j n : ℕ)
    (h : (ColumnDP.tables enum f M j n).peak ≤ 2^k) :
    Matches k (tables k enum f M j n) (ColumnDP.tables enum f M j n) := by
  induction n generalizing j with
  | zero =>
    rw [tables, ColumnDP.tables]
    rw [ColumnDP.tables] at h
    exact sim_build (fun _ => sim_load _ _ _) _ h
  | succ n ih =>
    rw [tables, ColumnDP.tables]
    rw [ColumnDP.tables] at h
    obtain ⟨hp,hb⟩ := max_le_iff.mp h
    have ht := ih (j+1) hp
    refine sim_append ht ?_
    rw [ht.1]
    apply sim_build _ _ hb
    intro u
    apply sim_total
    intro z
    exact sim_mul (sim_load _ _ _) (sim_load _ _ _)

/-- For every finite enumeration and every local factor function, the
binary transfer returns the exact word result with the advertised charge. -/
theorem refine_execute (k : ℕ) (enum : List α) (L : ℕ) (f : Factor α) (M : ℕ)
    (h : (ColumnDP.execute enum L f M).peak ≤ 2^k) :
    (execute k enum L f M).val = (ColumnDP.execute enum L f M).val ∧
    (execute k enum L f M).ops ≤ (ColumnDP.execute enum L f M).ops * bitUnits k := by
  change Matches k (execute k enum L f M) (ColumnDP.execute enum L f M)
  unfold execute ColumnDP.execute
  unfold ColumnDP.execute at h
  obtain ⟨hp,hb⟩ := max_le_iff.mp h
  have ht := sim_tables k enum f M 0 L hp
  refine sim_append ht ?_
  rw [ht.1]
  refine (sim_total (k := k) ?_ enum hb).1
  intro y
  exact sim_load _ _ _

end Paper.Seeded.ColumnRefine
