import Paper.UniformProgram
import Paper.NewBranchBatch

/-!
# A finite control word for the uniform version of Theorem 2

A prefix test selects the output. The scan for the first one selects the
main batch precision and its tape. Both charges are included. The input
can end at the later of those two stopping positions. Even the charge
of scanning the accuracy is independent of any continuation.
-/
set_option autoImplicit false
namespace Paper.ReleaseUniform
open Paper.AccuracyInput (Represents first_exists read scan bump)
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.NewBranch
open Paper.UniformAccuracy (FullTape blend)
open Paper.RouteCostModel (reply)
open Paper.OracleInput (configure configure_spec header gateBits)
variable {b c : ℕ → Bool} {k i : ℕ} {ε : ℝ}
variable {σ : ℕ → Fin 4} {L d M : ℕ}

/-- The scan stops with the same integer and the same bit cost. -/
theorem scan_congr (hb : ∃ j, b j = true) (hc : ∃ j, c j = true)
    (h : ∀ j ≤ Nat.find hb, b j = c j) (hi : i ≤ Nat.find hb) (hj : i ≤ Nat.find hc) :
    scan b hb i hi = scan c hc i hj := by
  have aux (n i : ℕ) (hi : i ≤ Nat.find hb) (hj : i ≤ Nat.find hc)
      (he : i + n = Nat.find hb) : scan b hb i hi = scan c hc i hj := by
    induction n generalizing i with
    | zero =>
      have ht := he.symm ▸ Nat.find_spec hb
      have hx : b i = true := by simpa using ht
      conv => rhs; rw [scan]
      rw [scan, dif_pos hx, dif_pos ((h i hi).symm.trans hx)]
    | succ n ih =>
      have hx := Nat.find_min hb (m := i) (by omega)
      have hy : c i ≠ true := by rw [← h i hi]; exact hx
      have hi' : (bump i).1 + n = Nat.find hb := by
        rw [(AccuracyInput.bump_spec i).1]
        omega
      conv => rhs; rw [scan]
      rw [scan, dif_neg hx, dif_neg hy]
      have e := ih (bump i).1 (by omega)
        (by rw [(AccuracyInput.bump_spec i).1]; exact lt_of_le_of_ne hj
              (fun h => hy (h.symm ▸ Nat.find_spec hc))) hi'
      simp only [e]
  exact aux (Nat.find hb - i) i hi hj (by omega)

structure Plan where
  high : Bool
  M : ℕ
  testCost : ℕ
  scanCost : ℕ

def plan (k : ℕ) (b : ℕ → Bool) (hb : ∃ j, b j = true) : Plan :=
  let t := NewMain.prefix b k
  let u := read b hb
  ⟨t.1,u.1,t.2,u.2⟩

def cells (k : ℕ) {b : ℕ → Bool} (hb : ∃ j, b j = true) :=
  max k (Nat.find hb + 1)

theorem plan_congr (hb : ∃ j, b j = true) (hc : ∃ j, c j = true)
    (h : ∀ j < cells k hb, b j = c j) : plan k b hb = plan k c hc := by
  have t := NewMain.prefix_congr (k := k) (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
  have u : read b hb = read c hc := scan_congr hb hc
    (fun i hi => h i (lt_of_lt_of_le (Nat.lt_succ_of_le hi) (le_max_right _ _))) _ _
  rw [plan, plan, t, u]

def pad {m : ℕ} (w : Fin m → Bool) (i : ℕ) : Bool :=
  if h : i < m then w ⟨i,h⟩ else false

/-- The implemented control can be fed a finite vector. No real number
or exact test on the requested tolerance is an input. -/
def prepare (k : ℕ) {m : ℕ} (w : Fin m → Bool) (hw : ∃ j, pad w j = true) : Plan :=
  plan k (pad w) hw

theorem finite_control (k : ℕ) (he : 0 < ε) (hb : Represents b ε) :
    let h := first_exists hb he
    let m := cells k h
    let w := fun i : Fin m => b i.val
    (m:ℝ) ≤ k + 2/ε ∧
    ∃ hw : ∃ j, pad w j = true, prepare k w hw = plan k b h := by
  intro h m w
  have hi : Nat.find h < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hs : ∀ i < m, b i = pad w i := fun i ht => by simp [pad, ht, w]
  have hw : ∃ j, pad w j = true := ⟨_, (hs _ hi).symm.trans (Nat.find_spec h)⟩
  refine ⟨?_,hw,(plan_congr h hw hs).symm⟩
  have hr := (AccuracyInput.budget hb he h).2.1
  have h₁ : Nat.find h + 1 ≤ (read b h).1 := by
    rw [(AccuracyInput.read_spec h).1]
    exact Nat.lt_two_pow_self.le
  have h₂ : m ≤ k + (read b h).1 := max_le (Nat.le_add_right _ _) (by omega)
  apply (Nat.cast_le (α := ℝ) |>.mpr h₂).trans
  rw [Nat.cast_add]
  exact add_le_add_left hr _

/-- Two finite batches. Their entries need not coincide when the two
precisions happen to agree. The sampler does not access a full service. -/
abbrev Inputs (σ : ℕ → Fin 4) (L d : ℕ) := Batch σ L d × Batch σ L d

def run (K A : ℕ) (p : Plan) (z : Inputs σ L d) (s : FullTape L p.M) :
    (Site L → Bool) × ℕ :=
  let f := sample K p.M z.1 s.1
  let g := blend (table z.2) K A s.2
  (if p.high then g.1 else f.1, p.testCost + (p.scanCost + f.2) + g.2 + 1)

/-- The auxiliary loop only reads the same gate cells as a direct loop
at reciprocal precision M. This equality includes the ticket charge. -/
theorem ticket_table (o : Service σ L d) (K M A : ℕ) (s : Tape L M) :
    NewSquareTicket.run (table (reply o M)) K M A s = NewSquareTicket.run o K M A s := by
  have e : OperationalCost.matrix (table (reply o M)) (configure L d K M).1.r
      (configure L d K M).1.gateRequest =
      OperationalCost.matrix o (configure L d K M).1.r (configure L d K M).1.gateRequest := by
    rw [(configure_spec L d K M).1]
    rfl
  simp only [NewSquareTicket.run, OperationalCost.core, OperationalCost.load, e]

theorem blend_table (o : Service σ L d) (K A : ℕ) (s : UniformAccuracy.PairTape L) :
    blend (table (reply o 4)) K A s = blend o K A s := by
  have e := sample_eq o K 4 s.2.1
  unfold sample at e
  simp only [blend, e, ticket_table]

/-- Specialization of a service agrees as a pair, not just in law. -/
theorem exact_run (o : Service σ L d) (K A k : ℕ) (hb : ∃ j, b j = true)
    (s : FullTape L (read b hb).1) :
    run K A (plan k b hb) (reply o (read b hb).1, reply o 4) s =
      UniformAccuracy.run o K A k b hb s := by
  simp only [run, plan, sample_eq, blend_table, UniformAccuracy.run]

end Paper.ReleaseUniform
