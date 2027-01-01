import Paper.Seeded.ColumnContract
import Paper.Seeded.ColumnDPCost

/-!
# Work schedule and signed register bounds

We price a fixed scan even if a search succeeds early. The charge is a
schedule in word operations, not a wall clock or a cost for Lean's kernel.
An address, a pair of column labels and a Gaussian integer are records,
expanded into bit operations in the bit budget. Lists are sequential,
including a full scan for an indexed gate. No lookup into a previous table
is charged as a single step.

Let n count sites, m count the actual gates in one query, and H count slots.
'factorOps' accounts for the loops inside a call of 'ColumnLocal.cell'.
Reading a prior write may recompute its slot by scanning the entire list.
Counts deliberately allow this even if the slots are cached.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnSchedule
open Finset Paper.Seeded.Circuit Paper.Seeded.IntegerQuery Paper.Seeded.ColumnPack Paper.Seeded.ColumnLocal
open Paper.Seeded.ColumnInput Paper.Seeded.GatePrecision Paper.Seeded.Sampler

def slots (d w : ℕ) := d * (w + 2*d + 1)

/-- An indexed load scans m gates. An address counts earlier equal keys.
The label selects two pairs of output bits by reading its base-16 digit. -/
def addressOps (m H : ℕ) :=
  let get := m + 1
  get + m * (2*get + 4) + 4*H + 12

/-- For each slot check all addresses. For each gate check both inputs
in each copy, allowing m writes per input. For each site check both outputs,
window membership and the recorded bit. Each gate has 16 complex entries. -/
def factorOps (n m H : ℕ) :=
  let addr := addressOps m H
  let wire := 1 + m * (addr + 3*(m+1) + 8)
  let pad := H * (m * (addr + 2) + (4*H+4))
  -- Eight loads for the two factors, plus one for the gate-list filter.
  let gate := m * (4*wire + 2*addr + 9*(m+1) + 2*16 + 12)
  let site := n * (2*wire + 2*n + 12)
  pad + gate + site + 4

/-- The table calls are charged at the actual length of the filtered cone.
Only after counting these calls do we use the global gate bound. -/
theorem factorOps_mono {m m' : ℕ} (n H : ℕ) (hm : m ≤ m') :
    factorOps n m H ≤ factorOps n m' H := by
  simp only [factorOps, addressOps]
  gcongr

theorem work_mono {M M' : ℕ} (Q L : ℕ) (hM : M ≤ M') :
    ColumnDP.work Q L M ≤ ColumnDP.work Q L M' := by
  unfold ColumnDP.work
  gcongr

/-- Window, cone, and two geometry checks. At each layer one can compute
the new ball by visiting every ordered pair of sites. Two fresh enumerations
of single-column labels and pair keys are allowed per target. -/
def setupOps (L d H : ℕ) :=
  let n := L*L
  let m := d*n
  let Q := 16^H
  let coneOps := n * (2*n+12) + d * (16*n*n + 4) + m * (2*n+12)
  let checks := (L+4) * (m+1) * (m+8)
  let labels := Q * (H+2) + (L+1) * (Q^2 * 4 + Q + 1)
  coneOps + 2 * (checks + labels) + 32

/-- Total work of one retained draw, two measured calls plus the setup
and threshold work. 'ColumnDP.work' charges linear table searches. -/
def drawOps (L d H : ℕ) :=
  let n := L*L
  setupOps L d H + 2 * ColumnDP.work (16^H) L (factorOps n (d*n) H)

/-- Number of magnitude bits up to the inclusive power of two. -/
def scale (L p H : ℕ) := (4*H + (p+1)*2*H) * (L+1)

theorem peak_identity (L p H : ℕ) :
    (16^H * 2^((p+1)*2*H))^(L+1) = 2^scale L p H := by
  unfold scale
  rw [pow_mul 2 _ (L+1), pow_add 2 (4*H), pow_mul 2 4]
  rfl

variable {L d H p b : ℕ} {gs : List (WordGate L)}

/-- The counter is derived from the same table execution as the value.
The bound on local products is independent of cancellations in the final sum. -/
theorem measured (h : Fits gs H) (hg : Small gs p) (M : ℕ)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let r := ColumnContract.run H M gs A i x s
    r.ops = ColumnDP.work (16^H) L M ∧
    ColumnDP.Within r (2^scale L p H) ∧
    r.val = (numerator gs A i x s : GaussianInt) := by
  refine ⟨?_,?_,ColumnContract.run_eq h M A i x s⟩
  · rw [ColumnContract.run, dif_pos h, ColumnDP.execute_ops, alphabet_length]
  · rw [ColumnContract.run, dif_pos h, ← peak_identity, ← alphabet_length]
    exact ColumnDP.execute_within _ _ _ _ _ (by rw [alphabet_length]; exact Nat.one_le_pow _ _ (by decide))
      (Nat.one_le_pow _ _ (by decide)) (fun k _ u v w => cell_le hg h A i x s k u v w)

/-- The division-free branch also covers the fallback at zero mass. -/
def comparePeak (b u v r : ℕ) :=
  max (max (u+v) (u*2^b)) (max ((r+1)*(u+v)) ((r+1)*2))

theorem compare_le {u v r k : ℕ} (hu : u ≤ 2^k) (hv : v ≤ 2^k) (hr : r < 2^b) :
    comparePeak b u v r ≤ 2^(k+1+b) := by
  have h : u+v ≤ 2^(k+1) := by rw [pow_succ, mul_two]; exact Nat.add_le_add hu hv
  have h' : 2 ≤ 2^(k+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)
  unfold comparePeak
  rw [pow_add]
  refine max_le (max_le (h.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h))) ?_
  rw [Nat.mul_comm (2^(k+1))]
  exact max_le (Nat.mul_le_mul hr h) (Nat.mul_le_mul hr h')

/-- Materialize both complex results once. The trace includes threshold
intermediates even when the zero-mass branch is taken. -/
def draw (d H : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (seed : Fin (2^b)) : ColumnDP.Run Bool :=
  let M := factorOps (L*L) gs.length H
  let a := ColumnContract.run H M gs A i x false
  let c := ColumnContract.run H M gs A i x true
  let u := a.val.re.toNat
  let v := c.val.re.toNat
  ⟨threshold b u v seed.val, setupOps L d H + a.ops + c.ops,
    max (max a.peak c.peak) (comparePeak b u v seed.val)⟩

theorem draw_eq (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (seed : Fin (2^b)) :
    (draw d H gs A i x seed).val = IntegerQuery.draw gs A i x b seed := by
  simp only [draw, ColumnContract.recover h, threshold_eq, IntegerQuery.draw]

theorem draw_cost (h : Fits gs H) (hg : Small gs p) (hlen : gs.length ≤ d*(L*L))
    (A : Finset (Site L))
    (i : Site L) (x : Site L → Bool) (seed : Fin (2^b)) :
    let r := draw d H gs A i x seed
    r.ops ≤ drawOps L d H ∧ r.peak ≤ 2^(scale L p H + 1 + b) := by
  let M := factorOps (L*L) gs.length H
  have ha := measured h hg M A i x false
  have hc := measured h hg M A i x true
  have re_le (z : GaussianInt) : z.re.toNat ≤ ColumnDP.size z :=
    by unfold ColumnDP.size; omega
  have hs : 2^scale L p H ≤ (2:ℕ)^(scale L p H + 1 + b) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · simp only [draw, drawOps, M] at ha hc ⊢
    rw [ha.1,hc.1,two_mul,add_assoc]
    have hw := work_mono (16^H) L (factorOps_mono (L*L) H hlen)
    exact Nat.add_le_add_left (Nat.add_le_add hw hw) _
  · exact max_le (max_le (ha.2.1.2.trans hs) (hc.2.1.2.trans hs))
      (compare_le ((re_le _).trans ha.2.1.1) ((re_le _).trans hc.2.1.1) seed.isLt)

end Paper.Seeded.ColumnSchedule
