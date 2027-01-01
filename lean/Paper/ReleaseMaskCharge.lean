import Paper.ReleaseInputCharge

/-!
# SM S2. Charging the two passes over the loss mask

The original loop uses a single allowance for the mask and final fill.
Here the two passes record the charges returned by the binary comparisons.
Only lost sites pay for the second comparison. The unused half of the
allowance is retained for the set difference, membership and output passes.

Every comparison uses the same width and operands as in the operational
loop. All three sweeps of the finite-input sampler keep their outputs,
and the original per-tape bound covers the more detailed charges.
-/
set_option autoImplicit false

namespace Paper.ReleaseMaskCharge
open Finset Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.TensorCost
open Paper.ReadoutSeeds (Table Seed Words)
open Paper.OracleInput (Record lookup maskCost Header configure configure_spec header bits)
open Paper.OperationalCost (asTape sweep)
open Paper.NewBranch (Batch Accept table)
open Paper.ReleaseEncoding (Tables Sound)
open Paper.ReleaseUniform (Plan)
open Paper.UniformAccuracy (FullTape)
variable {σ : ℕ → Fin 4} {L d M W g u b T j K A : ℕ} {γ : ℝ}

/-- Mark a site by the strict test on its flag word. -/
def flags (W g : ℕ) (r : Words L b) : Finset (Site L) × ℕ :=
  let test := fun i => Bit.lt W (r i).val g
  (univ.filter fun i => (test i).1, ∑ i, (test i).2)

/-- On a lost site the complementary weak comparison determines the new bit.
The retained part of the record is copied unchanged. -/
def fill (W : ℕ) (S : Finset (Site L)) (u : ℕ) (r : Words L b) (v : Record L) :
    Record L × ℕ :=
  let test := fun i => Bit.le W u (r i).val
  (Vector.ofFn fun j =>
    let i := Sampler.rowMajor L j
    if i ∈ S then (test i).1 else v[j.val],
   ∑ i ∈ S, (test i).2)

/-- The two counts are n flag tests and exactly |S| fill tests. -/
theorem comparison_cost (s : Seed L b) (v : Record L) (hb : b < W)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    let a := flags W g s.1
    let c := fill W a.1 u s.2 v
    a.1 = ReadoutSeeds.mask g s.1 ∧ c.1 = OracleInput.finish a.1 u s.2 v ∧
    a.2 + c.2 ≤ (L*L + a.1.card) * (32*(W+1)) := by
  intro a c
  have hw : 2^b < (2:ℕ)^W := Nat.pow_lt_pow_right (by decide) hb
  refine ⟨bitMask_eq _ hg hb,bitFinish_eq _ _ _ hu hb,?_⟩
  rw [Nat.add_mul]
  have hn : (univ : Finset (Site L)).card = L*L := by simp [Site]
  have hf (i : Site L) : (Bit.lt W (s.1 i).val g).2 ≤ 32*(W+1) :=
    (Bit.lt_spec ((s.1 i).isLt.trans hw) (hg.trans_lt hw)).2
  have hi (i : Site L) : (Bit.le W u (s.2 i).val).2 ≤ 32*(W+1) :=
    (Bit.le_spec (hu.trans_lt hw) ((s.2 i).isLt.trans hw)).2
  exact Nat.add_le_add ((sum_le_card_nsmul _ _ _ (fun i _ => hf i)).trans_eq
    (by rw [hn,smul_eq_mul])) ((sum_le_card_nsmul _ _ _ (fun i _ => hi i)).trans_eq
    (by rw [smul_eq_mul]))

def reserve (L W : ℕ) := 32*(L*L+1)^2 * opCost W

/-- Even two complete membership scans per site and two linear passes
fit in the reserve at eight word operations per visited entry. -/
theorem scan_room (S : Finset (Site L)) (W : ℕ) :
    8 * (2 * (L*L) * S.card + 2 * (L*L)) * opCost W ≤ reserve L W := by
  have hc : S.card ≤ L*L := by simpa [Site] using card_le_univ S
  apply Nat.mul_le_mul_right
  nlinarith [Nat.mul_le_mul_left (L*L) hc]

private theorem budget (S : Finset (Site L)) (W : ℕ) :
    (L*L + S.card)*(32*(W+1)) + reserve L W ≤ maskCost L * opCost W := by
  have hc : S.card ≤ L*L := by simpa [Site] using card_le_univ S
  have hw : 32*(W+1) ≤ opCost W := by unfold opCost; nlinarith
  have hr : L*L + S.card ≤ 32*(L*L+1)^2 := by nlinarith
  exact (Nat.add_le_add_right (Nat.mul_le_mul hr hw) _).trans_eq
    (by unfold reserve maskCost; ring)

def machine (W : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) : (Site L → Bool) × ℕ :=
  let a := flags W g s.1
  let v := sweep W ls (univ \ a.1) w (fun i => s.2 i.val)
  let c := fill W a.1 u s.2 v.1
  (lookup c.1, v.2 + (a.2 + c.2 + reserve L W))

theorem machine_le (ls : Table L) (w : ℕ) (s : Seed L b) (hb : b < W)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    let a := machine W ls w g u s
    let z := OperationalCost.machine W ls w g u s
    a.1 = z.1 ∧ a.2 ≤ z.2 := by
  let f := flags W g s.1
  let v := sweep W ls (univ \ f.1) w (fun i => s.2 i.val)
  have h := (comparison_cost s v.1 hb hg hu).2.2
  exact ⟨rfl,Nat.add_le_add_left ((Nat.add_le_add_right h _).trans (budget f.1 W)) v.2⟩

private def core (o : Service σ L d) (q : Header) (g : ℕ) (s : Seed L q.b) :
    (Site L → Bool) × ℕ :=
  let W := digitsIn L d q.r q.b
  let t := OperationalCost.load o q.r q.gateRequest
  let y := machine W t.1.1 q.history g q.fair s
  (y.1,t.2 + t.1.2*opCost W + y.2)

private theorem core_le (o : Service σ L d) (q : Header) (s : Seed L q.b)
    (hg : g ≤ 2^q.b) (hu : q.fair ≤ 2^q.b) :
    (core o q g s).1 = (OperationalCost.core o q q.history g s).1 ∧
    (core o q g s).2 ≤ (OperationalCost.core o q q.history g s).2 := by
  have hb : q.b < digitsIn L d q.r q.b := by unfold digitsIn; omega
  have hm := machine_le (OperationalCost.load o q.r q.gateRequest).1.1 q.history s hb hg hu
  exact ⟨hm.1,Nat.add_le_add_left hm.2 _⟩

def direct (z : Batch σ L d) (K M : ℕ) (s : Tape L M) : (Site L → Bool) × ℕ :=
  let o := table z
  let u := o.control K M
  let q := u.1
  let y := core o q u.2.1 (asTape q (o.header_eq K M) s)
  (y.1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + y.2)

/-- The ordinary mask uses only the requested noise cell. No full
oracle or consistency with unrequested precisions is required. -/
theorem direct_le {U : Gates σ L d} {z : Batch σ L d} (K : ℕ)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hz : Accept U γ M T j z) (s : Tape L M) :
    let a := direct z K M s
    let t := NewBranch.sample K M z s
    a.1 = t.1 ∧ a.2 ≤ t.2 := by
  let o := table z
  let q := (o.control K M).1
  have hq : q = header L d K M := o.header_eq K M
  have hu : q.fair ≤ 2^q.b := by rw [hq]; exact Nat.div_le_self _ _
  have hg : (o.control K M).2.1 ≤ 2^q.b := by
    have h := (OracleInput.threshold_spec h₀ h₁ (hz none).valid (hz none).encoded
      (OracleInput.boot_fits L d K M)).1
    rw [hq]
    simp only [o,Service.control,(configure_spec L d K M).1,header,table,Reply.read]
    exact h.trans_le (OracleInput.clip_le _ _)
  have hm := core_le o q (asTape q hq s) hg hu
  simp only [direct,NewBranch.sample,OperationalCost.run,Option.getD]
  unfold q o at hm
  exact ⟨hm.1,Nat.add_le_add_left hm.2 _⟩

def auxiliary (z : Batch σ L d) (K M A : ℕ) (s : Tape L M) : (Site L → Bool) × ℕ :=
  let p := configure L d K M
  let q := p.1
  let t := NewBasicTicket.ticket A q.n M
  let y := core (table z) q t.1 (asTape q (configure_spec L d K M).1 s)
  (y.1,p.2 + 2*q.n*q.b + y.2 + t.2)

theorem auxiliary_le (z : Batch σ L d) (K M A : ℕ) (s : Tape L M) :
    let a := auxiliary z K M A s
    let t := NewSquareTicket.run (table z) K M A s
    a.1 = t.1 ∧ a.2 ≤ t.2 := by
  let q := (configure L d K M).1
  have hq : q = header L d K M := (configure_spec L d K M).1
  have hu : q.fair ≤ 2^q.b := by rw [hq]; exact Nat.div_le_self _ _
  have hg : (NewBasicTicket.ticket A q.n M).1 ≤ 2^q.b := by
    rw [hq]
    exact NewBasicTicket.g_le _ _ _
  have h := core_le (table z) q (asTape q hq s) hg hu
  simp only [auxiliary,NewSquareTicket.run]
  unfold q at h
  exact ⟨h.1,Nat.add_le_add_right (Nat.add_le_add_left h.2 _) _⟩

/-- Full bill with the individual mask and fill comparisons, including
both discarded outputs. -/
def evaluate (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    (Site L → Bool) × ℕ :=
  let z := ReleaseEncoding.load T j y
  let f := direct z.1 K p.M s.1
  let g := direct z.2 K 4 s.2.2.1
  let a := auxiliary z.2 K 4 A s.2.2.2
  (if p.high then (if s.2.1 then g.1 else a.1) else f.1,
    p.testCost + (p.scanCost + f.2) + (g.2 + a.2 + 1) + 1)

/-- Pointwise refinement of both components under the same signed input
model. Neither a lower bound on the noise nor measurability is needed. -/
theorem evaluate_le (T j K A : ℕ) (p : Plan) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {X : Ensemble σ L d} {y : Tables σ L d p.M} (hy : Sound X γ y) (s : FullTape L p.M) :
    let a := evaluate T j K A p y s
    let t := ReleaseEncoding.sample T j K A p y s
    a.1 = t.1 ∧ a.2 ≤ t.2 := by
  have hz := ReleaseEncoding.load_valid T j h₀ h₁ hy
  obtain ⟨ef,hf⟩ := direct_le K h₀ h₁ hz.1 s.1
  obtain ⟨eg,hg⟩ := direct_le K h₀ h₁ hz.2 s.2.2.1
  obtain ⟨ea,ha⟩ := auxiliary_le (ReleaseEncoding.load T j y).2 K 4 A s.2.2.2
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_left hf _) _)
    (Nat.add_le_add_right (Nat.add_le_add hg ha) _)) _⟩
  simp only [evaluate,ef,eg,ea,ReleaseEncoding.sample,ReleaseUniform.run,
    UniformAccuracy.blend,NewBranch.sample]

open Paper.AccuracyInput (Represents first_exists)
open Paper.ReleaseUniform (cells pad prepare)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (empirical)

/-- The actual finite prefix, both tables and the same random tapes
suffice for the detailed count. The output law is unchanged. -/
theorem certified {k q : ℕ} {R B ε : ℝ} {r : ℕ → Bool}
    (H : ReleaseEncoding.Sampling d K A k R T j B q)
    (he : 0 < ε) (hu : ε ≤ 1) (hr : Represents r ε) :
    let m := cells k (first_exists hr he)
    let w := fun i : Fin m => r i.val
    ∃ hw : ∃ i, pad w i = true,
    let p := prepare k w hw
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
    let n := L*L
    (ReleaseEncoding.count σ L d m p.M : ℝ) ≤ B*(↑n/ε)^q ∧
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      ∀ (X : Ensemble σ L d) (y : Tables σ L d p.M), Sound X γ y →
        empirical (fun s => (evaluate T j K A p y s).1) =
          empirical (fun s => (ReleaseEncoding.sample T j K A p y s).1) ∧
        ∀ s : FullTape L p.M, ((evaluate T j K A p y s).2 : ℝ) ≤ B*(↑n/ε)^q := by
  intro m w
  obtain ⟨hw,hw'⟩ := H.charges he hu hr
  refine ⟨hw,?_⟩
  intro p σ hσ L hL n
  obtain ⟨hc,ht⟩ := hw' hσ L hL
  refine ⟨hc,?_⟩
  intro γ h₀ h₁ X y hy
  have ha := evaluate_le T j K A p h₀ h₁ hy
  refine ⟨?_,
    fun s => (Nat.cast_le.mpr (ha s).2).trans (ht γ h₀ h₁ X y hy s)⟩
  simp only [fun s => (ha s).1]

end Paper.ReleaseMaskCharge
