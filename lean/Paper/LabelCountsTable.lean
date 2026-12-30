import Paper.LabelCountsMachine

/-!
# Stored five-label count table

A seed-independent variant of the two passes in LabelCountsMachine.
The output is indexed by site, so the same table can be used for every
seed by the retained sampler. The lookup only reads a stored row.
-/

set_option autoImplicit false
namespace Paper.LabelCounts
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.LabelWords

variable {I : Type} [Fintype I] [Nonempty I] {b L : ℕ}

/-- A single charged row once the global minimum is available.
The final charge includes storing the five numbers. -/
def makeRow (b : ℕ) (hi lo : ℤ) (g : ℕ) : (Label → ℕ) × ℕ :=
  let p := prepare b hi lo
  let c := row (width b) p.1.1 p.1.2.1 p.1.2.2 g
  (c.1, p.2 + c.2 + 128*(width b+1))

theorem makeRow_spec {hi lo : I → ℤ} (h : Ready b hi lo) (i : I) :
    (makeRow b (hi i) (lo i) (commonCount b hi lo)).1 = counts b hi lo i ∧
    (makeRow b (hi i) (lo i) (commonCount b hi lo)).2 ≤ 16384*(b+5)^2 := by
  obtain ⟨hr,hl,hg⟩ := count_bounds b hi lo h.ordered i
  obtain ⟨hp,cp⟩ := prepare_spec (h.upper i) (h.lower i)
  change _ = (2^b, localCount b hi lo i, clip (2^b) (lo i)) at hp
  obtain ⟨hc,cc⟩ := row_spec (width_big b) hr hl hg
  change _ = counts b hi lo i at hc
  simp only [makeRow,hp,hc,true_and]
  unfold width at cp cc ⊢
  nlinarith only [cp,cc]

abbrev StoredRows (L : ℕ) := _root_.Vector ((Label → ℕ) × ℕ) (L*L)

/-- The vector is built once, in the physical row-major order. -/
def buildRows (b : ℕ) (hi lo : Site L → ℤ) (g : ℕ) : StoredRows L :=
  _root_.Vector.ofFn fun j =>
    let i := Sampler.rowMajor L j
    makeRow b (hi i) (lo i) g

def rowLookup (v : StoredRows L) (i : Site L) : Label → ℕ :=
  v[((Sampler.rowMajor L).symm i).val].1

def rowsCharge (v : StoredRows L) : ℕ :=
  ∑ j : Fin (L*L), v[j.val].2

/-- The first pass computes the minimum. The second writes all rows.
Cost annotations are summed over the fixed vector of sites. -/
def binaryTable (b : ℕ) (hi lo : Site L → ℤ) : (Site L → Label → ℕ) × ℕ :=
  let g := firstPass b hi lo (List.ofFn (Sampler.rowMajor L))
  let v := buildRows b hi lo g.1
  (rowLookup v, g.2 + rowsCharge v)

variable [Nonempty (Site L)] {hi lo : Site L → ℤ}

theorem binaryTable_spec (h : Ready b hi lo) :
    (binaryTable b hi lo).1 = counts b hi lo ∧
    (binaryTable b hi lo).2 ≤ (L*L+1)*(32768*(b+5)^2) := by
  have hs : ∀ i, i ∈ List.ofFn (Sampler.rowMajor L) :=
    fun i => List.mem_ofFn.mpr ((Sampler.rowMajor L).surjective i)
  have hg := firstPass_value h hs
  simp only [binaryTable,hg]
  constructor
  · funext i
    simp [rowLookup,buildRows,(makeRow_spec h i).1]
  · have hc := (firstPass_spec h (List.ofFn (Sampler.rowMajor L))).2
    rw [List.length_ofFn] at hc
    have hm : rowsCharge (buildRows b hi lo (commonCount b hi lo)) ≤
        L*L*(16384*(b+5)^2) := by
      unfold rowsCharge
      refine (sum_le_sum (g := fun _ => 16384*(b+5)^2) ?_).trans (by simp)
      intro j _
      simpa [buildRows] using (makeRow_spec h (Sampler.rowMajor L j)).2
    have hx : 512*(width b+1) ≤ 16384*(b+5)^2 := by
      unfold width
      nlinarith
    refine (add_le_add (hc.trans (Nat.mul_le_mul_left _ hx)) hm).trans ?_
    rw [Nat.succ_mul]
    nlinarith

theorem physical_table (N : Site L → QubitChannel) (b : ℕ) (hi lo : Site L → ℤ)
    (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ)/2^b - lamHi (N i)| ≤ 8/2^b)
    (hlo : ∀ i, |(lo i:ℝ)/2^b - lamLo (N i)| ≤ 8/2^b) :
    (binaryTable b hi lo).1 = counts b hi lo ∧
    (binaryTable b hi lo).2 ≤ (L*L+1)*(32768*(b+5)^2) :=
  binaryTable_spec (ready_of_spectrum N hord hhi hlo)

end Paper.LabelCounts
