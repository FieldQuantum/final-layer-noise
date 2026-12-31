import Paper.Seeded.ColumnSchedule

/-!
# One shared table contraction per event, two events per retained site

An execution takes the encoded layers, window, mask, and uniform words.
At step k it visits a single row-major site. Its previous state is computed
before updating the output. Earlier draws are never recomputed. The reference
sweep is used only on the specification side of the equality.
-/
set_option autoImplicit false

namespace Paper.Seeded.ColumnSweep
open Finset Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.IntegerQuery Paper.Seeded.ColumnInput
open Paper.Seeded.ColumnPack Paper.Seeded.ColumnLocal Paper.Seeded.ColumnSchedule

variable {L d w p b : ℕ} {G : Layers L} {T : Finset (Site L)}

def Valid (G : Layers L) (d w p : ℕ) : Prop :=
  G.length = d ∧ G.flatten.length ≤ d*(L*L) ∧
  ∀ (T : Finset (Site L)) (i : Site L),
    let gs := cone G (retainedWindow T w i) i
    Fits gs (slots d w) ∧ Small gs p ∧ gs.length ≤ d*(L*L)

theorem encoded_valid (U : Paper.Seeded.FinitePrecision.Gates L d) (m w : ℕ) :
    Valid (encoded U m) d w (Paper.Seeded.GatePrecision.precision L d m + 1) := by
  refine ⟨(input_shape U m).1,(input_shape U m).2,?_⟩
  intro T i
  dsimp only
  rw [cone_eq]
  exact ⟨query_fits U m T w i,small_query U m _ i,query_length U m T w i⟩

/-- Charge the two membership scans for each gate and the site pairs
visited by a radius-one expansion. Recur on the very same region and
layer tail as 'restrictRev'. The gate scan includes rejected gates. -/
def scanOps (C : Finset (Site L)) : Layers L → ℕ
  | [] => 0
  | l :: ls =>
      l.length * (2*C.card + 12) + (16*(L*L)*C.card + 4) +
        scanOps (Paper.Seeded.LightCone.ball C 1) ls

theorem scan_bound (C : Finset (Site L)) (ls : Layers L) :
    scanOps C ls ≤ ls.length * (16*(L*L)*(L*L) + 4) + ls.flatten.length * (2*(L*L)+12) := by
  induction ls generalizing C with
  | nil => simp [scanOps]
  | cons l ls ih =>
    have hc : C.card ≤ L*L := by simpa [Site] using card_le_univ C
    have hg : l.length * (2*C.card+12) ≤ l.length * (2*(L*L)+12) := by gcongr
    have hb : 16*(L*L)*C.card + 4 ≤ 16*(L*L)*(L*L) + 4 := by gcongr
    rw [scanOps, List.length_cons, List.flatten_cons, List.length_append, Nat.succ_mul ls.length,
      Nat.add_mul l.length]
    refine (Nat.add_le_add (Nat.add_le_add hg hb) (ih (Paper.Seeded.LightCone.ball C 1))).trans ?_
    exact le_of_eq (by ring)

/-- The window and cone use their actual scan sizes. The two geometry
tests use the filtered list. Enumeration counts both single labels and
the keys of all L+1 tables. The last 32 units cover the threshold. -/
def setupScan (G : Layers L) (d w : ℕ) (T : Finset (Site L)) (i : Site L) :=
  let H := slots d w
  let A := retainedWindow T w i
  let m := (cone G A i).length
  let xs := alphabet H
  let pairs := xs.product xs
  let n := L*L
  let window := n * (2*T.card + 12)
  let scans := scanOps (insert i A) G.reverse
  let checks := (L+4) * (m+1) * (m+8)
  let labels := xs.length * (H+2) + (L+1) * (pairs.length * 4 + xs.length + 1)
  window + scans + 2 * (checks + labels) + 32

/-- Each reserved setup budget is sufficient before any transfer is run.
The certificate uses both original layer sizes and the filtered length. -/
theorem setup_covers (hG : Valid G d w p) (T : Finset (Site L)) (i : Site L) :
    setupScan G d w T i ≤ setupOps L d (slots d w) := by
  have ht : T.card ≤ L*L := by simpa [Site] using card_le_univ T
  have hm := (hG.2.2 T i).2.2
  have hs := scan_bound (insert i (retainedWindow T w i)) G.reverse
  have hrev : G.reverse.flatten.length = G.flatten.length := by
    rw [List.length_flatten, List.map_reverse, List.sum_reverse, ← List.length_flatten]
  rw [List.length_reverse,hrev,hG.1] at hs
  have hw : L*L * (2*T.card+12) ≤ L*L * (2*(L*L)+12) := by gcongr
  have hall := Nat.add_le_add hw (hs.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hG.2.1) _))
  simp only [setupScan, setupOps, ColumnDP.product_length, alphabet_length, sq]
  rw [add_assoc (L*L * (2*(L*L)+12))]
  exact Nat.add_le_add_right (Nat.add_le_add hall (by gcongr)) _

abbrev Trace (L : ℕ) := ColumnDP.Run (Site L → Bool)

/-- Indexed row-major update. A missing site performs only the control scan. -/
def step (G : Layers L) (d w : ℕ) (T : Finset (Site L))
    (seed : ↥T → Fin (2^b)) (r : Trace L) (j : Fin (L*L)) : Trace L :=
  let i := rowMajor L j
  if h : i ∈ T then
    let A := retainedWindow T w i
    let a := ColumnSchedule.draw d (slots d w) (cone G A i) A i r.val (seed ⟨i,h⟩)
    ⟨Function.update r.val i a.val, r.ops + (L*L+8) + a.ops, max r.peak a.peak⟩
  else ⟨Function.update r.val i false, r.ops + (L*L+8), r.peak⟩

def visit (G : Layers L) (d w : ℕ) (T : Finset (Site L)) (seed : ↥T → Fin (2^b)) :
    ℕ → Trace L
  | 0 => ⟨fun _ => false, 0, 0⟩
  | k+1 =>
    let r := visit G d w T seed k
    if h : k < L*L then step G d w T seed r ⟨k,h⟩ else r

theorem step_eq (hG : Valid G d w p) (seed : ↥T → Fin (2^b)) (r : Trace L)
    (j : Fin (L*L)) (v : Site L) :
    (step G d w T seed r j).val v = if rank v = j.val then
      if h : v ∈ T then
        let A := retainedWindow T w v
        IntegerQuery.draw (cone G A v) A v r.val b (seed ⟨v,h⟩)
      else false
    else r.val v := by
  have hr : rank v = j.val ↔ v = rowMajor L j := by
    change ((rowMajor L).symm v).val = j.val ↔ _
    rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  simp only [step, hr]
  by_cases hv : v = rowMajor L j
  · subst v
    split
    · simp only [Function.update_self, draw_eq (hG.2.2 T _).1, if_true]
    · simp only [Function.update_self, if_true]
  · split <;> simp [Function.update_of_ne hv, hv]

theorem visit_eq (hG : Valid G d w p) (seed : ↥T → Fin (2^b)) {k : ℕ} (hk : k ≤ L*L) :
    (visit G d w T seed k).val =
      sweep T (retainedWindow T w) (fun i => cone G (retainedWindow T w i) i) seed k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    rw [visit, dif_pos (show k < L*L from hk), step_eq hG, sweep]
    simp only [ih (by omega)]

def retained (G : Layers L) (d w b : ℕ) (T : Finset (Site L))
    (seed : ↥T → Fin (2^b)) : ↥T → Bool :=
  let r := visit G d w T seed (L*L)
  fun i => r.val i.val

theorem retained_eq (U : Paper.Seeded.FinitePrecision.Gates L d) (w m b : ℕ) (T : Finset (Site L))
    (seed : ↥T → Fin (2^b)) :
    retained (encoded U m) d w b T seed = output U T w m b seed := by
  funext i
  simp only [retained, visit_eq (encoded_valid U m w) seed le_rfl, cone_eq, output]

def targetOps (L d w : ℕ) := (L*L+8) + drawOps L d (slots d w)

theorem step_bound (hG : Valid G d w p) (seed : ↥T → Fin (2^b)) (r : Trace L)
    (j : Fin (L*L)) :
    let t := step G d w T seed r j
    t.ops ≤ r.ops + targetOps L d w ∧
    t.peak ≤ max r.peak (2^(scale L p (slots d w) + 1 + b)) := by
  unfold step
  dsimp only
  split
  · rename_i h
    have h₁ := hG.2.2 T (rowMajor L j)
    have ht := draw_cost (d := d) h₁.1 h₁.2.1 h₁.2.2 (retainedWindow T w (rowMajor L j))
      (rowMajor L j) r.val (seed ⟨_,h⟩)
    exact ⟨by rw [add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left ht.1 _) _, max_le_max le_rfl ht.2⟩
  · exact ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _, le_max_left _ _⟩

theorem visit_bound (hG : Valid G d w p) (seed : ↥T → Fin (2^b)) (k : ℕ) :
    let r := visit G d w T seed k
    r.ops ≤ k * targetOps L d w ∧
    r.peak ≤ 2^(scale L p (slots d w) + 1 + b) := by
  induction k with
  | zero => simp [visit]
  | succ k ih =>
    rw [visit, Nat.succ_mul]
    dsimp only
    split
    · rename_i hk
      have ht := step_bound hG seed (visit G d w T seed k) ⟨k,hk⟩
      exact ⟨ht.1.trans (Nat.add_le_add_right ih.1 _), ht.2.trans (max_le ih.2 le_rfl)⟩
    · exact ⟨ih.1.trans (Nat.le_add_right _ _), ih.2⟩

end Paper.Seeded.ColumnSweep
