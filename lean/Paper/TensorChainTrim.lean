import Paper.TensorChainRefine

/-!
# Arithmetic cost on the clipped rows alone

The word evaluator may scan the entire column. For the sharper per-column
arithmetic statement, evaluate only the factors in the clipped rows. Every
omitted factor is one. The number of gate occurrences assigned to any
column in one layer is at most the height, even if an edge is written in
the opposite orientation.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.TensorCost Paper.Sampler

variable {L d : ℕ}

/-- Address of the endpoint in the column that owns a gate occurrence. -/
def anchor (g : WordGate L) : Site L := if g.1.2 ≤ g.2.1.2 then g.1 else g.2.1

theorem anchor_col (g : WordGate L) : (anchor g).2 = owner g := by
  unfold anchor owner
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

private theorem anchors_nodup (l : List (WordGate L)) (h : l.Pairwise Apart) :
    (l.map anchor).Nodup := by
  apply List.pairwise_map.mpr
  apply h.imp
  intro g k hg
  unfold anchor
  split_ifs
  · exact hg.1
  · exact hg.2.1
  · exact hg.2.2.1
  · exact hg.2.2.2

theorem slice_length_le (ls : Layers L d) (w : ℕ) (i : Site L) (j : ℕ) (t : Fin d)
    (hm : Matching (ls t))
    (hs : ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (slice ls j t).length ≤ height w d i := by
  let l := (slice ls j t).map anchor
  have hnodup : l.Nodup := anchors_nodup _ (hm.2.filter _)
  have hm' (v : Site L) (hv : v ∈ l.toFinset) :
      v.2.val = j ∧ inside w d i v.1 := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hg
    rw [anchor_col]
    refine ⟨of_decide_eq_true h₂, ?_⟩
    unfold anchor
    split
    · exact (hs g h₁).1
    · exact (hs g h₁).2
  suffices l.toFinset.card ≤ (range (height w d i)).card by
    simpa only [List.toFinset_card_of_nodup hnodup, card_range, l, List.length_map] using this
  refine card_le_card_of_injOn (fun v => v.1.val - base w d i)
    (fun v hv => mem_range.mpr (hm' v hv).2.2) ?_
  intro a ha b hb hab
  change a.1.val - base w d i = b.1.val - base w d i at hab
  have ha' := (hm' a ha).2.1
  have hb' := (hm' b hb).2.1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext ((hm' a ha).1.trans (hm' b hb).1.symm))

theorem columnCount_le (ls : Layers L d) (w : ℕ) (i : Site L) (j : ℕ)
    (hm : ∀ t, Matching (ls t))
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    columnCount ls j ≤ d*height w d i := by
  apply le_trans (b := ∑ _ : Fin d, height w d i)
  · exact sum_le_sum fun t _ => slice_length_le ls w i j t (hm t) (hs t)
  · simp

def stripRow (w d : ℕ) (i : Site L) (r : Fin (height w d i)) : Fin L :=
  ⟨base w d i + r.val, by have := r.isLt; unfold height at this; omega⟩

theorem prod_stripRow {R : Type*} [CommMonoid R] (w d : ℕ) (i : Site L)
    (f : Fin L → R) (hf : ∀ r, ¬inside w d i r → f r = 1) :
    (∏ r, f (stripRow w d i r)) = ∏ r, f r := by
  have hi : Function.Injective (stripRow w d i) := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  refine Fintype.prod_of_injective _ hi _ _ ?_ (fun _ => rfl)
  intro v hv
  apply hf v
  intro hin
  exact hv ⟨⟨v.val - base w d i, hin.2⟩, Fin.ext (Nat.add_sub_of_le hin.1)⟩

theorem observed_inside (T : Finset (Site L)) (w d : ℕ) (i : Site L) :
    ∀ v ∈ insert i (retainedWindow T w i), inside w d i v.1 := by
  intro v hv
  exact inside_of_ball (LightCone.subset_ball (insert i (windowOf w i)) d
    (insert_subset_insert i inter_subset_right hv))

theorem wire_omitted (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (a : Fin (dim w d i))
    (hA : ∀ z ∈ insert i A, inside w d i z.1) (hv : ¬inside w d i v.1) :
    wire ls A i x s v (readWire w d i a v.1) = 1 := by
  have h : v ∉ insert i A := fun e => hv (hA v e)
  have h₁ : v ≠ i := fun e => h (mem_insert.mpr (.inl e))
  have h₂ : v ∉ A := fun e => h (mem_insert_of_mem e)
  simp [wire, readWire, hv, accept, h₁, h₂]

variable (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool)

/-- Charge only coefficient operations. The incidence and column lists
depend on addresses and can be computed once for all transfer entries. -/
def trimmed (j : ℕ) (a b : Fin (dim w d i)) : GaussianInt × ℕ :=
  let wires := if hj : j < L then
      chargedProd (List.ofFn fun r : Fin (height w d i) =>
        let row := stripRow w d i r
        (wire ls A i x s (row, ⟨j,hj⟩) (readWire w d i a row), d+2))
    else (1, 0)
  let gates := chargedProd (List.ofFn fun t =>
    chargedProd ((slice ls j t).map fun g =>
      (gate t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1), 1)))
  (wires.1 * gates.1, wires.2 + gates.2 + 1)

theorem trimmed_value (hA : ∀ v ∈ insert i A, inside w d i v.1) :
    plain (trimmed ls A w i x s) = kernel ls A w i x s := by
  funext j a b
  by_cases hj : j < L
  · simp only [plain, trimmed, kernel, column, dif_pos hj, chargedProd_value, List.map_ofFn,
      List.prod_ofFn, Function.comp_def, List.map_map]
    congr 1
    exact prod_stripRow w d i (fun r => wire ls A i x s (r, ⟨j,hj⟩) (readWire w d i a r))
      (fun r hr => wire_omitted ls A w i x s (r, ⟨j,hj⟩) a hA hr)
  · simp only [plain, trimmed, kernel, column, dif_neg hj, chargedProd_value, List.map_ofFn,
      List.prod_ofFn, Function.comp_def, List.map_map]

theorem trimmed_cost {j : ℕ} (hj : j < L) (a b : Fin (dim w d i)) :
    (trimmed ls A w i x s j a b).2 =
      height w d i * (d+3) + d+1 + 2*columnCount ls j := by
  simp only [trimmed, dif_pos hj, chargedProd_ofFn, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  have he (t : Fin d) :
      (chargedProd ((slice ls j t).map fun g =>
        (gate t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1), 1))).2 =
      2*(slice ls j t).length := chargedProd_const _ _ 1 fun _ => rfl
  simp_rw [he]
  rw [← mul_sum, columnCount]
  ring

/-- Equality to the same integer numerator as the unrestricted evaluator. -/
theorem trimmed_numerator (hA : ∀ v ∈ insert i A, inside w d i v.1)
    (hm : ∀ t, Matching (ls t)) (hne : ∀ t, ∀ g ∈ ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (chargedTransfer (trimmed ls A w i x s) L).1 =
      (numerator (List.ofFn ls).flatten A i x s : GaussianInt) := by
  rw [chargedTransfer_value, trimmed_value ls A w i x s hA,
    ← chargedKernel_value, ← chargedTransfer_value]
  exact transfer_eq_numerator ls A w i x s hm hne hs

end Paper.TensorChain
