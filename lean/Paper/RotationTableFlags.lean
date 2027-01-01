import Paper.RotationTableWidth

/-!
# Selecting last-touching occurrences by scanning the physical edge list

The edge list and loop bounds are fixed by the layout. Comparisons consume
one low bit at a time. Using L digits for a site coordinate keeps a simple
polynomial bound. Earlier edges need no comparisons when testing whether a
given occurrence is last.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.Circuit Paper.GatePrecision Paper.OracleInput

variable {L d : ℕ}

/-- Equality of two unsigned words, including the zero-width case. -/
def equalWord : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _ => (true, 1)
  | w+1, x, y =>
    let tail := equalWord w (x/2) (y/2)
    (decide (x%2 = y%2) && tail.1, tail.2 + 8)

theorem equalWord_spec {w x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (equalWord w x y).1 = decide (x = y) ∧ (equalWord w x y).2 = 8*w+1 := by
  induction w generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    simp [equalWord, show x = y by omega]
  | succ w ih =>
    rw [pow_succ] at hx hy
    obtain ⟨he,hc⟩ := ih (x := x/2) (y := y/2) (by omega) (by omega)
    simp only [equalWord, he, hc]
    constructor
    · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq]
      omega
    · omega

def equalSite (x y : Site L) : Bool × ℕ :=
  let a := equalWord L x.1.val y.1.val
  let b := equalWord L x.2.val y.2.val
  (a.1 && b.1, a.2 + b.2 + 1)

theorem equalSite_spec (x y : Site L) :
    (equalSite x y).1 = decide (x = y) ∧ (equalSite x y).2 = 16*L+3 := by
  have h (i : Fin L) : i.val < 2^L := i.isLt.trans Nat.lt_two_pow_self
  obtain ⟨ha,hu⟩ := equalWord_spec (h x.1) (h y.1)
  obtain ⟨hb,hv⟩ := equalWord_spec (h x.2) (h y.2)
  simp only [equalSite, ha, hb, hu, hv]
  constructor
  · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  · omega

/-- Compare both endpoints on every remaining edge. The cost includes
three Boolean operations per step in addition to the comparisons. -/
def untouched (v : Site L) : List (Site L × Site L) → Bool × ℕ
  | [] => (true, 1)
  | e :: es =>
    let left := equalSite e.1 v
    let right := equalSite e.2 v
    let rest := untouched v es
    (!(left.1 || right.1) && rest.1, left.2 + right.2 + rest.2 + 3)

theorem untouched_spec (v : Site L) (es : List (Site L × Site L)) :
    ((untouched v es).1 = true ↔ ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) ∧
      (untouched v es).2 = (32*L+9)*es.length+1 := by
  induction es with
  | nil => simp [untouched]
  | cons e es ih =>
    obtain ⟨hx,ht⟩ := equalSite_spec e.1 v
    obtain ⟨hy,hu⟩ := equalSite_spec e.2 v
    constructor
    · simp [untouched, hx, hy, ih.1]
    · simp only [untouched, List.length_cons, ht, hu, ih.2]
      ring

theorem untouched_iff_last {es : List (Site L × Site L)} {v : Site L}
    (hv : (touchingIndices es v).Nonempty) {k : Fin es.length}
    (hk : (es.get k).1 = v ∨ (es.get k).2 = v) :
    (untouched v (es.drop (k.val+1))).1 = true ↔ lastGate es v hv = k := by
  rw [(untouched_spec _ _).1]
  constructor
  · intro h
    apply le_antisymm _ (le_max' (touchingIndices es v) k (mem_filter.mpr ⟨mem_univ _, hk⟩))
    by_contra! hlt
    let t := lastGate es v hv
    have ht : k.val < t.val := hlt
    have hmem : es.get t ∈ es.drop (k.val+1) := by
      rw [List.mem_drop_iff_getElem]
      refine ⟨t.val - (k.val+1), by omega, ?_⟩
      rw [List.get_eq_getElem]
      congr 1
      omega
    exact (lastGate_touches es v hv).elim (h _ hmem).1 (h _ hmem).2
  · intro he e hm
    obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp hm
    let t : Fin es.length := ⟨k.val+1+j, by omega⟩
    have hgt : lastGate es v hv < t := by
      rw [he, Fin.lt_def]
      dsimp only [t]
      omega
    obtain ⟨h₁,h₂⟩ := lastGate_is_last es v hv hgt
    exact ⟨Ne.symm h₁,Ne.symm h₂⟩

/-- Two last-touching flags for each occurrence. The suffix layout can be
unrolled once for all input values on the same circuit grid. -/
def flags (es : List (Site L × Site L)) (k : Fin es.length) : (Bool × Bool) × ℕ :=
  let suffix := es.drop (k.val+1)
  let u := untouched (es.get k).1 suffix
  let v := untouched (es.get k).2 suffix
  ((u.1,v.1), u.2+v.2)

theorem flags_spec (es : List (Site L × Site L))
    (htouch : ∀ v, (touchingIndices es v).Nonempty) (k : Fin es.length) :
    (flags es k).1 =
      (decide (lastGate es (es.get k).1 (htouch _) = k),
       decide (lastGate es (es.get k).2 (htouch _) = k)) := by
  apply Prod.ext <;> rw [Bool.eq_iff_iff, decide_eq_true_eq]
  · exact untouched_iff_last (htouch _) (Or.inl rfl)
  · exact untouched_iff_last (htouch _) (Or.inr rfl)

theorem flags_cost (es : List (Site L × Site L)) (k : Fin es.length) :
    (flags es k).2 = 2*((32*L+9)*(es.length-(k.val+1))+1) := by
  rw [flags]
  dsimp only
  rw [(untouched_spec _ _).2, (untouched_spec _ _).2, List.length_drop]
  ring

theorem flags_total (es : List (Site L × Site L)) :
    (∑ k, (flags es k).2) ≤ es.length * (2*((32*L+9)*es.length+1)) := by
  refine (sum_le_sum (fun k _ => show (flags es k).2 ≤ 2*((32*L+9)*es.length+1) from ?_)).trans_eq ?_
  · rw [flags_cost]
    gcongr
    exact Nat.sub_le _ _
  · simp

end Paper.RotationTable
