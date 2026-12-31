import Paper.Seeded.ColumnPackBase

/-!
# Padded enumeration of a window query by physical columns

For an arbitrary function of all gate labels, 'sum_packed' proves an exact
change of summation variables. Each history occurs once, including the one
empty history of a list with no gates. 'query_fits' gives a uniform bound
on the number of slots needed in each column of a physical query.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnPack
open Finset Paper.Seeded.Circuit Paper.Seeded.IntegerQuery Paper.Seeded.Sampler Paper.Seeded.FinitePrecision
open Paper.Seeded.GatePrecision Paper.Seeded.Strip Paper.Seeded.LightCone Paper.Seeded.CircuitDisintegration

variable {L H d : ℕ} {gs : List (WordGate L)}

section Enumeration

variable {β : Type} [Inhabited β]

/-- Used in the proof of bijectivity only. The contraction evaluates 'decode'
and 'padCheck' on column assignments and never encodes a global history. -/
private noncomputable def encodeLabels (h : Fits gs H) (a : Fin gs.length → β)
    (c : Fin L) (t : Fin H) : β :=
  Function.extend (address h) a (fun _ => default) (c, t)

private theorem decode_encode (h : Fits gs H) (a : Fin gs.length → β) :
    decode h (encodeLabels h a) = a := by
  funext j
  exact (address_injective h).extend_apply a (fun _ => default) j

variable [DecidableEq β]

private theorem encode_ok (h : Fits gs H) (a : Fin gs.length → β) (c : Fin L) :
    padCheck h c (encodeLabels h a c) = 1 := by
  refine if_pos ?_
  intro t ht
  exact Function.extend_apply' a (fun _ => default) (c, t) ht

private theorem encode_decode (h : Fits gs H) (a : Fin L → Fin H → β)
    (ha : ∀ c, padCheck h c (a c) = 1) :
    encodeLabels h (decode h a) = a := by
  funext c t
  by_cases hx : ∃ j, address h j = (c, t)
  · obtain ⟨j, hj⟩ := hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    exact congrFun (decode_encode h (decode h a)) j
  · have hc := ha c
    unfold padCheck at hc
    split at hc
    · rename_i hp
      exact (Function.extend_apply' (decode h a) (fun _ => default) (c, t) hx).trans
        (hp t hx).symm
    · exact False.elim (zero_ne_one hc)

/-- Zero weight for noncanonical padding removes the multiplicity that
would otherwise be introduced by allocating the same width to every column. -/
theorem sum_packed [Fintype β] (h : Fits gs H) (f : (Fin gs.length → β) → GaussianInt) :
    ∑ x, f x = ∑ a : Fin L → Fin H → β, (∏ c, padCheck h c (a c)) * f (decode h a) := by
  let good := univ.filter fun a : Fin L → Fin H → β => ∀ c, padCheck h c (a c) = 1
  calc
    _ = ∑ a ∈ good, (∏ c, padCheck h c (a c)) * f (decode h a) := by
      refine sum_bij' (fun x _ => encodeLabels h x) (fun a _ => decode h a)
        (fun x _ => mem_filter.mpr ⟨mem_univ _, encode_ok h x⟩) (fun _ _ => mem_univ _)
        (fun x _ => decode_encode h x) (fun a ha => encode_decode h a (mem_filter.mp ha).2) ?_
      intro x _
      simp only [decode_encode, encode_ok, prod_const_one, one_mul]
    _ = _ := by
      apply sum_subset (subset_univ good)
      intro a ha hn
      have hv : ¬ ∀ c, padCheck h c (a c) = 1 := fun h' => hn (mem_filter.mpr ⟨ha, h'⟩)
      obtain ⟨c, hc⟩ := not_forall.mp hv
      rw [prod_eq_zero (mem_univ c) ((padCheck_cases h c (a c)).resolve_right hc), zero_mul]

end Enumeration

section Geometry

def endpoints (gs : List (WordGate L)) : List (Site L × Site L) :=
  gs.map fun g => (g.1, g.2.1)

theorem query_endpoints (U : Gates L d) (m : ℕ) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    endpoints (query U m (retainedWindow T w i) i) = wires (queryCone L d U T w i) := by
  rw [query, endpoints, List.map_map]
  rfl

theorem query_length (U : Gates L d) (m : ℕ) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (query U m (retainedWindow T w i) i).length ≤ d * (L*L) := by
  have he := (query_sublist U T w i).length_le.trans (gate_count L d)
  rw [← query_endpoints U m T w i, endpoints, List.length_map] at he
  exact he

theorem width_eq (gs : List (WordGate L)) (c : Fin L) :
    (univ.filter fun j => key gs j = c).card =
      ((endpoints gs).filter fun e => decide (e.1.2 = c)).length := by
  let p (g : WordGate L) := decide (g.1.2 = c)
  have h : ((List.finRange gs.length).filter (p ∘ gs.get)).length =
      (gs.filter p).length := by
    rw [← List.length_map (as := (List.finRange gs.length).filter (p ∘ gs.get)) gs.get,
        ← List.filter_map, List.finRange_map_get]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _) ,
      List.toFinset_filter, List.toFinset_finRange] at h
  simp only [Function.comp_apply, p, decide_eq_true_eq] at h
  rw [endpoints, List.filter_map, List.length_map]
  exact h

/-- An occurrence in a matching is determined by its starting row and column. -/
private theorem matching_width (r : Fin 4) (c : Fin L) (rows : Finset ℕ) :
    ((matchingEdges L r).filter
      (fun e => decide (e.1.2 = c) && decide (e.1.1.val ∈ rows))).length ≤ rows.card := by
  let p (e : Site L × Site L) := decide (e.1.2 = c) && decide (e.1.1.val ∈ rows)
  rw [← List.toFinset_card_of_nodup ((matchingEdges_nodup L r).filter p)]
  have hm (e : Site L × Site L) (he : e ∈ ((matchingEdges L r).filter p).toFinset) :
      e ∈ matchingEdges L r ∧ e.1.2 = c ∧ e.1.1.val ∈ rows := by
    simpa only [List.mem_toFinset, List.mem_filter, p, Bool.and_eq_true, decide_eq_true_eq] using he
  apply card_le_card_of_injOn (fun e => e.1.1.val) (fun e he => (hm e he).2.2)
  intro a ha b hb he
  obtain ⟨hma, hca, _⟩ := hm a ha
  obtain ⟨hmb, hcb, _⟩ := hm b hb
  by_contra hne
  exact (matchingEdges_disjoint hma hmb hne).1 (Prod.ext (Fin.ext he) (hca.trans hcb.symm))

private theorem grid_width (d : ℕ) (c : Fin L) (rows : Finset ℕ) :
    ((circuitEdges L d).filter
      (fun e => decide (e.1.2 = c) && decide (e.1.1.val ∈ rows))).length ≤ d * rows.card := by
  unfold circuitEdges
  rw [List.filter_flatMap]
  suffices ∀ ts : List ℕ, (ts.flatMap fun t =>
      (matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).filter
        (fun e => decide (e.1.2 = c) && decide (e.1.1.val ∈ rows))).length ≤ ts.length * rows.card by
    simpa only [List.length_range] using this (List.range d)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (matching_width _ _ _)

/-- Count all gates starting in a column, including its vertical gates.
Repeated edges in different layers contribute separately. -/
theorem query_width (U : Gates L d) (m : ℕ) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) (c : Fin L) :
    (univ.filter fun j => key (query U m (retainedWindow T w i) i) j = c).card ≤
      d * (w + 2*d + 1) := by
  rw [width_eq, query_endpoints]
  let rows := (ball (insert i (windowOf w i)) d).image fun x => x.1.val
  have hr : rows.card ≤ w + 2*d + 1 :=
    (Paper.Seeded.MainTheorems.backward_cone_strip_height (w := w) (d := d) i).2
  have ha : (wires (queryCone L d U T w i)).filter (fun e => decide (e.1.1.val ∈ rows)) =
      wires (queryCone L d U T w i) := by
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true (mem_image_of_mem _ (query_inside U T w i e he).1)
  have hsub := (query_sublist U T w i).filter (fun e => decide (e.1.1.val ∈ rows))
  rw [ha] at hsub
  have h := (hsub.filter (fun e => decide (e.1.2 = c))).length_le
  rw [List.filter_filter] at h
  exact h.trans ((grid_width d c rows).trans (Nat.mul_le_mul_left d hr))

private theorem circuit_forward {e : Site L × Site L} (he : e ∈ circuitEdges L d) :
    e.2.2.val = e.1.2.val ∨ e.2.2.val = e.1.2.val + 1 := by
  obtain ⟨t, _, hm⟩ := List.mem_flatMap.mp he
  generalize (⟨t % 4, Nat.mod_lt t (by decide)⟩ : Fin 4) = r at hm
  fin_cases r <;> simp [matchingEdges, mem_horizMatching, mem_vertMatching] at hm <;> omega

theorem query_fits (U : Gates L d) (m : ℕ) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Fits (query U m (retainedWindow T w i) i) (d * (w + 2*d + 1)) := by
  let gs := query U m (retainedWindow T w i) i
  have hm (j : Fin gs.length) : ((gs.get j).1, (gs.get j).2.1) ∈ circuitEdges L d := by
    apply (query_sublist U T w i).subset
    rw [← query_endpoints U m T w i]
    exact List.mem_map.mpr ⟨gs.get j, List.get_mem _ _, rfl⟩
  exact ⟨fun j => (circuitEdges_proper (hm j)).1, fun j => circuit_forward (hm j),
    query_width U m T w i⟩

end Geometry
end Paper.Seeded.ColumnPack
