import Paper.EmpiricalRoutingPorts

/-!
# SM S10. Exact port dimension of an arbitrary cut of the common subcircuit

The matching labels are read directly from the chronological gate list.
The count includes the original layer number even at cuts carrying the
same physical edge in multiple layers. Each selected port represents the
two binary indices and their conjugates.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ReviewIterate
open Paper.Strip (Layer)
noncomputable section

variable {L p c d : ℕ} {l : Layer L} {s : Span} {C : Finset (Site L)}

def shape (L : ℕ) : ℕ → List (Site L × Site L)
  | 0 => horizMatching L 0
  | 1 => horizMatching L 1
  | 2 => vertMatching L 0
  | _ => vertMatching L 1

theorem shape_standard (t : ℕ) : shape L (t%4) = matchingEdges L (standard t) := rfl

def advanceRows (L : ℕ) (s : Span) : ℕ → Span
  | 0 => s
  | 1 => s
  | 2 => expand L 0 s
  | _ => expand L 1 s

theorem Full.advance (h : Full C s) (hl : outline l = shape L p) :
    Full (grow C l) (advanceRows L s p) := by
  match p with
  | 0 => exact h.horizontal (p := 0) hl
  | 1 => exact h.horizontal (p := 1) hl
  | 2 => exact h.vertical (by decide : 0 < 2) hl
  | _+3 => exact h.vertical (by decide : 1 < 2) hl

theorem Full.charge (h : Full C s) (hc : c+1 < L) (hl : outline l = shape L p) :
    (hits c (kept C l)).card = if c%2 = p then s.size else 0 := by
  match p with
  | 0 => exact ports_horizontal hc h hl
  | 1 => exact ports_horizontal hc h hl
  | 2 =>
    rw [if_neg (by omega : c%2 ≠ 2),ports_vertical (p := 0) hl,card_empty]
  | a+3 =>
    rw [if_neg (by omega : c%2 ≠ a+3),ports_vertical (p := 1) hl,card_empty]

def total (L c : ℕ) : Span → List ℕ → ℕ
  | _,[] => 0
  | s,p::ps => (if c%2 = p then s.size else 0) + total L c (advanceRows L s p) ps

theorem sum_tight (hc : c+1 < L) (ls : List (Layer L)) (ps : List ℕ)
    (h : Full C s) (hl : ls.map outline = ps.map (shape L)) :
    portSum c (tight C ls) = total L c s ps := by
  induction ls generalizing C s ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons => contradiction
  | cons l ls ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj hl
      rw [tight,portSum,List.map_cons,List.sum_cons,h.charge hc h₁,total]
      exact congrArg (_ + ·) (ih ps (h.advance h₁) h₂)

theorem total_pair (ps : List ℕ) :
    total L c s (1::0::ps) = s.size + total L c s ps := by
  have hp : c%2 = 0 ∨ c%2 = 1 := by omega
  rcases hp with h|h <;> simp [total,advanceRows,h]

theorem total_blocks (L c : ℕ) (s : Span) (vs : List Bool) :
    total L c s (vs.flatMap block) = sumRows L s vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,sumRows]
    cases v
    · exact (total_pair _).trans (congrArg (_ + ·) (ih s))
    · change total L c s (3::2::1::0::vs.flatMap block) = _
      rw [total,total,if_neg (by omega : c%2 ≠ 3),if_neg (by omega : c%2 ≠ 2),
        zero_add,zero_add,total_pair,ih]
      rfl

theorem common_outlines (U : Gates standard L d) :
    (layers standard L d U).reverse.map outline =
      ((List.range d).map (fun i => i%4)).reverse.map (shape L) := by
  rw [List.map_reverse,List.map_reverse,List.map_map]
  exact congrArg List.reverse (layers_spec standard L d U).1

theorem slots_eq (hl : 2 ≤ L) (hc : c+1 < L) (s : Setting)
    (U : Gates standard L (depth s)) (r : Fin L) :
    4 * (Ports.slots (common U (window s) r) c).card = count L r.val s := by
  have hm := common_outlines U
  rw [← schedule_spec] at hm
  rw [slots_card,common_layers,circuit,portSum,List.map_reverse,List.sum_reverse,
    ← width_count hl r.isLt,width_eq hl r.isLt]
  change 4 * portSum c _ = _
  rw [sum_tight hc _ _ (target_full (window s) r) hm]
  exact congrArg (4 * ·) (total_blocks L c _ (schedule s))

theorem slots_bound (hl : 2 ≤ L) (hc : c+1 < L) (s : Setting)
    (U : Gates standard L (depth s)) (r : Fin L) :
    4 * (Ports.slots (common U (window s) r) c).card ≤ count L r.val s :=
  (slots_eq hl hc s U r).le

end
end Paper.Empirical.Cuts.Routing
