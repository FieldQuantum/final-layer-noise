import Paper.EmpiricalRoutingRows

/-!
# SM S10. Active ports of each physical matching

A horizontal gate meeting the cut contributes a single port. A vertical
gate contributes none. Counts add over layers, retaining repeated edges
in different layers as distinct ports.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ReviewIterate
open Paper.Strip (Layer)
open Paper.TensorChain.Exact (Physical)
open scoped Classical
noncomputable section

variable {L p c d : ℕ} {l : Layer L} {s : Span} {C : Finset (Site L)}

def hits (c : ℕ) (l : Layer L) : Finset (Fin L) :=
  univ.filter fun r => ∃ g ∈ l,
    (g.1.2.val = c ∧ g.2.1.2.val = c+1 ∧ g.2.1.1 = r) ∨
    (g.2.1.2.val = c ∧ g.1.2.val = c+1 ∧ g.1.1 = r)

def portSum (c : ℕ) (ls : List (Layer L)) : ℕ :=
  (ls.map fun l => (hits c l).card).sum

theorem slots_card (ls : Physical L d) (c : ℕ) :
    (Ports.slots ls c).card = portSum c (List.ofFn ls) := by
  simp only [portSum,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Ports.slots,hits,
    card_filter,Fintype.sum_prod_type]

theorem ports_vertical (hl : outline l = vertMatching L p) :
    hits c (kept C l) = ∅ := by
  ext i
  simp only [hits,mem_filter,mem_univ,true_and,Finset.not_mem_empty,iff_false]
  rintro ⟨g,hg,ha⟩
  have h : (g.1,g.2.1) ∈ outline l := List.mem_map_of_mem ((kept_iff _ _ _).mp hg).1
  rw [hl,mem_vertMatching] at h
  have hcol : g.1.2 = g.2.1.2 := h.1
  rcases ha with h|h <;> omega

theorem hit_horizontal (hc : c+1 < L) (hC : Full C s)
    (hl : outline l = horizMatching L p) (r : Fin L) :
    r ∈ hits c (kept C l) ↔ c % 2 = p ∧ s.has r.val := by
  simp only [hits,mem_filter,mem_univ,true_and,kept_iff]
  constructor
  · rintro ⟨g,⟨hg,h⟩,ha⟩
    have hm : (g.1,g.2.1) ∈ outline l := List.mem_map_of_mem hg
    rw [hl,mem_horizMatching] at hm
    have hr : g.1.1 = g.2.1.1 := hm.1
    have he : g.1.2.val+1 = g.2.1.2.val := hm.2.2
    have hp : g.1.2.val%2 = p := hm.2.1
    rcases ha with ⟨hcol,_,rfl⟩|h'
    · rw [hcol] at hp
      rw [hC.rows,hC.rows,hr] at h
      exact ⟨hp,h.elim id id⟩
    · omega
  · rintro ⟨hp,hr⟩
    let a : Site L := (r,⟨c,by omega⟩)
    let b : Site L := (r,⟨c+1,hc⟩)
    have hg : (a,b) ∈ outline l := by
      rw [hl,mem_horizMatching]
      exact ⟨rfl,hp,rfl⟩
    obtain ⟨g,hg,h⟩ := List.mem_map.mp hg
    have h₁ : g.1 = a := (Prod.mk.inj h).1
    have h₂ : g.2.1 = b := (Prod.mk.inj h).2
    exact ⟨g,⟨hg,Or.inl ((hC.rows _).mpr (by rw [h₁]; exact hr))⟩,Or.inl (by
      rw [h₁,h₂]
      exact ⟨rfl,rfl,rfl⟩)⟩

theorem ports_horizontal (hc : c+1 < L) (hC : Full C s)
    (hl : outline l = horizMatching L p) :
    (hits c (kept C l)).card = if c%2 = p then s.size else 0 := by
  by_cases hp : c%2 = p
  · rw [if_pos hp,Span.size,← Nat.card_Icc]
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · exact fun i h => mem_Icc.mpr ((hit_horizontal hc hC hl i).mp h).2
    · exact fun _ _ _ _ h => Fin.ext h
    · intro i hi
      have h := mem_Icc.mp hi
      exact ⟨⟨i,h.2.trans_lt hC.upper⟩,(hit_horizontal hc hC hl _).mpr ⟨hp,h⟩,rfl⟩
  · have he : hits c (kept C l) = ∅ := by ext i; simp [hit_horizontal hc hC hl,hp]
    rw [he,card_empty,if_neg hp]

end
end Paper.Empirical.Cuts.Routing
