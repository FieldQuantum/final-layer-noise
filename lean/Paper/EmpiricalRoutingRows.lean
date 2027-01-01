import Paper.EmpiricalRoutingCommon

/-!
# SM S10. Complete rows in the common physical cone

The last query selects every site in the measured rows. Each horizontal
matching preserves this shape. Each vertical matching expands the row
interval exactly by one step at the ends with the appropriate parity.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ReviewIterate
open Paper.Strip (Layer)
noncomputable section

variable {L p : ℕ} {l : Layer L} {s : Span} {C : Finset (Site L)}

structure Full (C : Finset (Site L)) (s : Span) : Prop where
  valid : s.lo ≤ s.hi
  upper : s.hi < L
  rows : ∀ i, i ∈ C ↔ s.has i.1.val

theorem target_full (w : ℕ) (r : Fin L) :
    Full (target w r) ⟨r.val-w,r.val⟩ := by
  refine ⟨Nat.sub_le _ _,r.isLt,?_⟩
  rintro ⟨i,j⟩
  simp only [target,mem_insert,Sampler.retainedWindow,mem_inter,mem_univ,true_and,
    Sampler.windowOf,mem_filter,Row.past_iff,Prod.mk.injEq,ReviewIterate.Row.last,
    Fin.ext_iff,Fin.lt_def,Span.has]
  omega

def outline (l : Layer L) := l.map (fun g => (g.1,g.2.1))

theorem grow_at {i : Site L} :
    i ∈ grow C l ↔ i ∈ C ∨ ∃ j ∈ C, (i,j) ∈ outline l ∨ (j,i) ∈ outline l := by
  simp only [grow_iff,outline,List.mem_map,kept_iff,Prod.mk.injEq]
  constructor
  · rintro ((h|⟨g,⟨hg,h₁|h₂⟩,rfl⟩)|⟨g,⟨hg,h₁|h₂⟩,rfl⟩)
    · exact Or.inl h
    · exact Or.inl h₁
    · exact Or.inr ⟨_,h₂,Or.inl ⟨g,hg,rfl,rfl⟩⟩
    · exact Or.inr ⟨_,h₁,Or.inr ⟨g,hg,rfl,rfl⟩⟩
    · exact Or.inl h₂
  · rintro (h|⟨j,hj,⟨g,hg,rfl,rfl⟩|⟨g,hg,rfl,rfl⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨g,⟨hg,Or.inr hj⟩,rfl⟩)
    · exact Or.inr ⟨g,⟨hg,Or.inl hj⟩,rfl⟩

theorem Full.horizontal (h : Full C s) (hl : outline l = horizMatching L p) :
    Full (grow C l) s := by
  refine ⟨h.valid,h.upper,fun i => ?_⟩
  rw [grow_at, h.rows]
  refine or_iff_left_of_imp ?_
  rintro ⟨j,hj,hg⟩
  rw [h.rows] at hj
  rw [hl,mem_horizMatching,mem_horizMatching] at hg
  rcases hg with h|h
  · exact h.1.symm ▸ hj
  · exact h.1 ▸ hj

theorem Full.vertical (h : Full C s) (hp : p < 2) (hl : outline l = vertMatching L p) :
    Full (grow C l) (expand L p s) := by
  have hs := h.valid
  have hu := h.upper
  constructor
  · simp only [expand]
    split_ifs <;> omega
  · simp only [expand]
    split_ifs <;> omega
  intro i
  rw [grow_at,h.rows,expand_spec hp hs hu]
  apply or_congr_right
  constructor
  · rintro ⟨j,hj,hg⟩
    rw [hl,mem_vertMatching,mem_vertMatching] at hg
    refine ⟨j.1.val,⟨i.1.isLt,j.1.isLt,?_⟩,(h.rows j).mp hj⟩
    rcases hg with h|h
    · exact Or.inl ⟨h.2.2,h.2.1⟩
    · exact Or.inr ⟨h.2.2,h.2.1⟩
  · rintro ⟨a,⟨_,ha,hg⟩,hs⟩
    refine ⟨(⟨a,ha⟩,i.2),(h.rows _).mpr hs,?_⟩
    rw [hl,mem_vertMatching,mem_vertMatching]
    rcases hg with h|h
    · exact Or.inl ⟨rfl,h.2,h.1⟩
    · exact Or.inr ⟨rfl,h.2,h.1⟩

end
end Paper.Empirical.Cuts.Routing
