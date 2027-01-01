import Paper.RouteDualDisconnect

/-!
# SM 1364–1369. A single dual cycle gives the ordered boundary walk

Using the concrete dual incidence maps, every dual cycle separates the
two endpoints of each of its crossings. Minimality then forces the cycle
to exhaust the crossing set. Rotating at the exterior face when it occurs
gives an ordered list of crossing edges in which each successive pair
shares a bounded face.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset Edge} {x y : Point}

theorem cycle_exhausts (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) (hC : C ⊆ cut n V) (h : Simple (ends n V) C) :
    C = cut n V := by
  apply Subset.antisymm hC
  by_contra hn
  exact curve_disconnects hv hC h (cut_minimal hv hi ho ⟨hC,hn⟩)

theorem cut_cycle (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) : Simple (ends n V) (cut n V) := by
  obtain ⟨C,hC,_,_,h⟩ := simple_cycle (ends n V) (cut_nonempty hv hi ho) (all_even hv)
  exact cycle_exhausts hv hi ho hC h ▸ h

/-- A simple dual cycle can meet each face only once. In particular,
there are either zero or exactly two frame crossings. -/
theorem frame_count (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) :
    ((cut n V).filter (frame n)).card = 0 ∨ ((cut n V).filter (frame n)).card = 2 := by
  have h := (cut_cycle hv hi ho).degree_cases none
  have he : degree (ends n V) (cut n V) none = ((cut n V).filter (frame n)).card := by
    rw [degree_inc hv Subset.rfl,card_eq_sum_ones,sum_filter]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨ha,hb,hn,hs,_⟩ := cut_info hv he
    simp only [ends_exterior ha hb hn hs]
  rwa [he] at h

theorem cut_image (n : ℕ) (V : Finset Point) :
    (cut n V).image Prod.fst = rim (grid n) V := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨u,y⟩,he,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hy,hs⟩ := mem_cut.mp he
    exact rim_mem.mpr ⟨hu,y,hy,hs⟩
  · intro h
    obtain ⟨hx,y,hy,hs⟩ := rim_mem.mp h
    exact mem_image.mpr ⟨(x,y),mem_cut.mpr ⟨hx,hy,hs⟩,rfl⟩

/-- The complete dual traversal. The face list records departures,
so the final arrival at the starting face does not duplicate a list
entry. The inside endpoints need not be distinct. -/
theorem ordered_cut (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) :
    ∃ (start : Face) (l : List Edge) (s : List Face),
      Walk (ends n V) start l s start ∧ l ≠ [] ∧ l.Nodup ∧ l.toFinset = cut n V ∧
      s.Nodup ∧ none ∉ s.tail ∧ (none = start ∨ none ∉ s) ∧
      l.Chain' (fun e f => ∃ q, q ≠ none ∧ Inc (ends n V) e q ∧ Inc (ends n V) f q) ∧
      (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = rim (grid n) V := by
  obtain ⟨start,l,s,hw,hl,hn,he,hs,ht,ho'⟩ := (cut_cycle hv hi ho).rotate none
  have hchain := hw.chain_avoiding ht
  have hmem {e : Edge} (h : e ∈ l) : e ∈ cut n V := he ▸ List.mem_toFinset.mpr h
  refine ⟨start,l,s,hw,hl,hn,he,hs,ht,ho',hchain,?_,?_⟩
  · apply (List.chain'_map Prod.fst).mpr
    refine (List.Chain'.iff_mem.mp hchain).imp ?_
    rintro e f ⟨he',hf',q,hq,h₁,h₂⟩
    exact successive_touch hv (hmem he') (hmem hf') hq h₁ h₂
  · rw [← cut_image,← he]
    ext x
    simp

/-- A repeated inside vertex causes no difficulty. Propagate a label
along the ordered sequence starting with its first entry. -/
theorem chain_island {l : List Point} (hn : l ≠ []) (hc : l.Chain' touch) :
    island touch l.toFinset := by
  refine ⟨⟨l.head hn,List.mem_toFinset.mpr (List.head_mem hn)⟩,?_⟩
  intro a ha b hb f hf
  have he : ∀ u ∈ l, f (l.head hn) ↔ f u := by
    refine (List.Chain'.iff_mem.mp hc).induction (fun z => f (l.head hn) ↔ f z) _ ?_
      (fun _ => Iff.rfl)
    rintro x y ⟨hx,hy,hxy⟩ h
    exact h.trans (hf x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy)
  exact (he a (List.mem_toFinset.mp ha)).symm.trans (he b (List.mem_toFinset.mp hb))

theorem rim_connected (hv : V ⊆ grid n) (hi : island touch V)
    (ho : island side (grid n \ V)) : island touch (rim (grid n) V) := by
  obtain ⟨_,l,_,_,hl,_,_,_,_,_,_,ht,hr⟩ := ordered_cut hv hi ho
  rw [← hr]
  exact chain_island (by simpa using hl) ht

end
end Paper.RouteDual
