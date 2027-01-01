import Paper.ShellCutOrder

/-!
# Physical supports, untouched sites and the shared output witness
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.LocalGeometry
open Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L d ℓ r : ℕ}

namespace Family
variable (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)

def J (i : Fin r) : Labels := idle σ L d (F.V i) (F.I i) (F.A i)

theorem touched_iff (x : Site L) (i : Fin r) (hx : siteToPoint x ∈ (F.V i).sites) :
    x ∈ (F.cut σ hw).touched ↔ ∃ g ∈ backward σ L d (F.V i) (F.I i),
      siteToPoint x = g.1 ∨ siteToPoint x = g.2 := by
  constructor
  · intro ht
    obtain ⟨_,k,hk,hxk⟩ := mem_filter.mp ht
    obtain ⟨j,hj⟩ := (mem_filter.mp hk).2
    have hij := F.unique hx (active_subset _ _ _ (hj.occurrence hxk))
    subst j
    obtain ⟨ht',hmatch⟩ := layerOf_spec σ L d k
    refine ⟨_,mem_backward.mpr ⟨_,ht',_,hmatch,hj,rfl⟩,?_⟩
    exact hxk.imp (congrArg siteToPoint) (congrArg siteToPoint)
  · rintro ⟨g,hg,hxg⟩
    obtain ⟨t,ht,e,he,hke,rfl⟩ := mem_backward.mp hg
    obtain ⟨k,hkt,hkeq⟩ := index_exists ht he
    have hk : k ∈ (F.cut σ hw).retained :=
      mem_filter.mpr ⟨mem_univ _,i,by rw [hkt,hkeq]; exact hke⟩
    have hxk : incident σ L d k x := by
      unfold incident
      rw [hkeq]
      exact hxg.imp (fun h => siteToPoint_injective L h) (fun h => siteToPoint_injective L h)
    exact mem_filter.mpr ⟨(F.cut σ hw).inside k hk _ hxk,k,hk,hxk⟩

theorem idle_iff (x : Site L) (i : Fin r) (hx : siteToPoint x ∈ F.A i) :
    siteToPoint x ∈ F.J σ i ↔ x ∉ (F.cut σ hw).touched := by
  rw [F.touched_iff σ hw x i (F.hA i hx)]
  simp only [J,idle,mem_filter,hx,true_and,not_exists,not_and,not_or, ne_eq]

theorem imagePart_sub (i : Fin r) :
    imagePart (F.tag σ hw) (F.cut σ hw).point univ i ⊆ (F.V i).sites := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact (F.tag_eq σ hw x i).mp (mem_filter.mp hx).2

theorem imagePart_eq (i : Fin r) :
    imagePart (F.tag σ hw) (F.cut σ hw).point (F.cut σ hw).relaxedSites i = F.A i \ F.J σ i := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hx',htag⟩ := mem_filter.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx').2
    have hxa := mem_physical.mp hj
    have hij := F.unique ((F.tag_eq σ hw x i).mp htag) (F.hA j hxa)
    subst j
    exact mem_sdiff.mpr ⟨hxa,fun h => (F.idle_iff σ hw x.1 i hxa).mp h x.2⟩
  · intro hp
    obtain ⟨ha,hj⟩ := mem_sdiff.mp hp
    obtain ⟨x,rfl⟩ := from_grid (F.hV i (F.hA i ha))
    have ht : x ∈ (F.cut σ hw).touched := by
      by_contra h
      exact hj ((F.idle_iff σ hw x i ha).mpr h)
    exact mem_image.mpr ⟨⟨x,ht⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,mem_physical.mpr ha⟩⟩,
        (F.tag_eq σ hw _ i).mpr (F.hA i ha)⟩,rfl⟩

variable (M : Finset (Site L))

theorem count : (Fintype.card ((F.cut σ hw).Pattern M) : ℝ) ≤
    ∏ i, (2 : ℝ) ^ (F.J σ i).card := by
  let B := {x : Site L // x ∈ (F.cut σ hw).allowed ∩ M ∧ x ∉ (F.cut σ hw).touched}
  let p : B → Point := fun x => siteToPoint x.1
  have hinj : Function.Injective p := fun _ _ h => Subtype.ext (siteToPoint_injective L h)
  have hsub : univ.image p ⊆ univ.biUnion (F.J σ) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp (mem_inter.mp x.2.1).1
    exact mem_biUnion.mpr ⟨i,mem_univ _,(F.idle_iff σ hw x.1 i (mem_physical.mp hx)).mpr x.2.2⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  rw [card_image_of_injective _ hinj,card_univ] at hcard
  change (Fintype.card (Finset B) : ℝ) ≤ _
  rw [Fintype.card_finset,prod_pow_eq_pow_sum]
  exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) hcard

variable (allow : Fin r → Labels → Prop)

/-- The projection tests only the restriction to each recorded box. -/
def Accept {T : Finset (Site L)} (S : Finset ↥T) : Prop :=
  ∀ i, allow i ((S.image (fun x => siteToPoint x.1)) ∩ (F.V i).sites)

theorem witness (a : (F.cut σ hw).Pattern M) :
    Witness (F.tag σ hw) (F.cut σ hw).point (F.J σ) allow ((F.cut σ hw).family M (F.Accept allow) a) := by
  intro S hS i
  let T := (F.cut σ hw).combine M S a
  have hT : F.Accept allow T := (mem_filter.mp hS).2
  refine ⟨_,hT i,?_⟩
  intro p hp
  obtain ⟨hpX,hpJ⟩ := mem_sdiff.mp hp
  obtain ⟨hpT,hpV⟩ := mem_inter.mp hpX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hpT
  rcases (mem_filter.mp hx).2 with ⟨v,hv,hvx⟩|⟨w,hw',hwx⟩
  · have heq : (F.cut σ hw).point v = siteToPoint x.1 := congrArg siteToPoint hvx
    exact ⟨v,hv,(F.tag_eq σ hw v i).mpr (heq.symm ▸ hpV),heq⟩
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_inter.mp x.2).1
    have hxA := mem_physical.mp hj
    have hij := F.unique hpV (F.hA j hxA)
    subst j
    exfalso
    exact hpJ ((F.idle_iff σ hw x.1 i hxA).mpr (hwx ▸ w.2.2))

theorem support_subset (hs : ∀ i X, allow i X → X ⊆ F.A i) {S : Finset ↥M}
    (h : F.Accept allow S) : S.image Subtype.val ⊆ (M \ F.regions) ∪ (F.outputs ∩ M) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  by_cases hr : v.1 ∈ F.regions
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    have ha := hs i _ (h i) (mem_inter.mpr
      ⟨mem_image_of_mem (fun x : ↥M => siteToPoint x.1) hv,mem_physical.mp hi⟩)
    exact mem_union_right _ <| mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_physical.mpr ha⟩,v.2⟩
  · exact mem_union_left _ <| mem_sdiff.mpr ⟨v.2,hr⟩

def restrict (S : Finset ↥M) : Finset ↥(F.outputs ∩ M) :=
  univ.filter fun x => ⟨x.1,(mem_inter.mp x.2).2⟩ ∈ S

theorem restrict_image (S : Finset ↥M)
    (h : S.image Subtype.val ⊆ (M \ F.regions) ∪ (F.outputs ∩ M)) (i : Fin r) :
    ((F.restrict M S).image fun x => siteToPoint x.1) ∩ (F.V i).sites =
    (S.image fun x => siteToPoint x.1) ∩ (F.V i).sites := by
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpV⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact ⟨mem_image.mpr ⟨_,(mem_filter.mp hv).2,rfl⟩,hpV⟩
  · rintro ⟨hp,hpV⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    have hr : v.1 ∈ F.regions :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_physical.mpr hpV⟩
    have ha := (mem_union.mp (h (mem_image_of_mem Subtype.val hv))).resolve_left
      fun h' => (mem_sdiff.mp h').2 hr
    exact ⟨mem_image.mpr ⟨⟨v.1,ha⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩,hpV⟩

theorem selector_eq (hs : ∀ i X, allow i X → X ⊆ F.A i) :
    (F.cut σ hw).selector M (F.Accept allow) =
      fun S => if F.Accept allow S then 1 else 0 := by
  funext S
  have he : (S.image Subtype.val ⊆ (M \ F.regions) ∪ (F.outputs ∩ M) ∧
      F.Accept allow (F.restrict M S)) ↔ F.Accept allow S := by
    constructor
    · intro hh i
      rw [← F.restrict_image M S hh.1 i]
      exact hh.2 i
    · intro h
      have hsub := F.support_subset M allow hs h
      refine ⟨hsub, fun i => ?_⟩
      rw [F.restrict_image M S hsub i]
      exact h i
  unfold Cut.selector
  exact if_congr he rfl rfl

theorem active_mass (h : Nonempty (F.cut σ hw).Wire) (i : Fin r) :
    (∑ H ∈ pieces d (F.tag σ hw) (F.cut σ hw).point (F.J σ) allow i,
      localWeight (F.tag σ hw) (F.cut σ hw).relaxedSites ((F.cut σ hw).edge h) (F.cut σ hw).activeList.length i H) ≤
      mass d (F.V i).sites (F.A i) (F.J σ i) (backward σ L d (F.V i) (F.I i)) (allow i) :=
  local_mass_bound _ _ (F.cut σ hw).point_injective _ _ _ (F.edge_inside σ hw h) _ _ _ _ _ _
    (F.imagePart_sub σ hw i) (F.imagePart_eq σ hw i)
    (F.localList_eq σ hw h i)

theorem no_wire_nil (he : ¬ Nonempty (F.cut σ hw).Wire) (i : Fin r) :
    backward σ L d (F.V i) (F.I i) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g hg
  obtain ⟨x,hx⟩ := from_grid (F.hV i (backward_inside hg).1)
  have hi : siteToPoint x ∈ (F.V i).sites := hx.symm ▸ (backward_inside hg).1
  exact he ⟨⟨x,(F.touched_iff σ hw x i hi).mpr ⟨g,hg,Or.inl hx⟩⟩⟩

theorem no_wire_mass (he : ¬ Nonempty (F.cut σ hw).Wire) (i : Fin r)
    (hs : ∀ i X, allow i X → X ⊆ F.A i) (h : ∃ X, allow i X) :
    1 ≤ mass d (F.V i).sites (F.A i) (F.J σ i) (backward σ L d (F.V i) (F.I i)) (allow i) := by
  have hnil := F.no_wire_nil σ hw he i
  have hJ : F.J σ i = F.A i := by simp [J,idle,hnil]
  have hgood : Good d (F.A i) (allow i) ∅ := by
    obtain ⟨X,hX⟩ := h
    exact ⟨X,hX,fun x hx => ((mem_sdiff.mp hx).2 (hs i X hX (mem_sdiff.mp hx).1)).elim⟩
  rw [hJ,hnil,mass,sdiff_self]
  have hw₀ : Paper.SwapScheduleConcrete.seedPts (F.V i).sites ∅ ∅ = 1 := by
    simp [Paper.SwapScheduleConcrete.seedPts]
  exact hw₀.ge.trans (single_le_sum (fun H _ =>
    Paper.SwapScheduleConcrete.seedPts_nonneg (F.V i).sites ∅ H)
    (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hgood⟩))

end Family

end
end Paper.ShellCut
