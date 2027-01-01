import FinalLayer.Animals

/-!
# SM S3, the rooted walk count for eight-connected sets

Insert one excursion along a fresh edge at a time. This constructs a
depth-first tour of a rooted spanning tree, with two steps per new vertex.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset FinalLayer
noncomputable section

def tours (x : Point) : ℕ → Finset (List Point)
  | 0 => {[x]}
  | n + 1 => ((patch x).erase x).biUnion fun y =>
      (tours y n).image (List.cons x)

theorem tours_card (x : Point) (n : ℕ) : (tours x n).card ≤ 8^n := by
  induction n generalizing x with
  | zero => simp [tours]
  | succ n ih =>
    have hx : x ∈ patch x := patch_mem.mpr (by unfold touch; omega)
    have hc : ((patch x).erase x).card ≤ 8 := by
      rw [card_erase_of_mem hx,patch,card_product,Nat.card_Icc,Nat.card_Icc]
      have := Nat.mul_le_mul (show x.1+1+1-(x.1-1) ≤ 3 by omega)
        (show x.2+1+1-(x.2-1) ≤ 3 by omega)
      omega
    rw [tours,pow_succ']
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 8^n)
      (fun y _ => card_image_le.trans (ih y))).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc

theorem excursion {n : ℕ} {x u v : Point} {w : List Point} (h : w ∈ tours x n)
    (hu : u ∈ w.toFinset) (hv : v ∉ w.toFinset) (ht : touch u v) :
    ∃ w' ∈ tours x (n+2), w'.toFinset = insert v w.toFinset := by
  have hne : v ≠ u := fun e => hv (e ▸ hu)
  induction n generalizing x w
  all_goals
    by_cases hx : u = x
    · subst u
      refine ⟨x :: v :: w, ?_, ?_⟩
      · rw [tours]
        refine mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hne,patch_mem.mpr ht⟩,
          mem_image.mpr ⟨v :: w, ?_, rfl⟩⟩
        rw [tours]
        exact mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨hne.symm,patch_mem.mpr (touch_symm ht)⟩,
          mem_image.mpr ⟨w,h,rfl⟩⟩
      · simp only [List.toFinset_cons]
        exact insert_eq_of_mem (mem_insert_of_mem hu)
  ·
    simp [tours] at h
    subst w
    simp [hx] at hu
  · rename_i n ih
    rw [tours] at h
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    obtain ⟨t,ht',rfl⟩ := mem_image.mp h
    simp only [List.toFinset_cons,mem_insert] at hu hv
    obtain ⟨t',ht'',heq⟩ := ih ht' (hu.resolve_left hx) (fun h => hv (Or.inr h))
    refine ⟨x :: t',?_,?_⟩
    · rw [tours]
      exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨t',ht'',rfl⟩⟩
    · simp only [List.toFinset_cons,heq]
      exact insert_comm _ _ _

/-- A nonempty proper subset of a connected set has an edge to its complement. -/
theorem grow {C A : Finset Point} {x : Point} (hi : island touch C)
    (hx : x ∈ A) (ha : A ⊆ C) (hne : A ≠ C) :
    ∃ u ∈ A, ∃ v ∈ C, v ∉ A ∧ touch u v := by
  by_contra! hn
  have hc : ConstantOnEdges touch C (fun y => y ∈ A) := by
    intro u hu v hv h
    exact ⟨fun h' => Classical.byContradiction fun hm => hn u h' v hv hm h,
      fun h' => Classical.byContradiction fun hm => hn v h' u hu hm (touch_symm h)⟩
  exact hne (Subset.antisymm ha fun v hv => (hi.2 x (ha hx) v hv _ hc).mp hx)

/-- The visited set is recoverable from the tour alone. -/
theorem tour {C : Finset Point} {x : Point} (hi : island touch C) (hx : x ∈ C) :
    ∃ w ∈ tours x (2*(C.card-1)), w.toFinset = C := by
  classical
  let Ok := fun A : Finset Point => x ∈ A ∧
    ∃ w ∈ tours x (2*(A.card-1)), w.toFinset = A
  let H := C.powerset.filter Ok
  have hx' : {x} ∈ H := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      mem_singleton_self _,[x],by simp [tours],by simp⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image H card ⟨_,hx'⟩
  have ha := mem_powerset.mp (mem_filter.mp hA).1
  obtain ⟨hr,w,hw,he⟩ := (mem_filter.mp hA).2
  by_cases heq : A = C
  · exact heq ▸ (show ∃ w ∈ tours x (2*(A.card-1)), w.toFinset = A from ⟨w,hw,he⟩)
  obtain ⟨u,hu,v,hv,hva,h⟩ := grow hi hr ha heq
  obtain ⟨t,ht,ht'⟩ := excursion hw (he.symm ▸ hu) (he.symm ▸ hva) h
  have hc : 0 < A.card := card_pos.mpr ⟨_,hr⟩
  have hm' := hm (insert v A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv ha),
    mem_insert_of_mem hr,t,by rw [card_insert_of_not_mem hva,
      show 2*(A.card+1-1) = 2*(A.card-1)+2 by omega]; exact ht,by rw [ht',he]⟩)
  rw [card_insert_of_not_mem hva] at hm'
  omega

/-- Rooted 8-connected sets of fixed positive size admit the walk bound
even at corners and along open physical boundaries. -/
theorem rooted {s : ℕ} {x : Point} {L : Finset (Finset Point)}
    (hl : ∀ C ∈ L, island touch C ∧ x ∈ C ∧ C.card = s) :
    L.card ≤ 8^(2*(s-1)) ∧ 8^(2*(s-1)) ≤ 64^s := by
  have h : L ⊆ (tours x (2*(s-1))).image List.toFinset := by
    intro C hc
    obtain ⟨hi,hx,he⟩ := hl C hc
    rw [← he]
    exact mem_image.mpr (tour hi hx)
  refine ⟨(card_le_card h).trans (card_image_le.trans (tours_card _ _)),?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 64) (Nat.sub_le _ _)

end
end Paper.ReviewWhole
