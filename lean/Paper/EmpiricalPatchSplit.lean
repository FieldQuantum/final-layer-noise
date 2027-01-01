import Paper.EmpiricalPatchBlock

/-!
# SM S9. Reindexing a retained string by three disjoint row groups

For the common prefix F and suffix G the overlap gives the middle
coordinates. The remaining groups come from the last and first rows.
These definitions allow holes and empty groups.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Split

open Finset FinalLayer Paper.Sampler Paper.ObservableMean
noncomputable section

variable {X : Type} [DecidableEq X] {T F G D : Finset X}

abbrev Bits (T : Finset X) := ↥T → Bool
abbrev Parts (F G : Finset X) := Bits (F ∩ G) × Bits (G \ F) × Bits (F \ G)

def cut (T F G : Finset X) (z : Bits T) : Parts F G :=
  (Sampler.restrict (F ∩ G) (pad T z),
    Sampler.restrict (G \ F) (pad T z),Sampler.restrict (F \ G) (pad T z))

theorem cut_mem (h : F ∪ G = T) (i : ↥T) :
    i.val ∈ F ∨ i.val ∈ G := mem_union.mp (h.symm ▸ i.property)

theorem cut_inj (h : F ∪ G = T) : Function.Injective (cut T F G) := by
  intro y z he
  have hB := (Prod.mk.inj he).1
  obtain ⟨hC,hA⟩ := Prod.mk.inj (Prod.mk.inj he).2
  funext i
  have h' : pad T y i.val = pad T z i.val := by
    by_cases hf : i.val ∈ F
    · by_cases hg : i.val ∈ G
      · exact congrFun hB ⟨i.val,mem_inter.mpr ⟨hf,hg⟩⟩
      · exact congrFun hA ⟨i.val,mem_sdiff.mpr ⟨hf,hg⟩⟩
    · exact congrFun hC ⟨i.val,mem_sdiff.mpr ⟨(cut_mem h i).resolve_left hf,hf⟩⟩
  simpa [pad,i.property] using h'

theorem cut_surj (h : F ∪ G = T) : Function.Surjective (cut T F G) := by
  rintro ⟨b,c,a⟩
  subst T
  let y : Bits (F ∪ G) := fun i =>
    if hf : i.val ∈ F then
      if hg : i.val ∈ G then b ⟨i.val,mem_inter.mpr ⟨hf,hg⟩⟩
      else a ⟨i.val,mem_sdiff.mpr ⟨hf,hg⟩⟩
    else c ⟨i.val,mem_sdiff.mpr ⟨(mem_union.mp i.property).resolve_left hf,hf⟩⟩
  refine ⟨y,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext i
    obtain ⟨hf,hg⟩ := mem_inter.mp i.property
    simp [cut,Sampler.restrict,pad,y,hf,hg]
  · funext i
    obtain ⟨hg,hf⟩ := mem_sdiff.mp i.property
    simp [cut,Sampler.restrict,pad,y,hf,hg]
  · funext i
    obtain ⟨hf,hg⟩ := mem_sdiff.mp i.property
    simp [cut,Sampler.restrict,pad,y,hf,hg]

def layout (h : F ∪ G = T) : Parts F G ≃ Bits T :=
  (Equiv.ofBijective (cut T F G) ⟨cut_inj h,cut_surj h⟩).symm

theorem cut_layout (h : F ∪ G = T) (v : Parts F G) : cut T F G (layout h v) = v :=
  (layout h).symm_apply_apply v

omit [DecidableEq X] in
private theorem agree_restrict (D : Finset X) (x y : X → Bool) :
    agreeOn D x y ↔ Sampler.restrict D y = Sampler.restrict D x := by
  constructor
  · exact fun h => funext fun i => h i i.property
  · exact fun h i hi => congrFun h ⟨i,hi⟩

private theorem agree_partition (F G : Finset X) (x y : X → Bool) :
    agreeOn F x y ↔ agreeOn (F ∩ G) x y ∧ agreeOn (F \ G) x y := by
  constructor
  · exact fun h => ⟨fun i hi => h i (mem_inter.mp hi).1,fun i hi => h i (mem_sdiff.mp hi).1⟩
  · intro h i hi
    by_cases hg : i ∈ G
    · exact h.1 i (mem_inter.mpr ⟨hi,hg⟩)
    · exact h.2 i (mem_sdiff.mpr ⟨hi,hg⟩)

theorem middle (h : F ∪ G = T) (u v : Parts F G) :
    agreeOn (F ∩ G) (pad T (layout h u)) (pad T (layout h v)) ↔ v.1 = u.1 := by
  rw [agree_restrict]
  change (cut T F G (layout h v)).1 = (cut T F G (layout h u)).1 ↔ _
  rw [cut_layout,cut_layout]

theorem front (h : F ∪ G = T) (u v : Parts F G) :
    agreeOn F (pad T (layout h u)) (pad T (layout h v)) ↔ v.1 = u.1 ∧ v.2.2 = u.2.2 := by
  rw [agree_partition F G,middle,agree_restrict]
  change _ ∧ (cut T F G (layout h v)).2.2 = (cut T F G (layout h u)).2.2 ↔ _
  rw [cut_layout,cut_layout]

theorem back (h : F ∪ G = T) (u v : Parts F G) :
    agreeOn G (pad T (layout h u)) (pad T (layout h v)) ↔ v.1 = u.1 ∧ v.2.1 = u.2.1 := by
  rw [agree_partition G F,inter_comm,middle,agree_restrict]
  change _ ∧ (cut T F G (layout h v)).2.1 = (cut T F G (layout h u)).2.1 ↔ _
  rw [cut_layout,cut_layout]

variable [Fintype X]

theorem marginal_cut (P : (X → Bool) → ℝ) (hD : D ⊆ T) (x : X → Bool) :
    marginalOn P D x =
      ∑ z, if agreeOn D x (pad T z) then marginalDist P T z else 0 := by
  have ha (y : X → Bool) : agreeOn D x (pad T (Sampler.restrict T y)) ↔ agreeOn D x y := by
    unfold agreeOn
    refine forall_congr' fun i => ?_
    exact forall_congr' fun hi => by simp [pad,Sampler.restrict,hD hi]
  have h := marginal_mean P T (fun z => if agreeOn D x (pad T z) then 1 else 0)
  simp only [mean,ha,mul_ite,mul_one,mul_zero] at h
  rw [h,marginalOn,sum_filter]

end
end Paper.Empirical.Patch.Split
