import Paper.RouteSwapTensorOperators
import Paper.ShellCutLink
import Paper.ReviewSlideActive

/-!
# The physical untouched registers of a family of S11 rectangles

Only measured idle outputs can carry a sign. Every other auxiliary index,
including an unmeasured idle site, belongs to the spectator register.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.ShellCut
open Paper.DepthGeometry Paper.SwapScheduleConcrete
open scoped Classical
noncomputable section

variable {L d ℓ r : ℕ} {σ : ℕ → Fin 4}

section Auxiliary
variable (C : Cut σ L d) (M : Finset (Site L))

abbrev Idle := {x : Site L // x ∈ C.allowed ∩ M ∧ x ∉ C.touched}
abbrev Rest := {x : Site L // x ∉ C.touched ∧ x ∉ C.allowed ∩ M}

def idleSplit : C.Aux ≃ Config (Idle C M) × Config (Rest C M) where
  toFun a := (fun v => a ⟨v.1,v.2.2⟩,fun v => a ⟨v.1,v.2.1⟩)
  invFun p v := if h : v.1 ∈ C.allowed ∩ M then p.1 ⟨v.1,h,v.2⟩ else p.2 ⟨v.1,v.2,h⟩
  left_inv a := by
    funext v
    dsimp only
    split <;> rfl
  right_inv p := Prod.ext (funext fun v => by simp [v.2.1]) (funext fun v => by simp [v.2.2])

variable (f : Idle C M → Fin r)

def boxes : C.Aux ≃ (∀ i, Config ↥(region f i)) × Config (Rest C M) :=
  (idleSplit C M).trans (Equiv.prodCongr (configs f) (Equiv.refl _))

def boxSign (a : C.Pattern M) (i : Fin r) (b : Config ↥(region f i)) : ℝ :=
  ∏ v, if v.1 ∈ a then (if b v = 1 then -1 else 1) else 1

theorem boxSign_abs (a : C.Pattern M) (i : Fin r) (b : Config ↥(region f i)) :
    |boxSign C M f a i b| = 1 := by
  rw [boxSign,abs_prod]
  exact prod_eq_one fun v _ => by split_ifs <;> norm_num

theorem physical_sign (a : C.Pattern M) :
    signs (boxes C M f) (boxSign C M f a) = C.sign M a := by
  funext x
  let g := fun v : Idle C M => if x ⟨v.1,v.2.2⟩ = 1 then (-1 : ℝ) else 1
  let w := fun v : Idle C M => if v ∈ a then g v else 1
  change (∏ i, ∏ v : ↥(region f i), w v.1) = ∏ v ∈ a, g v
  simp_rw [prod_coe_sort _ w]
  rw [show (∏ i, ∏ v ∈ region f i, w v) = ∏ v, w v from prod_fiberwise _ f w]
  simp [w,← prod_filter]

end Auxiliary

variable (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))

/-- The unique rectangle containing a measured untouched output. -/
def idleTag (v : Idle (F.cut σ hw) M) : Fin r :=
  (mem_biUnion.mp (show v.1 ∈ F.outputs from (mem_inter.mp v.2.1).1)).choose

theorem idle_mem (v : Idle (F.cut σ hw) M) :
    siteToPoint v.1 ∈ F.J σ (idleTag F σ hw M v) :=
  (F.idle_iff σ hw v.1 _ (mem_physical.mp
    (mem_biUnion.mp (show v.1 ∈ F.outputs from (mem_inter.mp v.2.1).1)).choose_spec.2)).mpr v.2.2

theorem idleTag_eq (v : Idle (F.cut σ hw) M) (i : Fin r) :
    idleTag F σ hw M v = i ↔ siteToPoint v.1 ∈ (F.V i).sites := by
  have hv := F.hA _ (mem_filter.mp (idle_mem F σ hw M v)).1
  exact ⟨fun h => h ▸ hv,F.unique hv⟩

/-- The cost can be charged per rectangle even when only part of the idle
register is measured. -/
theorem idle_count (i : Fin r) :
    (Fintype.card (Piece (idleTag F σ hw M) i) : ℝ) ≤ (2 : ℝ) ^ (F.J σ i).card := by
  let p := fun v : Idle (F.cut σ hw) M => siteToPoint v.1
  have hp : Function.Injective p := fun _ _ h => Subtype.ext (siteToPoint_injective L h)
  have h : (region (idleTag F σ hw M) i).image p ⊆ F.J σ i := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp hv).2]
    exact idle_mem F σ hw M v
  have hc := card_le_card h
  rw [card_image_of_injective _ hp] at hc
  rw [Fintype.card_coe,card_powerset]
  exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) hc

/-- Even when the swap expansion is taken on the full rectangle, every
positive-weight label is disjoint from all its untouched outputs. -/
theorem positive_avoids_idle (i : Fin r) (H : Labels)
    (hH : 0 < flowList (F.V i).sites (backward σ L d (F.V i) (F.I i))
      (seedPts (F.V i).sites (F.A i \ F.J σ i)) H) : Disjoint H (F.J σ i) := by
  let V := (F.V i).sites \ F.J σ i
  let es := backward σ L d (F.V i) (F.I i)
  have hA : F.A i \ F.J σ i ⊆ V := sdiff_subset_sdiff (F.hA i) Subset.rfl
  have he (e : Edge) (he : e ∈ es) : e.1 ∈ V ∧ e.2 ∈ V := by
    have hg := backward_inside he
    exact ⟨mem_sdiff.mpr ⟨hg.1,fun h => ((mem_filter.mp h).2 e he).1 rfl⟩,
      mem_sdiff.mpr ⟨hg.2,fun h => ((mem_filter.mp h).2 e he).2 rfl⟩⟩
  rw [← Paper.LocalEstimateConcrete.flowList_subset_eq hA sdiff_subset es he] at hH
  have hsub : H ⊆ V := by
    by_contra hn
    exact hH.ne' (Paper.ReviewSlide.flow_supported V es he _ (fun _ hs =>
      if_neg (fun hu => hs (hu.trans hA))) H hn)
  exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hsub hx)).2

end
end Paper.RouteSwapTensor
