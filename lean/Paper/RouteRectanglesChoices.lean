import Paper.RouteRectanglesTuple
import Mathlib.Data.Nat.Pairing

/-!
# Keeping the neighboring subsets separate in the S3 signed expansion

The prescribed empty neighbors are indexed by their centers, even where
the same block occurs in several subsets. This retains the exact number
of inclusion-exclusion terms and a canonical first neighbor per center.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset Real FinalLayer
open Paper.ShellJoint (Signed neighbors mem_neighbors neighbors_card)
open scoped Classical

variable {N : ℕ} {W : Finset Point} {ξ : Type*} {C : (ξ → Prop) → ℝ} {a : ℝ}

/-- Keep the entire maximizing residue class, including ties and the
case of an empty prescribed set. -/
theorem largest (W : Finset Point) :
    ∃ c ∈ grid 5, let T := W.filter fun v => residue 5 v = c
      (∀ r ∈ grid 5, (W.filter fun v => residue 5 v = r).card ≤ T.card) ∧
      T ⊆ W ∧ separated 5 T ∧ W.card ≤ 25*T.card := by
  let F := fun c => W.filter fun v => residue 5 v = c
  obtain ⟨c,hc,hmax⟩ := exists_max_image (grid 5) (fun c => (F c).card)
    ⟨(0,0),grid_mem.mpr ⟨by decide,by decide⟩⟩
  refine ⟨c,hc,hmax,filter_subset _ _,?_,?_⟩
  · intro x hx y hy hne
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hr : x.1 % 5 = y.1 % 5 := congrArg Prod.fst he
    have hs : x.2 % 5 = y.2 % 5 := congrArg Prod.snd he
    by_contra! hn
    exact hne (Prod.ext (by omega) (by omega))
  · have hsum : (∑ r ∈ grid 5, (F r).card) = W.card := by
      simpa [F] using sum_fiberwise_of_maps_to (s := W) (t := grid 5) (g := residue 5)
        (fun v _ => grid_mem.mpr ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩)
        (fun _ => (1:ℕ))
    have h : (∑ r ∈ grid 5, (F r).card) ≤ ∑ _ ∈ grid 5, (F c).card := sum_le_sum hmax
    rw [hsum,sum_const,smul_eq_mul] at h
    exact h

/-- Order neighboring points using one fixed injection into the naturals. -/
theorem first_neighbor {I : Point → Finset Point}
    (hI : ∀ v ∈ W, I v ⊆ neighbors N v ∧ (I v).Nonempty) :
    ∃ U : Point → Point, ∀ v ∈ W, U v ∈ I v ∧ U v ∈ grid N ∧ side v (U v) ∧
      (∀ u ∈ I v, Nat.pairEquiv (U v) ≤ Nat.pairEquiv u) ∧
      ∀ u ∈ I v, Nat.pairEquiv u ≤ Nat.pairEquiv (U v) → u = U v := by
  have hmin (v : Point) (hv : v ∈ W) := exists_min_image (I v) Nat.pairEquiv (hI v hv).2
  let U := fun v => if h : v ∈ W then (hmin v h).choose else v
  refine ⟨U, fun v hv => ?_⟩
  have hu : U v ∈ I v ∧ ∀ u ∈ I v, Nat.pairEquiv (U v) ≤ Nat.pairEquiv u := by
    rw [show U v = (hmin v hv).choose from dif_pos hv]
    exact (hmin v hv).choose_spec
  obtain ⟨hg,_,hs⟩ := mem_neighbors.mp ((hI v hv).1 hu.1)
  exact ⟨hu.1,hg,hs,hu.2,fun u h hle => Nat.pairEquiv.injective (le_antisymm hle (hu.2 u h))⟩

theorem neighbor_branches (h : Signed C) (A : ξ → Finset Point)
    (W : Finset Point) (P : ξ → Prop)
    (hb : ∀ I : Point → Finset Point, (∀ v ∈ W, I v ⊆ neighbors N v ∧ (I v).Nonempty) →
      C (fun x => P x ∧ ∀ v ∈ W, ∀ u ∈ I v, u ∉ A x) ≤ a) :
    C (fun x => P x ∧ ∀ v ∈ W, ∃ u ∈ neighbors N v, u ∉ A x) ≤
      (∏ v ∈ W, ((2:ℝ)^(neighbors N v).card - 1)) * a := by
  induction W using Finset.induction_on generalizing P with
  | empty => simpa using hb (fun _ => ∅) (by simp)
  | @insert v W hv ih =>
    let G := fun x => P x ∧ ∀ w ∈ W, ∃ u ∈ neighbors N w, u ∉ A x
    have he : (fun x => P x ∧ ∀ w ∈ insert v W, ∃ u ∈ neighbors N w, u ∉ A x) =
        (fun x => G x ∧ ∃ u ∈ neighbors N v, u ∉ A x) := by
      funext x
      simp only [G,forall_mem_insert]
      exact propext (by tauto)
    rw [he,prod_insert hv,mul_assoc]
    apply h.exists_bound (neighbors N v) G (fun u x => u ∉ A x)
    intro T hT hne
    let P' := fun x => P x ∧ ∀ u ∈ T, u ∉ A x
    have he' : (fun x => G x ∧ ∀ u ∈ T, u ∉ A x) =
        (fun x => P' x ∧ ∀ w ∈ W, ∃ u ∈ neighbors N w, u ∉ A x) := by
      funext x
      unfold G P'
      exact propext (by tauto)
    rw [he']
    apply ih P'
    intro I hI
    let J := Function.update I v T
    have hJ : ∀ w ∈ insert v W, J w ⊆ neighbors N w ∧ (J w).Nonempty := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · simpa [J] using And.intro hT hne
      · have hn : w ≠ v := fun e => hv (e ▸ hw)
        simpa [J,hn] using hI w hw
    refine le_trans (le_of_eq ?_) (hb J hJ)
    congr 1
    funext x
    simp only [P',forall_mem_insert,J,Function.update_self, and_assoc]
    congr 2
    apply propext
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    rw [Function.update_of_ne (show w ≠ v from fun e => hv (e ▸ hw))]

theorem choices_le (N : ℕ) (W : Finset Point) :
    (∏ v ∈ W, ((2:ℝ)^(neighbors N v).card - 1)) ≤ 15^W.card := by
  rw [← prod_const]
  refine prod_le_prod (fun v _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ?_
  intro v _
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (neighbors_card N v)
  norm_num at h
  linarith

end Paper.RouteRectangles
