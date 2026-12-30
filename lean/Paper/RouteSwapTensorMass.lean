import Paper.RouteSwapTensorSupport

/-!
# Retained history mass for a single idle selection in a single rectangle

This comparison holds for each local selection separately, even if some
other rectangle has no allowed output. The local origin supplies one
support for all its nonidle sites.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.ShellCut
open Paper.DepthGeometry Paper.ReviewSlide.Words
open scoped Classical
noncomputable section

variable {r : ℕ}

section Origin
variable {V : Type} [Fintype V] [DecidableEq V] (tag : V → Fin r)
  (U : Finset V) (e : ℕ → V × V) (c : ∀ i, Part tag i → ℝ)

theorem part_origin (hc : ∀ i p, 0 ≤ c i p ∧ c i p ≤ free tag U i p)
    (t : ℕ) (i : Fin r) (q : Part tag i) (hq : 0 < coeff tag c e t i q) :
    ∃ p, 0 < c i p ∧ ∀ x ∈ wordSupport p.val,
      ∃ y ∈ cone (fun j => {e j}) {x} t, y ∈ wordSupport q.val := by
  induction t generalizing q with
  | zero => exact ⟨q,hq,fun x hx => ⟨x,rfl,hx⟩⟩
  | succ t ih =>
    have hp : ∃ p, 0 < coeff tag c e t i p * Paper.ReviewSlide.Words.kernel tag (e t) i p q := by
      by_contra! hn
      exact not_le_of_gt hq (sum_nonpos fun p _ => hn p)
    obtain ⟨p,hp⟩ := hp
    have hk := pos_of_mul_pos_right hp (coeff_bounds tag U e c hc t i p).1
    obtain ⟨p₀,hp₀,hm⟩ := ih p (pos_of_mul_pos_left hp hk.le)
    refine ⟨p₀,hp₀,fun x hx => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hm x hx
    unfold Paper.ReviewSlide.Words.kernel at hk
    split at hk
    · obtain ⟨z,hz,hz'⟩ := successor_site hk y (mem_filter.mp hy').2
      exact ⟨z,⟨y,hy,hz⟩,mem_filter.mpr ⟨mem_univ _,hz'⟩⟩
    split at hk
    · rename_i he
      exact ⟨y,⟨y,hy,Or.inl rfl⟩,he ▸ hy'⟩
    exact (lt_irrefl _ hk).elim

end Origin

variable {L d ℓ : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop) (a : (F.cut σ hw).Pattern M)
  (h : Nonempty (F.cut σ hw).Wire)

theorem retained_good_box (hσ : Cyclic σ) (i : Fin r) :
    retained (F.tag σ hw) (boxCoeff F σ hw M allow a h) i ⊆
      pieces d (F.tag σ hw) (F.cut σ hw).point (F.J σ) allow i := by
  intro H hH
  obtain ⟨q,hq,hsub⟩ := (mem_retained _ _ _ _).mp hH
  obtain ⟨p,hp,hpath⟩ := part_origin _ _ _ _ (boxSeed_bounds F σ hw M allow a) _ i q hq
  have hv : valid F σ hw M allow a i (wordSupport p.val) := by
    by_contra hn
    rw [boxSeed,if_neg hn] at hp
    exact lt_irrefl _ hp
  refine mem_filter.mpr ⟨mem_univ _,_,hv.2,?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have hxv := (mem_union.mp hx).resolve_right (fun hu => hx' (idle_subset_box F σ hw M a i hu))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hxv
  obtain ⟨y,hy,hy'⟩ := hpath v hv
  exact ⟨_,mem_image_of_mem _ (hsub hy'),(F.cut σ hw).cone_speed h hσ v y hy⟩

def cost (i : Fin r) (D : Piece (idleTag F σ hw M) i) :=
  ∑ H ∈ retained (F.tag σ hw) (boxCoeff F σ hw M allow D.val h) i,
    localWeight (F.tag σ hw) (F.cut σ hw).relaxedSites ((F.cut σ hw).edge h)
      (F.cut σ hw).activeList.length i H

theorem cost_eq (i : Fin r) :
    cost F σ hw M allow h i (sectionOf (idleTag F σ hw M) a i) =
    ∑ H ∈ retained (F.tag σ hw) (boxCoeff F σ hw M allow a h) i,
      localWeight (F.tag σ hw) (F.cut σ hw).relaxedSites ((F.cut σ hw).edge h)
        (F.cut σ hw).activeList.length i H := by
  have he : sectionOf (idleTag F σ hw M) (sectionOf (idleTag F σ hw M) a i).val i =
      sectionOf (idleTag F σ hw M) a i := by
    apply Subtype.ext
    ext x
    simp [sectionOf,and_assoc]
  unfold cost retained
  rw [same_idle_coeff F σ hw M allow _ h a i he]

theorem cost_nonneg (i : Fin r) (D : Piece (idleTag F σ hw M) i) :
    0 ≤ cost F σ hw M allow h i D :=
  sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _

theorem cost_bound (hσ : Cyclic σ) (i : Fin r) (D : Piece (idleTag F σ hw M) i) :
    cost F σ hw M allow h i D ≤ mass d (F.V i).sites (F.A i) (F.J σ i)
      (backward σ L d (F.V i) (F.I i)) (allow i) := by
  refine le_trans ?_ (F.active_mass σ hw allow h i)
  exact sum_le_sum_of_subset_of_nonneg (retained_good_box F σ hw M allow D.val h hσ i)
    fun _ _ _ => local_nonneg _ _ _ _ _ _

/-- Sum over exactly the possible idle selections of this box. -/
theorem sum_cost_bound (hσ : Cyclic σ) (i : Fin r) :
    (∑ D, cost F σ hw M allow h i D) ≤ (2 : ℝ) ^ (F.J σ i).card *
      mass d (F.V i).sites (F.A i) (F.J σ i)
        (backward σ L d (F.V i) (F.I i)) (allow i) := by
  refine (sum_le_sum (s := univ) fun D _ => cost_bound F σ hw M allow h hσ i D).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (idle_count F σ hw M i) (mass_nonneg _ _ _ _ _ _)

end
end Paper.RouteSwapTensor
