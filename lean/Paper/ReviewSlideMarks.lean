import Paper.ReviewSlideEdges

/-!
# Cell tests and swap marks in a common circuit
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

variable {L d K r : ℕ}

open Paper.ShellCut (imagePart localList)
namespace Plan

variable (P : Plan L d K r)

def marks (i : Fin r) : Set (Set P.Wire) :=
  {A | ∃ u ∈ (P.box i).occupied \ (P.box i).art, A = {v | v.1 ∈ cellSites L d K u}}

def relaxedSites : Finset P.Wire := univ.filter fun v => v.1 ∈ P.allowed

theorem marks_tag : ∀ i, ∀ A ∈ P.marks i, ∀ x ∈ A, P.tag x = i := by
  rintro i A ⟨u,hu,rfl⟩ x hx
  exact (P.tag_eq x i).mpr ((P.box i).allowed_sub P.regime
    (mem_biUnion.mpr ⟨u,(mem_sdiff.mp hu).1,hx⟩))

theorem tagged_image (i : Fin r) : imagePart P.tag P.point univ i ⊆ (P.box i).points := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact mem_image_of_mem _ ((P.tag_eq v i).mp (mem_filter.mp hv).2)

theorem relaxed_image (i : Fin r) :
    imagePart P.tag P.point P.relaxedSites i ⊆ (P.box i).allowed.image siteToPoint := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,ht⟩ := mem_filter.mp hv
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx).2
  have h := P.unique ((P.tag_eq v i).mp ht) ((P.box j).allowed_sub P.regime hj)
  subst j
  exact mem_image_of_mem _ hj

theorem permitted_reach (h : Nonempty P.Wire) (i : Fin r) :
    ∀ H ∈ permitted P.tag (fun j => {P.edge h j}) P.activeList.length P.marks i,
      (P.box i).reaches (H.val.image P.point) := by
  intro H hH u hu
  let A : Set P.Wire := {x | x.1 ∈ cellSites L d K u}
  have hA : A ∈ P.marks i := ⟨u,hu,rfl⟩
  obtain ⟨y,hy,hyH⟩ := (mem_filter.mp hH).2 A hA
  obtain ⟨x,hx,hxy⟩ := P.cone_reach h A y hy
  exact ⟨x.1,hx,P.point y,mem_image_of_mem _ hyH,hxy⟩

/-- The square-moment exponent before asymptotic simplification. -/
def exponent (i : Fin r) :=
  (idleBound (P.box i).b d : ℝ) * log 2 + forwardCostBound (P.box i).b d K -
    penalty (d/8) (P.box i).k

theorem factor_bound (h : Nonempty P.Wire) (i : Fin r) :
    (2:ℝ) ^ (P.idle i).card *
    (∑ H ∈ permitted P.tag (fun j => {P.edge h j}) P.activeList.length P.marks i,
      localWeight P.tag P.relaxedSites (P.edge h) P.activeList.length i H) ≤ exp (P.exponent i) := by
  have hM := local_mass (P.box i) P.tag P.point P.point_injective P.relaxedSites
    (P.edge h) P.activeList.length (P.inside h) P.marks i (P.tagged_image i)
    (P.ordered h i) (P.permitted_reach h i)
  have hm := hM.trans ((P.box i).restricted_le P.regime _ (P.relaxed_image i))
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [show (2:ℝ) ^ (P.idle i).card = exp ((P.idle i).card * log 2) by
    rw [exp_nat_mul, exp_log (by norm_num)], ← exp_add, exp_le_exp]
  unfold exponent
  have hle : ((P.idle i).card:ℝ) ≤ idleBound (P.box i).b d := by exact_mod_cast P.idle_bound i
  linarith [mul_le_mul_of_nonneg_right hle (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

variable (M : Finset (Site L))

abbrev kept := P.allowed ∩ M

abbrev Pattern := Finset {x : Site L // x ∈ P.kept M ∧ x ∉ P.touched}

def keep (S : Finset ↥(P.kept M)) : Prop :=
  ∀ i, ∀ u ∈ (P.box i).occupied, ∃ x ∈ S, siteCell L d K x.1 = u

def selector (S : Finset ↥M) : ℝ :=
  if S.image Subtype.val ⊆ (M \ P.region) ∪ P.kept M ∧
     P.keep M (univ.filter fun a : ↥(P.kept M) => ⟨a.1,(mem_inter.mp a.2).2⟩ ∈ S)
  then 1 else 0

def combine (S : Finset P.Wire) (a : P.Pattern M) : Finset ↥(P.kept M) :=
  univ.filter fun x => (∃ v ∈ S, v.1 = x.1) ∨ (∃ w ∈ a, w.1 = x.1)

def family (a : P.Pattern M) : Finset (Finset P.Wire) :=
  (univ.filter fun x : P.Wire => x.1 ∈ P.kept M).powerset.filter fun S =>
    P.keep M (P.combine M S a)

theorem family_hits (a : P.Pattern M) (S : Finset P.Wire) (hs : S ∈ P.family M a) :
    hitsAll P.marks S := by
  rintro i A ⟨u,hu,rfl⟩
  have hk : P.keep M (P.combine M S a) := (mem_filter.mp hs).2
  obtain ⟨x,hx,he⟩ := hk i u (mem_sdiff.mp hu).1
  have hx' : x.1 ∈ cellSites L d K u := mem_filter.mpr ⟨mem_univ _,he⟩
  rcases (mem_filter.mp hx).2 with ⟨v,hv,hvx⟩ | ⟨w,_,hwx⟩
  · exact ⟨v,show v.1 ∈ cellSites L d K u by rw [hvx]; exact hx',hv⟩
  · exact (w.2.2 (hwx.symm ▸ P.active_cell hu hx')).elim

theorem count : (Fintype.card (P.Pattern M) : ℝ) ≤
    ∏ i, (2:ℝ) ^ (P.idle i).card := by
  have hsub : univ.filter (fun x => x ∈ P.kept M ∧ x ∉ P.touched) ⊆
      univ.biUnion P.idle := by
    intro x hx
    obtain ⟨hx,ht⟩ := (mem_filter.mp hx).2
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (P.allowed_sub (mem_inter.mp hx).1)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,ht⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  unfold Pattern
  rw [Fintype.card_finset, Fintype.card_subtype, prod_pow_eq_pow_sum]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle

end Plan

end
end Paper.ReviewSlide
