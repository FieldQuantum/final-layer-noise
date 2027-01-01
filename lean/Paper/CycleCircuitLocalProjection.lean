import Paper.CycleCircuitLocalMoment
import Paper.CycleCircuitHoleDefs

/-!
# The actual Walsh projection and its physical Haar average

The support mask computed by disintegration equals the composition of
cell averages and complementary cell averages in any ordering of the
rectangles. The measurement law uses independent special-unitary gates.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Local
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

variable {L d r : ℕ}

open Paper.ShellCut (imagePart localList)
namespace Plan

variable (P : Plan L d r)

variable (M : Finset (Site L))

def accepts (S : Finset ↥M) (i : Fin r) : Prop :=
  ∀ u ∈ (P.box i).cells, (∃ v ∈ S, cellOf L d v.1 = u) ↔ u ∈ (P.box i).occupied

theorem selector_eq (S : Finset ↥M) :
    P.selector M S = if ∀ i, P.accepts M S i then 1 else 0 := by
  unfold selector
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨hsub,hk⟩ i u hu
    constructor
    · rintro ⟨x,hx,he⟩
      have hv : x.1 ∈ (P.box i).sites := by
        unfold Box.sites
        rw [physRect_eq_biUnion_cells (le_trans (by decide) P.regime.hd) P.regime.hN]
        exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      have ha := (mem_union.mp (hsub (mem_image_of_mem _ hx))).resolve_left
        fun h => (mem_sdiff.mp h).2 (P.contains hv)
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_inter.mp ha).1
      have hij := P.unique hv ((P.box j).allowed_sub P.regime hj)
      subst j
      obtain ⟨v,hvo,hv⟩ := mem_biUnion.mp hj
      exact ((mem_filter.mp hv).2.symm.trans he) ▸ hvo
    · intro ho
      obtain ⟨x,hx,he⟩ := hk i u ho
      exact ⟨⟨x.1,(mem_inter.mp x.2).2⟩,(mem_filter.mp hx).2,he⟩
  · intro h
    constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      by_cases hv : x.1 ∈ P.region
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
        unfold Box.sites at hi
        rw [physRect_eq_biUnion_cells (le_trans (by decide) P.regime.hd) P.regime.hN] at hi
        obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hi
        have ho := (h i u hu).mp ⟨x,hx,(mem_filter.mp hxu).2⟩
        exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr
          ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,ho,hxu⟩⟩,x.2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨x.2,hv⟩)
    · intro i u hu
      obtain ⟨x,hx,he⟩ := (h i u ((P.box i).sub hu)).mpr hu
      have hm : x.1 ∈ P.kept M := mem_inter.mpr ⟨mem_biUnion.mpr
        ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩,x.2⟩
      exact ⟨⟨x.1,hm⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,he⟩

variable {Ω : Type}

/-- Successive occupied/empty tests in each box, from right to left. -/
def project (m : Ω → Finset ↥M → ℝ) : List (Fin r) → Ω → Finset ↥M → ℝ
  | [] => m
  | i :: is => cellTests (project m is)
      (cellTestList L d M (P.box i).cells (P.box i).occupied)

theorem project_apply (m : Ω → Finset ↥M → ℝ) (is : List (Fin r)) (u : Ω) (S : Finset ↥M) :
    P.project M m is u S = if ∀ i ∈ is, P.accepts M S i then m u S else 0 := by
  induction is with
  | nil => simp [project]
  | cons i is ih =>
    rw [project, cellTests_eval_iff, ih]
    simp only [List.forall_mem_cons, accepts]
    split_ifs <;> tauto

theorem project_eq (m : Ω → Finset ↥M → ℝ) (is : List (Fin r)) (ha : ∀ i, i ∈ is) :
    P.project M m is = scaleCoeff m (P.selector M) := by
  funext u S
  rw [project_apply, scaleCoeff, selector_eq]
  simp only [ha, forall_const]
  split_ifs <;> simp_all

def subLaw (p : (Site L → Bool) → ℝ) (z : ↥M → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x => ∀ v : ↥M, x v.1 = z v), p x

def projectionL1 (p : (Site L → Bool) → ℝ) : ℝ :=
  ∫ z, |series (P.project M (signedWalsh (subLaw M p)) (List.finRange r)) z| ∂unifBool ↥M

theorem averaged_projection :
    Integrable (fun U => P.projectionL1 M (born standard L d U))
      (circuitHaar (Index standard L d)) ∧
    (∫ U, P.projectionL1 M (born standard L d U) ∂circuitHaar (Index standard L d)) =
      P.projectedNorm M := by
  have hi := (stat_int (ν := circuitFlipMeasure L d M)
    (flip_stat (flip_scaled (circuitSignedWalsh_flipLaw L d M) (P.selector M)))).abs
  unfold circuitFlipMeasure at hi
  unfold projectionL1 projectedNorm avgNorm circuitFlipMeasure
  simp only [P.project_eq M _ (List.finRange r) (fun i => List.mem_finRange i)]
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm⟩

open Paper.SpecialUnitary

theorem physical_projection (W : Site L → Gate Qubit) :
    Integrable (fun S => P.projectionL1 M (measurement standard L d W S))
      (productHaar (Index standard L d)) ∧
    (∫ S, P.projectionL1 M (measurement standard L d W S) ∂productHaar (Index standard L d)) =
      P.projectedNorm M := by
  have hd := P.regime.hd
  have hL : 2 ≤ L := by
    have hn := P.regime.hN
    unfold N_of_Ld at hn
    have hk := K_of_d_pos (by omega : 1 ≤ d)
    rw [Nat.le_div_iff_mul_le (by positivity)] at hn
    exact le_trans (by nlinarith : 2 ≤ 1 * (20*d*K_of_d d)) hn
  have hd4 : 4 ≤ d := by omega
  unfold measurement
  simp only [state_absorb_singles standard_cyclic hL hd4]
  obtain ⟨hi,he⟩ := P.averaged_projection M
  rw [← he]
  exact born_transfer (P.projectionL1 M) hi
    (absorbFactor (edges standard L d) (edges_touching_nonempty standard_cyclic hL hd4) W)

end Plan
end
end Paper.CycleCircuit.Local
