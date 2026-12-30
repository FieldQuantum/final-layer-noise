import Paper.ShellJointRecordProjection
import Paper.ShellJointRecordGeometry

/-!
# From joint cut estimates to the one-copy shell bound

Zero-hit centers impose only an exterior averaging projection. The remaining
centers each have a first passing record. Its squared cost is estimated by
the product bound on the common cut, and the resulting weights can be
summed separately at the selected centers.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real MeasureTheory FinalLayer Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {P : Partition L (N*K) ℓ}
  {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}
  {site : I → Point} {x : ℝ}

/-- A prescribed missed shell at the center or at an adjacent center. -/
def prescribed (P : Partition L (N*K) ℓ) (v : Point) (Z : Finset Point) : Prop :=
  ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z = fullShell P w a

/-- A moment estimate for a simultaneous selection of records. -/
def RecordMoment (ν : Measure Ω) (m : Ω → Finset I → ℝ) (site : I → Point)
    (P : Partition L (N*K) ℓ) (d : ℕ) (x : ℝ) : Prop :=
  ∀ (V : Finset Point), V ⊆ grid N →
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w) →
    ∀ (A : Point → Finset ℕ), (∀ v ∈ V, A v ⊆ Icc 1 6000) →
    (∀ v ∈ V, (A v).Nonempty) →
    ∀ (Z : Point → Finset Point), (∀ v ∈ V, prescribed P v (Z v)) →
    ∀ (f : Point → Record), (∀ v ∈ V, f v ∈ records P d v (A v) (Z v)) →
      (avgNorm ν (pick m (fun S => ∀ v ∈ V,
        interior P d v (A v) (Z v) (f v) (S.image site)))) ^ 2 ≤
          ∏ v ∈ V, (recordWeight x ℓ (A v).card (f v)) ^ 2

theorem record_avg (hf : FlipLaw ν m) (hs : ∀ i, site i ∈ grid L)
    (hℓ : 0 < ℓ) (hK : 0 < K)
    (hx : 1 ≤ x) (hk : (K:ℝ) ≤ 140*1321*x) (hl : 1320*x ≤ (ℓ:ℝ))
    (hst : ∀ v ∈ grid N, ∀ X, ∃ j, First P d v X j) (hm : RecordMoment ν m site P d x)
    (V : Finset Point) (hV : V ⊆ grid N)
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (A : Point → Finset ℕ) (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (hne : ∀ v ∈ V, (A v).Nonempty)
    (Z : Point → Finset Point) (hZ : ∀ v ∈ V, prescribed P v (Z v)) :
    avgNorm ν (pick m (fun S => ∀ v ∈ V, assignedPhysical P v (A v) (Z v) (S.image site))) ≤
      ∏ v ∈ V, exp (x/2*(2200 - 15*((A v).card:ℝ))) := by
  refine (projection_bound hf V (fun v => records P d v (A v) (Z v))
    (fun v S => assignedPhysical P v (A v) (Z v) (S.image site))
    (fun v ξ S => interior P d v (A v) (Z v) ξ (S.image site))
    (fun v ξ => observed site (exterior P v (Z v) ξ))
    (fun v => recordWeight x ℓ (A v).card)
    (fun _ ξ => recordWeight_nonneg _ _ _ ξ) ?_ ?_ (hm V hV hsep A hA hne Z hZ)).trans ?_
  · intro v hv S
    simp_rw [observed_disjoint]
    exact record_projection hℓ hK (hV hv) (hA v hv) (image_subset_grid hs S)
      (fun _ => hst v (hV hv) _)
  · exact fun _ hv _ _ _ _ _ => interior_unique hℓ hK (hV hv)
  · exact prod_le_prod (fun _ _ => sum_nonneg fun ξ _ => recordWeight_nonneg _ _ _ ξ)
      (fun v hv => records_sum P d hℓ hK (hV hv) hx hk hl (A v) (Z v))

/-- Centers assigned no hit contribute only an averaging mask. -/
theorem record_avg_all (hf : FlipLaw ν m) (hs : ∀ i, site i ∈ grid L)
    (hℓ : 0 < ℓ) (hK : 0 < K)
    (hx : 1 ≤ x) (hk : (K:ℝ) ≤ 140*1321*x) (hl : 1320*x ≤ (ℓ:ℝ))
    (hst : ∀ v ∈ grid N, ∀ X, ∃ j, First P d v X j) (hm : RecordMoment ν m site P d x)
    (V : Finset Point) (hV : V ⊆ grid N)
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (A : Point → Finset ℕ) (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (Z : Point → Finset Point) (hZ : ∀ v ∈ V, prescribed P v (Z v)) :
    avgNorm ν (pick m (fun S => ∀ v ∈ V, assignedPhysical P v (A v) (Z v) (S.image site))) ≤
      ∏ v ∈ V, exp (x/2*(2200 - 15*((A v).card:ℝ))) := by
  let U := V.filter (fun v => (A v).Nonempty)
  have hu : U ⊆ V := filter_subset _ _
  have hb := record_avg hf hs hℓ hK hx hk hl hst hm U (hu.trans hV)
    (fun v hv w hw => hsep v (hu hv) w (hu hw)) A (fun v hv => hA v (hu hv))
    (fun _ hv => (mem_filter.mp hv).2) Z (fun v hv => hZ v (hu hv))
  have he (S : Finset I) :
      (∀ v ∈ V, assignedPhysical P v (A v) (Z v) (S.image site)) ↔
      (∀ v ∈ U, assignedPhysical P v (A v) (Z v) (S.image site)) ∧
      Disjoint (observed site (V.biUnion Z)) S := by
    rw [observed_disjoint, disjoint_biUnion_left]
    constructor
    · intro h
      exact ⟨fun v hv => h v (hu hv),fun v hv => (h v hv).2⟩
    rintro ⟨h₁,h₂⟩ v hv
    exact ⟨fun a ha => (h₁ v (mem_filter.mpr ⟨hv,a,ha⟩)).1 a ha, h₂ v hv⟩
  refine ((pick_contract hf _ he).trans hb).trans ?_
  rw [← exp_sum, ← exp_sum, exp_le_exp]
  apply sum_le_sum_of_subset_of_nonneg hu
  intro v hv hn
  have he' : A v = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hv,h⟩))
  rw [he',card_empty,Nat.cast_zero, mul_zero,sub_zero]
  have : 0 ≤ x := by linarith
  positivity

/-- Pass to shells clipped to the set of measured outcomes. -/
theorem oneCopy_of_records (hf : FlipLaw ν m) (hs : ∀ i, site i ∈ grid L)
    (hℓ : 0 < ℓ) (hK : 0 < K)
    (hx : 1 ≤ x) (hk : (K:ℝ) ≤ 140*1321*x) (hl : 1320*x ≤ (ℓ:ℝ))
    (hst : ∀ v ∈ grid N, ∀ X, ∃ j, First P d v X j) (hm : RecordMoment ν m site P d x) :
    OneCopy ν m N (ShellTransfer.shell K (P.cell ∘ site)) x := by
  intro V hV hsep A hA Z hZ
  have hz (v) (hv : v ∈ V) : ∃ D, prescribed P v D ∧ Z v = observed site D := by
    obtain ⟨w,hw,hside,a,ha,he⟩ := hZ v hv
    exact ⟨fullShell P w a, ⟨w,hw,hside,a,ha,rfl⟩, he.trans (observed_shell P hs w a).symm⟩
  choose! D hD he using hz
  have hh (S : Finset I) :
      (∀ v ∈ V, (∀ a ∈ A v, ¬Disjoint (ShellTransfer.shell K (P.cell ∘ site) v a) S) ∧
        Disjoint (Z v) S) ↔ ∀ v ∈ V, assignedPhysical P v (A v) (D v) (S.image site) := by
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    rw [he v hv, observed_assigned P hs]
  convert record_avg_all hf hs hℓ hK hx hk hl hst hm V hV hsep A hA D hD using 2
  funext u S
  simp only [pick, scaleCoeff, hh]
  congr 2

end
end Paper.ShellJoint
