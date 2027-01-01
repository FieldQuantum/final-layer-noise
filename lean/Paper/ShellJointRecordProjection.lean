import Paper.ShellJointOperator
import Paper.ShellJointRecordDefs

/-!
# The projection identity for first-passing shell records

Each support passes exactly one record for every constrained center.
The product of these identities expands the signed Walsh coefficients.
Exterior masks are applied together, so missed shells can intersect other
rectangles and can intersect each other.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real MeasureTheory FinalLayer Paper.DepthGeometry
open scoped Classical
noncomputable section

/-- Extend the chosen records off the constrained centers arbitrarily. -/
def chosen {V : Finset Point} (f : ∀ v ∈ V, Record) (v : Point) : Record :=
  if h : v ∈ V then f v h else ⟨0,0,∅⟩

theorem chosen_mem {V : Finset Point} {R : Point → Finset Record} {f : ∀ v ∈ V, Record}
    (hf : f ∈ V.pi R) (v : Point) (hv : v ∈ V) : chosen f v ∈ R v := by
  rw [chosen, dif_pos hv]
  exact mem_pi.mp hf v hv

theorem prod_sum_records (V : Finset Point) (R : Point → Finset Record)
    (w : Point → Record → ℝ) :
    (∏ v ∈ V, ∑ ξ ∈ R v, w v ξ) =
      ∑ f ∈ V.pi R, ∏ v ∈ V, w v (chosen f v) := by
  rw [prod_sum V R w]
  apply sum_congr rfl
  intro f _
  rw [← prod_attach V (fun v => w v (chosen f v))]
  exact prod_congr rfl fun v _ => by rw [chosen,dif_pos v.property]

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_all (V : Finset Point) (P : Point → Prop) :
    flag (∀ v ∈ V, P v) = ∏ v ∈ V, flag (P v) := by
  by_cases ha : ∀ v ∈ V, P v
  · rw [flag, if_pos ha]
    exact (prod_eq_one (fun v hv => if_pos (ha v hv))).symm
  rw [flag, if_neg ha]
  push_neg at ha
  obtain ⟨v,hv,hn⟩ := ha
  exact (prod_eq_zero hv (if_neg hn)).symm

theorem flag_unique (R : Finset Record) (G : Prop) (H : Record → Prop)
    (hc : G ↔ ∃ ξ ∈ R, H ξ)
    (hu : ∀ ξ ∈ R, ∀ η ∈ R, H ξ → H η → ξ = η) :
    flag G = ∑ ξ ∈ R, flag (H ξ) := by
  by_cases hg : G
  · obtain ⟨ξ,hξ,hh⟩ := hc.mp hg
    rw [sum_eq_single_of_mem ξ hξ]
    · simp [flag,hg,hh]
    · intro η hη hne
      exact if_neg (fun h => hne (hu η hη ξ hξ h hh))
  rw [flag, if_neg hg]
  exact (sum_eq_zero (fun ξ hξ => if_neg (fun h => hg (hc.mpr ⟨ξ,hξ,h⟩)))).symm

/-- Equality of the two multipliers on an arbitrary Walsh character. -/
theorem projection_identity (V : Finset Point) (R : Point → Finset Record)
    (G : Point → Prop) (H : Point → Record → Prop)
    (hc : ∀ v ∈ V, G v ↔ ∃ ξ ∈ R v, H v ξ)
    (hu : ∀ v ∈ V, ∀ ξ ∈ R v, ∀ η ∈ R v, H v ξ → H v η → ξ = η) :
    flag (∀ v ∈ V, G v) = ∑ f ∈ V.pi R, flag (∀ v ∈ V, H v (chosen f v)) := by
  rw [flag_all]
  have he := prod_congr (s₁ := V) rfl fun v hv =>
    flag_unique (R v) (G v) (H v) (hc v hv) (hu v hv)
  rw [he,prod_sum_records V R (fun v ξ => flag (H v ξ))]
  exact sum_congr rfl fun f _ => (flag_all V _).symm

variable {I Ω : Type*} [DecidableEq I] [Fintype I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}

theorem projection_triangle {ι : Type*} (hf : FlipLaw ν m)
    (C : Finset ι) (G : Finset I → Prop) (H : ι → Finset I → Prop)
    (he : ∀ S, flag (G S) = ∑ i ∈ C, flag (H i S)) :
    avgNorm ν (pick m G) ≤ ∑ i ∈ C, avgNorm ν (pick m (H i)) := by
  have hsum (u : Ω) : series (pick m G) u = ∑ i ∈ C, series (pick m (H i)) u := by
    unfold series
    rw [sum_comm (s := C)]
    refine sum_congr rfl fun S _ => ?_
    change m u S * flag (G S) = ∑ i ∈ C, m u S * flag (H i S)
    rw [he, Finset.mul_sum]
  have hi (i : ι) (_hi : i ∈ C) :
      Integrable (fun u => |series (pick m (H i)) u|) ν :=
    (stat_int (flip_stat (flip_scaled hf _))).abs
  unfold avgNorm
  rw [← integral_finset_sum C hi]
  refine integral_mono (stat_int (flip_stat (flip_scaled hf _))).abs
    (integrable_finset_sum C hi) ?_
  intro u
  dsimp only
  rw [hsum]
  exact abs_sum_le_sum_abs _ _

/-- Apply the record expansion before taking norms. The same joint law is
used throughout, even if the input to the different boxes is entangled. -/
theorem projection_bound (hf : FlipLaw ν m) (V : Finset Point)
    (R : Point → Finset Record) (G : Point → Finset I → Prop)
    (P : Point → Record → Finset I → Prop) (Z : Point → Record → Finset I)
    (w : Point → Record → ℝ) (hw : ∀ v ξ, 0 ≤ w v ξ)
    (hc : ∀ v ∈ V, ∀ S, G v S ↔ ∃ ξ ∈ R v, P v ξ S ∧ Disjoint (Z v ξ) S)
    (hu : ∀ v ∈ V, ∀ S, ∀ ξ ∈ R v, ∀ η ∈ R v, P v ξ S → P v η S → ξ = η)
    (hb : ∀ f : Point → Record, (∀ v ∈ V, f v ∈ R v) →
      (avgNorm ν (pick m (fun S => ∀ v ∈ V, P v (f v) S))) ^ 2 ≤
        ∏ v ∈ V, (w v (f v)) ^ 2) :
    avgNorm ν (pick m (fun S => ∀ v ∈ V, G v S)) ≤ ∏ v ∈ V, ∑ ξ ∈ R v, w v ξ := by
  let H := fun (f : ∀ v ∈ V, Record) (S : Finset I) =>
    ∀ v ∈ V, P v (chosen f v) S ∧ Disjoint (Z v (chosen f v)) S
  rw [prod_sum_records V R w]
  refine (projection_triangle hf (V.pi R) _ H ?_).trans (sum_le_sum ?_)
  · intro S
    exact projection_identity V R (fun v => G v S)
      (fun v ξ => P v ξ S ∧ Disjoint (Z v ξ) S)
      (fun v hv => hc v hv S)
      (fun v hv ξ hξ η hη h₁ h₂ => hu v hv S ξ hξ η hη h₁.1 h₂.1)
  intro f hfm
  let D := V.biUnion fun v => Z v (chosen f v)
  have he (S : Finset I) :
      H f S ↔ (∀ v ∈ V, P v (chosen f v) S) ∧ Disjoint D S := by
    rw [disjoint_biUnion_left]
    exact ⟨fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩,
      fun ⟨h₁,h₂⟩ v hv => ⟨h₁ v hv, h₂ v hv⟩⟩
  have hm := hb (chosen f) (chosen_mem hfm)
  rw [prod_pow] at hm
  exact (pick_contract hf D he).trans (le_of_sq_le_sq hm (prod_nonneg fun v _ => hw v _))

end
end Paper.ShellJoint
