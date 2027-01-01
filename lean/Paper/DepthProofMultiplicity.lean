import Paper.DepthGeometryBoundary
import Paper.ShellJointRecordGeometry

/-!
# Exact boundary-record counting for S11

An artificial corner has two possible face labels. The labels still
recover the occupied cells on each face without further choices.
-/

set_option autoImplicit false
namespace Paper.DepthProof
open Finset Real Paper.DepthGeometry Paper.ShellJoint
open FinalLayer hiding occupied
open scoped Classical
noncomputable section

variable {N K L ℓ d j : ℕ} {P : Partition L (N*K) ℓ} {v : Point}

/-- The actual incidence count is strictly below the counting base. -/
theorem incidence_strict (P : Partition L (N*K) ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (hj : j ≤ 49*K/100) :
    (incidences P v j).card ≤ 4 * (K+2*j) ∧ 4 * (K+2*j) < 9*K := by
  have hface (f : Face) (_ : f ∈ faces) :
      (((window N K v j).sites.filter (onFace N K v j f)).image (P.incidence f)).card ≤
      K+2*j :=
    card_image_le.trans ((face_cells_le f (Subset.refl _)).trans
      (window_width hK hv j (!f.normal)).2)
  have hh := card_biUnion_le.trans (sum_le_sum hface)
  rw [sum_const,card_faces,smul_eq_mul] at hh
  exact ⟨hh,by omega⟩

/-- Fixing the cardinality B gives the stated power bound. -/
theorem incidence_choices (P : Partition L (N*K) ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (hj : j ≤ 49*K/100) (B : ℕ) :
    ((incidences P v j).powersetCard B).card ≤ (9*K)^B := by
  obtain ⟨h,h'⟩ := incidence_strict P hK hv hj
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (h.trans h'.le) _)

/-- The incidence identities alone specify all occupied boundary cells. -/
theorem incidence_recovery (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (X : Finset Point) {c : Point} (hc : c ∈ (window N K v j).sites)
    {f : Face} (hf : onFace N K v j f c) :
    P.incidence f c ∈ (record P v X j).I ↔ c ∈ occupied P v X j := by
  change P.incidence f c ∈ signs P v j (occupied P v X j) ↔ _
  rw [mem_signs]
  constructor
  · rintro ⟨g,c',hc',hg,hi⟩
    have he : g = f := congrArg Incidence.face hi
    subst g
    have h := incidence_eq_on_face hℓ
      (window_sub_grid hK hv j (occupied_sub P hℓ hK hv X j hc'))
      (window_sub_grid hK hv j hc) (hg.2.trans hf.2.symm) hi
    exact h ▸ hc'
  · exact fun h => ⟨f,c,h,hf,rfl⟩

theorem record_log {x K : ℝ} (hx : 1 ≤ x) (h₀ : 0 < K) (hK : K ≤ 140*1321*x) :
    log (5*K^3) < 50*x :=
  (log_lt_iff_lt_exp (by positivity)).mpr (record_cube hx h₀.le hK)

end
end Paper.DepthProof
