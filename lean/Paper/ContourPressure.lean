import Paper.ContourPressurePhysical
import Paper.ContourShape
import Paper.ContourWalk
import Paper.DepthGeometryShape
import Paper.DepthGeometryFailures
import Paper.ShellJointRecordDefs

/-!
# Contour pressure for every slice of an S11 record

The catalogue proof uses the actual shape chart. A record can come from
many occupied patterns, but its radius and set of incidences already
determine the shape. The bounds therefore hold for every admitted record
at every layer and for any aligned matching.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open FinalLayer Finset Real Paper.DepthGeometry
open Paper.DepthProof (scale scale_ge)
open Paper.ContourShape (Chart Slice)

noncomputable section

variable {W : Finset Point} {m : Fin 4} {x B ℓ : ℝ} {A P J : ℕ}

theorem pressure_exp (hx : 1 ≤ x) (hB : 0 ≤ B) (hℓ : 1320 ≤ ℓ)
    (hA : (A:ℝ) ≤ 487872000^2*x^4)
    (hP : (P:ℝ) ≤ 4*487872000*x^2 + B*ℓ) (hJ : (J:ℝ) ≤ 4+4*B)
    (chart : Chart W A P J) (hw : island side W) :
    SlicePressure W m x B ℓ :=
  pressure_of_counts hx hB hℓ hA hP hJ hw fun _ hc => ContourWalk.counts chart hc

theorem active_pressure {n : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
    (h : Slice n V I a) (hx : 1 ≤ x) (hn : 1320 ≤ n)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) (m : Fin 4) :
    SlicePressure (active V I a) m x I.card n :=
  active_of_counts h hx hn hV fun _ hc => ContourWalk.counts h.chart hc

section Records

variable {σ : ℕ → Fin 4} {L N K n d j : ℕ} {P : Partition L (N*K) n} {v : Point}

/-- All admissible radii, including a clipped box at a physical edge. -/
theorem region_pressure {I : Finset Incidence}
    (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : n = (12*d+4)/5) (hK : K = 140*n)
    (hv : v ∈ grid N) (hu : j ≤ 49*K/100) (hI : I ⊆ incidences P v j)
    (t : ℕ) (m : Fin 4) :
    SlicePressure (active (region P v j) I (remaining σ d t)) m (scale d) I.card n :=
  active_pressure (contour_slice hσ hd (by omega) (by omega) hv hI t)
    (scale_ge hd) (by omega) (region_upper P hd hn hK hv hu) m

/-- A witness of membership in the finite record family provides all the
remaining geometric hypotheses, irrespective of its interior support. -/
theorem record_pressure {A : Finset ℕ} {Z : Finset Point} {ξ : Record}
    (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : n = (12*d+4)/5) (hK : K = 140*n)
    (hv : v ∈ grid N) (hξ : ξ ∈ ShellJoint.records P d v A Z)
    (t : ℕ) (m : Fin 4) :
    SlicePressure (active (region P v ξ.j) ξ.I (remaining σ d t)) m (scale d) ξ.I.card n := by
  obtain ⟨X,_,_,_,_,hj,he⟩ := ShellJoint.mem_records.mp hξ
  have hI := record_incidence_sub P (by omega) (by omega) hv X ξ.j
  rw [he] at hI
  intro a
  exact region_pressure hσ hd hn hK hv hj.2.1 hI t m

end Records

end
end Paper.ContourPressure
