import Paper.CycleCircuitMissCells
import Paper.DepthGeometryCap

/-!
# The zero-label test on the actual clipped core in S11

Each one at the slice has a possible output outside the specified missed
shell. The resulting zero segment or segments force the common label to
be zero whenever the number of disagreements is below the perimeter cap.
-/

set_option autoImplicit false
namespace Paper.DepthGeometry
open FinalLayer Finset
open Paper.ShellJoint (fullShell)
noncomputable section

variable {L N K ℓ d j a : ℕ} {v w : Point} {S : Finset Point}

theorem miss_of_reach (P : Partition L (N*K) ℓ)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100)
    (hw : w ∈ grid N) (hadj : w = v ∨ side v w) (ha : a ∈ Icc 1 6000)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q) :
    let V := region P v j
    Miss (core L d V) S (ceilingCap L V) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := cap_core P hd hℓ hK hN hv hj hu
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  have hdj : d ≤ j*ℓ := by
    have := Nat.mul_le_mul_right ℓ (show 1 ≤ j by omega)
    omega
  by_cases he : w = v
  · subst w
    exact MissGrid.own_miss P (by omega) (by omega) hv ha₁ (by omega) (by omega) hdj hr h₁
  · exact MissGrid.neighbor_miss P (by omega) hv hw ha₁ (by omega) (by omega)
      hdj (hadj.resolve_left he) he hr h₁ h₂ h₃

theorem common_zero_of_reach (P : Partition L (N*K) ℓ)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100)
    (hw : w ∈ grid N) (hadj : w = v ∨ side v w) (ha : a ∈ Icc 1 6000)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q)
    (hcuts : disagreements (core L d (region P v j)).sites S < ceilingCap L (region P v j)) :
    Common (core L d (region P v j)) S False :=
  (miss_of_reach P hd hℓ hK hN hv hj hu hw hadj ha hr).common_zero
    (cap_core P hd hℓ hK hN hv hj hu).1 hcuts

end
end Paper.DepthGeometry
