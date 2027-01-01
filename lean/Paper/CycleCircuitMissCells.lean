import Paper.CycleCircuitMissAxis

/-!
# Locating a missed shell relative to the clipped core

For a center's own miss one can choose either side in each direction,
as long as the chosen side exists. For a neighbor's miss the wall facing
the center gives the stronger normal clearance needed for a single segment.
-/

set_option autoImplicit false
namespace Paper.DepthGeometry.MissGrid
open FinalLayer Finset
open Paper.ShellJoint (fullShell)
noncomputable section

variable {N K j a u z L ℓ d U : ℕ} {v w : Point} {S : Finset Point}

theorem own_cell (hN : 2 ≤ N) (hu : u < N) (ha : 0 < a) (hj : 2*a < j)
    (hK : 2*a < K) :
    ∃ c < N*K, lowerCell K u j + 1 ≤ c ∧ c+1+1 ≤ upperCell N K u j ∧
      axisDist K u c = 2*a := by
  rcases Nat.eq_zero_or_pos u with hu' | hu'
  · subst u
    have := Nat.mul_le_mul_right K hN
    refine ⟨K+2*a-1, ?_⟩
    simp only [lowerCell,upperCell,axisDist,zero_mul, zero_add, one_mul]
    omega
  · have hleft := Nat.mul_le_mul_right K (show 1 ≤ u from hu')
    have hright := Nat.mul_le_mul_right K (show u+1 ≤ N from hu)
    rw [one_mul] at hleft
    rw [Nat.succ_mul] at hright
    refine ⟨u*K-2*a, ?_⟩
    simp only [lowerCell,upperCell,axisDist,Nat.succ_mul]
    omega

theorem neighbor_cell (hu : u < N) (hz : z < N) (ha : 0 < a)
    (hK : j+2*a ≤ K) (hadj : u+1 = z ∨ z+1 = u) :
    ∃ c < N*K, lowerCell K u j + j ≤ c ∧ c+1+j ≤ upperCell N K u j ∧
      axisDist K z c = 2*a := by
  rcases hadj with rfl | rfl
  · have hright := Nat.mul_le_mul_right K (show u+1+1 ≤ N from hz)
    simp only [Nat.succ_mul] at hright
    refine ⟨(u+1)*K-2*a, ?_⟩
    simp only [lowerCell,upperCell,axisDist,Nat.succ_mul]
    omega
  · have hright := Nat.mul_le_mul_right K (show z+1+1 ≤ N from hu)
    simp only [Nat.succ_mul] at hright
    refine ⟨(z+1)*K+2*a-1, ?_⟩
    simp only [lowerCell,upperCell,axisDist,Nat.succ_mul]
    omega

theorem neighbor_orientation (hs : side v w) (hne : w ≠ v) :
    ∃ b : Bool, coord b v = coord b w ∧
      (coord (!b) v+1 = coord (!b) w ∨ coord (!b) w+1 = coord (!b) v) := by
  simp only [side,touch] at hs
  rw [Ne, Prod.ext_iff] at hne
  rcases hs.2 with h | h
  · refine ⟨true, h, ?_⟩
    change v.2+1 = w.2 ∨ w.2+1 = v.2
    omega
  · refine ⟨false, h, ?_⟩
    change v.1+1 = w.1 ∨ w.1+1 = v.1
    omega

theorem own_miss (P : Partition L (N*K) ℓ)
    (hℓ : 2*(d/2+1) < ℓ) (hN : 2 ≤ N) (hv : v ∈ grid N)
    (ha : 0 < a) (hj : 2*a < j) (hK : 2*a < K) (hdj : d ≤ j*ℓ)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P v a ∧ Reach (fun _ => d/2+1) p q)
    (hU : U ≤ 2*(K*ℓ)) :
    Miss (core L d (region P v j)) S U := by
  have hkp : 0 < K := by omega
  have hlp : 0 < ℓ := by omega
  have hzero (b : Bool) : ∃ x, ZeroSegment (core L d (region P v j)) S b
      (firstSite P v b) (lastSite P v b) x := by
    obtain ⟨c,hc,hl,hu,hc'⟩ := own_cell hN (coord_lt (!b) hv) ha hj hK
    obtain ⟨h₁,h₂⟩ := wall_buffer P (!b) hkp hℓ hv (by decide : 0 < 1) hl hu
    refine ⟨_, wall_segment P hkp hℓ hv ha b rfl hc hc' hr hdj (Box.mem_axis.mpr ?_)⟩
    omega
  obtain ⟨x,hx⟩ := hzero true
  obtain ⟨y,hy⟩ := hzero false
  apply Miss.own hx hy
  have := span_length P hkp hlp hv true
  have := span_length P hkp hlp hv false
  omega

theorem neighbor_miss (P : Partition L (N*K) ℓ)
    (hℓ : 2*(d/2+1) < ℓ) (hv : v ∈ grid N) (hw : w ∈ grid N)
    (ha : 0 < a) (hj : 0 < j) (hK : j+2*a ≤ K) (hdj : d ≤ j*ℓ)
    (hs : side v w) (hne : w ≠ v)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q)
    (hU₁ : U ≤ 2*(K*ℓ)) (hU₂ : U ≤ K*ℓ + 2*(j*ℓ-d))
    (hU₃ : U ≤ K*ℓ + (j*ℓ-d) + outerBuffer L d ℓ j (region P v j)) :
    Miss (core L d (region P v j)) S U := by
  have hkp : 0 < K := by omega
  have hlp : 0 < ℓ := by omega
  obtain ⟨b,he,hadj⟩ := neighbor_orientation hs hne
  obtain ⟨c,hc,hl,hu,hc'⟩ :=
    neighbor_cell (coord_lt (!b) hv) (coord_lt (!b) hw) ha hK hadj
  obtain ⟨h₁,h₂⟩ := wall_buffer P (!b) hkp hℓ hv hj hl hu
  have hz := wall_segment P hkp hℓ hv ha b he hc hc' hr hdj
    (Box.mem_axis.mpr (by omega))
  obtain ⟨ht₁,ht₂⟩ := span_buffer P hkp hlp hv b hdj
  exact Miss.neighbor hz (span_length P hkp hlp hv b) (Nat.mul_pos hkp hlp)
    (h₁.trans (Nat.le_succ _)) (h₂.trans (Nat.le_succ _)) ht₁ ht₂ hU₁ hU₂ hU₃

end
end Paper.DepthGeometry.MissGrid
