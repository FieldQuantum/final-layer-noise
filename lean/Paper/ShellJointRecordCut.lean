import Paper.ShellJointRecordOne
import Paper.DepthGeometryBoundary
import Paper.ShellCutRecord
import Paper.DepthProofForward

/-!
# Simultaneous moments from the physical cut and local record prices

Each stopping radius is at most 0.49 block widths. An axis with an intervening
block then separates the physical rectangles by more than the circuit depth.
The common cut bound therefore applies to all constrained centers together.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real FinalLayer Paper.Circuit Paper.DepthGeometry Paper.DepthProof
open Paper.LocalGeometry Paper.ShellCut
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {P : Partition L (N*K) ℓ}
  {σ : ℕ → Fin 4} {v w x y : Point} {j k : ℕ}

/-- Price per center after conditioning on all the data in its record. -/
def RecordPrice (σ : ℕ → Fin 4) (P : Partition L (N*K) ℓ) (d : ℕ) : Prop :=
  ∀ v ∈ grid N, ∀ A : Finset ℕ, A ⊆ Icc 1 6000 → A.Nonempty →
    ∀ Z, prescribed P v Z → ∀ ξ ∈ records P d v A Z,
    let V := DepthGeometry.region P v ξ.j
    let Astar := eligible P v Z ξ
    let J := idle σ L d V ξ.I Astar
    let es := backward σ L d V ξ.I
    (2:ℝ)^J.card * mass d V.sites Astar J es (allowed P d v A Z ξ) ≤
      exp (scale d * (2100 - 15*(A.card:ℝ)) - 5/100 * (ξ.I.card:ℝ) * ℓ)

private theorem nearby_axes {a b i j : ℕ} (hK : 0 < K)
    (ha : axisDist K a i ≤ 49*K/100) (hb : axisDist K b j ≤ 49*K/100)
    (hd : Nat.dist i j ≤ 1) : a ≤ b+1 ∧ b ≤ a+1 := by
  unfold axisDist at ha hb
  unfold Nat.dist at hd
  constructor
  · by_contra! h
    have ht := Nat.mul_le_mul_right K (show b+1+1 ≤ a from h)
    rw [Nat.succ_mul] at ht
    omega
  · by_contra! h
    have ht := Nat.mul_le_mul_right K (show a+1+1 ≤ b from h)
    rw [Nat.succ_mul] at ht
    omega

theorem regions_separated (hℓ : 0 < ℓ) (hk : 0 < K) (hdℓ : d ≤ ℓ)
    (hv : v ∈ grid N) (hw : w ∈ grid N) (hvx : ¬touch v w)
    (hj : j ≤ 49*K/100) (hkj : k ≤ 49*K/100)
    (hx : x ∈ (DepthGeometry.region P v j).sites)
    (hy : y ∈ (DepthGeometry.region P w k).sites) :
    ∃ b, d < Nat.dist (coord b x) (coord b y) := by
  by_contra! hn
  obtain ⟨hx,h₁⟩ := (mem_region P hℓ hk hv).mp hx
  obtain ⟨hy,h₂⟩ := (mem_region P hℓ hk hw).mp hy
  obtain ⟨ha,hb⟩ := max_le_iff.mp (h₁.trans hj)
  obtain ⟨hc,he⟩ := max_le_iff.mp (h₂.trans hkj)
  have hdist (b : Bool) := P.cell_close hx hy b ((hn b).trans hdℓ)
  obtain ⟨h₃,h₄⟩ := nearby_axes hk ha hc (hdist true)
  exact hvx ⟨h₃,h₄,nearby_axes hk hb he (hdist false)⟩

end
end Paper.ShellJoint
