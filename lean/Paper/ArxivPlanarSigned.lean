import Paper.ArxivPlanar
import Paper.RouteRectanglesPair

/-!
# SM S3. Inclusion–exclusion inside the signed determinant

The physical circuit supplies the local moments. Every identity in
this file holds for fixed gate values and a fixed record, without a
joint defect estimate or an averaging hypothesis.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset Real FinalLayer Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit
open Paper.CycleCircuit.WalshCost (D exterior reset unionWeight)
open Paper.ReviewSlide (block)
open Paper.ReviewWhole (allNear near longFlag nearFlag)
open Paper.ShellCut (table marginal)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)} {P : Labels}

/-- G + H - GH. The same union of supports determines both indicators. -/
def weight (d K : ℕ) {M : Finset (Site L)} (i j : ↥M) (P : Labels) : Finset ↥M → ℝ :=
  let R := blockGap (block L d K i.val) (block L d K j.val)
  cover (longFlag R (marks d K)) (nearFlag P (marks d K))

theorem weight_pair (d K : ℕ) (i j : ↥M) (P : Labels) (s : SupportPair ↥M) :
    let B := ArxivBoundaryMark.defects (ReviewSlide.count L d K) K (cells d K s.1) (cells d K s.2)
    let R := blockGap (block L d K i.val) (block L d K j.val)
    let G := truth (largeEvent R) B
    let H := ∏ p ∈ P, truth (hasGroup (near p)) B
    weight d K i j P (occupied s) = G + H - G * H := by
  intro B R G H
  have h : truth (allNear P) B = H := ShellJoint.flag_all P (fun p => hasGroup (near p) B)
  simp only [weight,cover,longFlag,nearFlag,marks_pair]
  rw [← h]

theorem weight_eq_one (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (i j : ↥M) (S : Finset ↥M) (hi : block L d K i.val ∈ blocks d K S)
    (hj : block L d K j.val ∈ blocks d K S)
    (hij : linked touch (blocks d K S) (block L d K i.val) (block L d K j.val)) :
    weight d K i j P S = 1 := by
  simp only [weight,cover,longFlag,nearFlag]
  rcases planar hd hk hn hp hu S hi hj hij with h|h <;> rw [(truth_iff _ _).mpr h] <;> ring

theorem signed_identity (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (i j : ↥M) (U : Gates σ L d) (z : ↥M → Bool) :
    signedSum (table σ L d M (U,z)) i j (weight d K i j P) =
      signedSum (table σ L d M (U,z)) i j (fun _ => 1) :=
  WalshCost.exchange _ _ _ _ (signed_local (RouteRectangles.local_moments hd hk hn M U) z)
    (weight_eq_one hd hk hn hp hu i j)

/-- The paper fixes the endpoint spins to +1 before the expansion. -/
theorem exterior_identity (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (i j : ↥M) (U : Gates σ L d) (z : ↥M → Bool) :
    let m := exterior (walsh (marginal σ L d M U)) z i j
    D m i j (unionWeight (weight d K i j P)) = D m i j (fun _ => 1) :=
  signed_identity hd hk hn hp hu i j U (reset z i j)

/-- Evaluation on the four normalized marginal entries. The factor 16
is the square of the factor 4 in the Walsh inversion for one entry. -/
theorem determinant (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (i j : ↥M) (U : Gates σ L d) (z : ↥M → Bool) :
    let p := marginal σ L d M U
    signedSum (table σ L d M (U,z)) i j (weight d K i j P) =
      16 * det4 (entry p z) (entry p (invertBit z j)) (entry p (invertBit z i))
        (entry p (invertBit (invertBit z i) j)) := by
  intro p
  obtain ⟨ha,hb,hc,he⟩ := four_values p z i j
  rw [signed_identity hd hk hn hp hu,walsh_determinant]
  unfold table
  rw [ha,hb,hc,he]
  unfold det4
  ring

end
end Paper.ArxivPlanar
