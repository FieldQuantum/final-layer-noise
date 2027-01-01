import Paper.ArxivLocalInterfaceExchange

/-!
# Component exchange for computational measurements at every depth

SM 452 and 469–486. A weight on ordered pairs is allowed if it is
invariant under replacing the pair by one with the same union.
No final rotation, Haar average or four-layer lower bound is needed.
-/
set_option autoImplicit false
namespace Paper.NewLocal
open Finset FinalLayer
open Paper.Circuit Paper.CycleCircuit
open Paper.CycleCircuit.Reveal (determinant scaled)
open Paper.CycleCircuit.WalshCost (D exterior unionWeight)
open Paper.Sampler (marginalDist)
open Paper.RouteRectangles (location)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {F M : Finset (Site L)} {i j : ↥M}

/-- At least two rows of blocks force positive depth and positive width.
On a single block one side of a separated pair must be empty. -/
theorem computational_moments (K : ℕ) (M : Finset (Site L)) (U : Gates σ L d) :
    LocalMoments (fun x : ↥M => location L d K x.val)
      (walsh (marginalDist (born σ L d U) M)) := by
  rw [show marginalDist (born σ L d U) M = ShellCut.marginal σ L d M U from
    funext (GroupCost.sampler_eq_marginal M U)]
  by_cases hN : 2 ≤ ReviewSlide.count L d K
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
      rintro rfl
      simp [ReviewSlide.count] at hN)
    have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
      rintro rfl
      simp [ReviewSlide.count] at hN)
    simp only [location, if_pos hN]
    exact RouteRectangles.local_moments hd hK (by omega) M U
  have h0 : walsh (ShellCut.marginal σ L d M U) ∅ = 1 := by
    simpa [walsh, character] using ShellCut.marginal_sum σ L d M U
  intro A B hsep
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [empty_union, h0, one_mul]
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [union_empty, h0, mul_one]
  exact (hsep x hx y hy (by simp [location, hN, touch])).elim

/-- The SM hypothesis on the ordered weight given explicitly, pointwise
for every gate choice and exterior record including records of zero mass. -/
theorem computational_exchange (K : ℕ) (U : Gates σ L d)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool) (g : SupportPair ↥M → ℝ)
    (hsame : ∀ p q, occupied p = occupied q → g p = g q)
    (hone : let block := fun x : ↥M => location L d K x.val
       ∀ p, block i ∈ (occupied p).image block → block j ∈ (occupied p).image block →
         linked touch ((occupied p).image block) (block i) (block j) → g p = 1) :
    let p := born σ L d U
    D (exterior (walsh (marginalDist p M)) (Sampler.restrict M (Sampler.pad F z)) i j)
      i j g = determinant (scaled p F i.val j.val z) := by
  let h : Finset ↥M → ℝ := fun A => g (A, ∅)
  have he : g = unionWeight h := by
    funext p
    exact hsame p (occupied p, ∅) (by simp [occupied])
  rw [he]
  refine ReviewBandchain.exchange_record _ hM hij hi hj z h (computational_moments K M U) ?_
  intro A
  simpa only [occupied, union_empty] using hone (A, ∅)

end
end Paper.NewLocal
