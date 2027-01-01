import Paper.ReviewBandchainCost
import Paper.ReviewTensorlocalReveal
import Paper.RouteRectanglesLattice

/-!
# SM S3, conditional bit shifts and component exchange (lines 401–491)

Work on the measured marginal M = F ∪ {i,j}. The multiplier in the
exchange lemma may be any real function of the union of the two Walsh
supports. The identity holds before averaging, for every cyclic schedule
and fixed product basis, including the single-block convention.
-/

set_option autoImplicit false
namespace Paper.ArxivLocalInterface
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CircuitDisintegration (unifBool integral_unifBool)
open Paper.CycleCircuit.Reveal (joint determinant scaled)
open Paper.CycleCircuit.WalshCost (D exterior unionWeight lawMean)
open Paper.Sampler (marginalDist marginalOn condBitOn)
open Paper.RouteRectangles (Lcost Lcost_eq location)
open scoped Classical
noncomputable section

/-- SM 446–449. The realized bit is b = x j. Positivity of the post-reveal
record also ensures positivity of the original record. -/
theorem signed_shift {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}
    (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool)
    (hb : 0 < marginalOn p (insert j F) x) :
    condBitOn p (insert j F) i x true - condBitOn p F i x true =
      (if x j then 1 else -1) * determinant (joint p F i j x) /
        (marginalOn p (insert j F) x * marginalOn p F x) := by
  have hcol := Sampler.marginalOn_mul_condBitOn hp F j x
  have hm : 0 < marginalOn p F x := by
    refine (Sampler.marginalOn_nonneg hp _ _).lt_of_ne ?_
    intro hz
    rw [← hz, zero_mul] at hcol
    exact hb.ne hcol
  obtain ⟨h, hc⟩ := Methods.signed_bit hp F i j x hm
  rw [hc, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hm.ne')] at h
  rw [eq_div_iff (mul_pos hb hm).ne', ← h, ← hcol]
  ring

variable {σ : ℕ → Fin 4} {L d K : ℕ} {F M : Finset (Site L)} {i j : ↥M}

/-- Local moments for the grouped cells, including N = 1 on small lattices.
In that case separated supports cannot both be nonempty. -/
theorem physical_moments (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hK : 1 ≤ K) (M : Finset (Site L)) (R : Site L → Gate Qubit)
    (S : Index σ L d → SU4) :
    LocalMoments (fun x : ↥M => location L d K x.val)
      (walsh (marginalDist (measurement σ L d R S) M)) := by
  let U : Gates σ L d := fun k => absorbFactor (edges σ L d)
    (edges_touching_nonempty hσ hL hd) R k * embed S k
  have hm : marginalDist (measurement σ L d R S) M = ShellCut.marginal σ L d M U := by
    rw [measurement, state_absorb_singles hσ hL hd]
    exact funext (GroupCost.sampler_eq_marginal M U)
  rw [hm]
  by_cases hN : 2 ≤ ReviewSlide.count L d K
  · simp only [location, if_pos hN]
    exact RouteRectangles.local_moments (by omega) hK (by omega) M U
  have h0 : walsh (ShellCut.marginal σ L d M U) ∅ = 1 := by
    simpa [walsh, character] using ShellCut.marginal_sum σ L d M U
  intro A B h
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [empty_union, h0, one_mul]
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [union_empty, h0, mul_one]
  exact (h x hx y hy (by simp [location, hN, touch])).elim

/-- SM 469–486. For the prescribed partition the weight is one on every
occupied path between the endpoints. No independence of the copies is used. -/
theorem measurement_exchange (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d)
    (hK : 1 ≤ K) (R : Site L → Gate Qubit) (S : Index σ L d → SU4)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool)
    (g : Finset ↥M → ℝ)
    (hg : let block := fun x : ↥M => location L d K x.val
          ∀ A, block i ∈ A.image block → block j ∈ A.image block →
            linked touch (A.image block) (block i) (block j) → g A = 1) :
    let p := measurement σ L d R S
    D (exterior (walsh (marginalDist p M)) (Sampler.restrict M (Sampler.pad F z)) i j)
      i j (unionWeight g) = determinant (scaled p F i.val j.val z) := by
  have hL := size_of_endpoints (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
  exact ReviewBandchain.exchange_record _ hM hij hi hj z g
    (physical_moments hσ hL hd hK M R S) hg

/-- Integrating the two dummy endpoint bits out of the physical cost gives
precisely the uniform law on F. This holds for arbitrary ordered weights. -/
theorem exterior_mean (p : (Site L → Bool) → ℝ) (g : SupportPair ↥M → ℝ)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) :
    lawMean M (fun m z => Real.sqrt |D (exterior m z i j) i j g|) p =
      ∫ z, Real.sqrt |D (exterior (walsh (marginalDist p M))
        (Sampler.restrict M (Sampler.pad F z)) i j) i j g| ∂unifBool ↥F := by
  have he : Local.Plan.subLaw M p = marginalDist p M := by
    funext y
    unfold Local.Plan.subLaw marginalDist marginalOn
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact (Sampler.agreeOn_pad_iff Subset.rfl y x).symm
  rw [lawMean, he]
  exact ReviewBandchain.exterior_average _ g hM hij hi hj

/-- SM 432–444 with the component exchange already made. The bit and spin
bounds apply to any admissible union multiplier on the same physical law. -/
theorem covariance_cost (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d)
    (hK : 1 ≤ K) (R : Site L → Gate Qubit)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F)
    (g : Finset ↥M → ℝ)
    (hg : let block := fun x : ↥M => location L d K x.val
          ∀ A, block i ∈ A.image block → block j ∈ A.image block →
            linked touch (A.image block) (block i) (block j) → g A = 1) :
    specialCov σ L d R F i.val j.val ≤ (1/2:ℝ) * Lcost σ d R M i j (unionWeight g) ∧
    specialDelta σ L d R F i.val j.val ≤ (1/4:ℝ) * Lcost σ d R M i j (unionWeight g) := by
  have hL := size_of_endpoints (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
  have hc : specialCov σ L d R F i.val j.val ≤ (1/2:ℝ) * Lcost σ d R M i j (unionWeight g) := by
    rw [specialCov, Lcost, ← integral_const_mul]
    refine integral_mono (specialCov_transfer hσ hL hd R hj i.val).1
      ((Lcost_eq hσ hL hd R i j (unionWeight g)).1.const_mul _) ?_
    intro S
    dsimp only
    rw [exterior_mean _ _ hM hij hi hj]
    simp_rw [measurement_exchange hσ hd hK R S hM hij hi hj _ g hg]
    rw [integral_unifBool, Fintype.card_coe, one_div (2 ^ F.card : ℝ), ← mul_assoc]
    exact Reveal.scaled_bound (bornProb_nonneg _) _ _ _
  refine ⟨hc, ?_⟩
  rw [specialCov_eq_delta] at hc
  linarith only [hc]

/-- SM 488, subadditivity for arbitrary real ordered multipliers. -/
theorem subadditive (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (i j : ↥M) (g h : SupportPair ↥M → ℝ) :
    Lcost σ d R M i j (g+h) ≤ Lcost σ d R M i j g + Lcost σ d R M i j h := by
  simp only [(Lcost_eq hσ hL hd R i j _).2]
  have hi := WalshCost.root_integrable (RouteRectangles.flip σ d M)
    (RouteRectangles.signs σ d M) i j
  exact WalshCost.subadditivity i j (hi g) (hi h)

/-- SM 488, scaling by an arbitrary scalar costs its absolute square root. -/
theorem homogeneous (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (i j : ↥M) (g : SupportPair ↥M → ℝ) (a : ℝ) :
    Lcost σ d R M i j (a • g) = Real.sqrt |a| * Lcost σ d R M i j g := by
  rw [(Lcost_eq hσ hL hd R i j _).2, (Lcost_eq hσ hL hd R i j _).2]
  exact WalshCost.homogeneity _ _ _ _ _ _ _

end
end Paper.ArxivLocalInterface
