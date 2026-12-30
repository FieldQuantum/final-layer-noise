import Paper.ReviewBandchainKernel
import Paper.BandChainRounding

/-!
# SM S3, lines 326–357. Born prefixes of the moving-window hybrids

The step index here is a physical row-major rank. A lost site leaves the
hybrid unchanged. The suffix may use any normalized window rule, including
a rounded kernel. Its law is needed even on prefixes of zero Born mass.
-/

set_option autoImplicit false
namespace Paper.ArxivReveal
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.BandChain
open Paper.ReviewBandchain
noncomputable section

variable {L t : ℕ} {p : (Site L → Bool) → ℝ}
  {T : Finset (Site L)} {i : Site L}

/-- Exact prefix marginal of the hybrid, for every prefix record. -/
theorem hybrid_prefix (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (T : Finset (Site L)) (w : ℕ) (ht : t ≤ L*L) :
    let H := T ∩ prefixSites L t
    ∀ u : ↥H → Bool,
      (∑ z, if Sampler.restrict H (pad T z) = u then q.hybrid p T w t z else 0) =
        marginalDist p H u := by
  intro H u
  have h : H ⊆ T := inter_subset_left
  calc
    _ = marginalDist p H u * records T (fun x =>
        if Sampler.restrict H x = u then factors (T \ H) (rule q T w) x else 0) := by
      rw [records,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hu : Sampler.restrict H (pad T z) = u
      · have ha : agreeOn H (pad H u) (pad T z) :=
          (agreeOn_pad_iff Subset.rfl _ _).mpr (congrFun hu)
        rw [if_pos hu,if_pos hu,hybrid_split hp hs q T w ht,marginalDist,
          marginalOn_congr ha]
      · rw [if_neg hu,if_neg hu,mul_zero]
    _ = _ := by rw [suffix_normalized q h w u,mul_one]

/-- A null prefix kills both adjacent hybrid masses pointwise, whatever
the current and later window transitions choose on that prefix. -/
theorem null_prefix (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (w : ℕ) (ht : t < L*L) (z : ↥T → Bool)
    (hz : marginalOn p (T ∩ prefixSites L t) (pad T z) = 0) :
    q.hybrid p T w t z = 0 ∧ q.hybrid p T w (t+1) z = 0 := by
  have h : T ∩ prefixSites L t ⊆ T ∩ prefixSites L (t+1) := by
    rw [prefixSites_succ ht]
    exact inter_subset_inter Subset.rfl (subset_insert _ _)
  have hz' := le_antisymm ((marginal_antitone hp h (pad T z)).trans_eq hz)
    (marginalOn_nonneg hp _ _)
  rw [hybrid_split hp hs q T w ht.le,hybrid_split hp hs q T w ht,hz,hz',zero_mul,zero_mul]
  exact ⟨rfl,rfl⟩

/-- A record-dependent statistic can be averaged on positive records
without any full-support assumption on the original law. -/
theorem positive_records {V : Type} [Fintype V] [DecidableEq V] {P : (V → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ P x) {H : Finset V} {f : (V → Bool) → ℝ} (hf : Reads H f) :
    (∑ z ∈ univ.filter (fun z => 0 < marginalDist P H z),
      marginalDist P H z * f (pad H z)) = ∑ x, P x * f x := by
  refine Eq.trans ?_ (records_marginal P H hf)
  apply sum_subset (filter_subset _ _)
  intro z hz hn
  have h := not_lt.mp (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
  exact mul_eq_zero_of_left (le_antisymm h (marginalOn_nonneg hp _ _)) _

/-- The final prefix sum in SM 349, expressed in bit units and restricted
to positive prefixes. The exact window rule gives Δᵢ/2. -/
theorem prefix_cost (hp : ∀ x, 0 ≤ p x) (q : WindowRule L) (w : ℕ) (hi : i ∈ T) :
    let H := T ∩ pastOf i
    let B := retainedWindow T w i
    q.delta p T w i / 2 =
      ∑ u ∈ univ.filter (fun u => 0 < marginalDist p H u), marginalDist p H u *
        |condBitOn p H i (pad H u) true - q.kernel B i (pad H u) true| := by
  intro H B
  have hB : B ⊆ H := inter_subset_inter Subset.rfl (windowOf_subset_pastOf w i)
  have hr : Reads H (fun x => |condBitOn p H i x true - q.kernel B i x true|) := by
    intro x y h
    have h' : agreeOn B x y := fun v hv => h v (hB hv)
    dsimp only
    rw [condBitOn_congr h,q.kernel_congr h']
  rw [positive_records hp hr,WindowRule.delta,if_pos hi,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_div_assoc]
  exact congrArg (p x * ·)
    ((tv_bit (condFalseOn p H i x) (q.prob B i x)).symm.trans (binary_tv _ _))

/-- The hybrid step for an implementation equals the actual average over
the exact prefix distribution, including when the implementation rounds. -/
theorem step (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L) (w : ℕ)
    (ht : t < L*L) (hi : rowMajor L ⟨t,ht⟩ ∈ T) :
    let i := rowMajor L ⟨t,ht⟩
    let H := T ∩ pastOf i
    let B := retainedWindow T w i
    tv (q.hybrid p T w (t+1)) (q.hybrid p T w t) =
      ∑ u ∈ univ.filter (fun u => 0 < marginalDist p H u), marginalDist p H u *
        |condBitOn p H i (pad H u) true - q.kernel B i (pad H u) true| :=
  (window_hybrid_tv hp hs q T w ht).trans (prefix_cost hp q w hi)

end
end Paper.ArxivReveal
