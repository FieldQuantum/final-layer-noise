import Paper.LiteralScale
import Paper.CycleCircuitOrder
import Paper.CycleCircuitPrior
import Paper.RouteRevealDistance

/-!
# arXiv S9. From the aligned shells to the row sampler

The last paragraph of S9 uses a physical side threshold of sixteen group
widths. The cell grid condition already implies it. This file keeps the
integer threshold, the final matching phase and the physical reveal distance
explicit when passing the joint shell estimate to both comparisons.
-/

set_option autoImplicit false
namespace Paper.NewDepth
open Real Finset FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ShellTransfer
open Paper.DepthGeometry (Cyclic)
open Paper.GroupOrder (blockSites blockSites_card_bounds grid_bounds)
noncomputable section

variable {d L : ℕ} {σ : ℕ → Fin 4}

/-- First side length with enough whole triples for the aligned construction. -/
def cutoff (d : ℕ) : ℕ := 3*cells d*(ell d+1)*(ell d+1)

theorem side_positive (hd : 550 ≤ d) : 1 ≤ groupSide d := by
  have := cells_lower hd
  unfold groupSide
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- Once the remainder of the cell grid fits, sixteen group widths fit too. -/
theorem covers_bands (hd : 550 ≤ d) : 16*groupSide d ≤ cutoff d := by
  have := ell_lower hd
  have h : 16*(ell d+3) ≤ (ell d+1)*(ell d+1) :=
    (show 16*(ell d+3) ≤ 32*(ell d+1) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  unfold groupSide cutoff
  calc
    _ = 3*cells d*(16*(ell d+3)) := by ring
    _ ≤ 3*cells d*((ell d+1)*(ell d+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Both size exclusions in the arXiv text are exactly one initial interval. -/
theorem excluded_iff (hd : 550 ≤ d) :
    (blocks L d < 3*(ell d+1) ∨ L < 16*groupSide d) ↔ L < cutoff d := by
  constructor
  · exact fun h => lt_of_not_ge fun hL =>
      h.elim (not_lt.mpr (enough_blocks hd hL)) (not_lt.mpr ((covers_bands hd).trans hL))
  · intro h
    left
    by_contra! hn
    obtain ⟨hk,_⟩ := size_bounds hd hn
    apply not_le.mpr h
    unfold cutoff
    rw [show 3*cells d*(ell d+1)*(ell d+1) = 3*(ell d+1)*cells d*(ell d+1) by ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)).trans hk

theorem excluded_finite (hd : 550 ≤ d) :
    {L : ℕ | blocks L d < 3*(ell d+1) ∨ L < 16*groupSide d}.Finite := by
  exact (Set.finite_Iio (cutoff d)).subset (fun _ h => (excluded_iff hd).mp h)

/-- Both thresholds below count physical rows along one lattice side. -/
theorem cutoff_at_550 :
    cutoff 550 = 967450730400 ∧ 16*groupSide 550 = 11735539200 := by decide

/-- The same physical tiling supports either axis of unread witnesses, all
conditioning sets, and both reveal orders. The distances use site coordinates
before grouping, so the sampler need not extend its window. -/
theorem geometry (hσ : Cyclic σ) (hd : 550 ≤ d) (hL : cutoff d ≤ L) :
    16*groupSide d ≤ L ∧
    ∃ T : Tiling L d, NoSplit T (σ (d-1)) ∧
      let G := asPartition hd T
      L ≤ groupSide d * groups L d ∧
      (∀ p ∈ grid (groups L d), 1 ≤ (blockSites G p).card ∧
        (blockSites G p).card ≤ (groupSide d)^2) ∧
      (∀ i j : Site L, ∀ w : ℕ, w+1 ≤ WholeCost.radius i j →
        w+1 ≤ groupSide d * (RouteReveal.separation G i j+1)) ∧
      GroupCost.SharpPairEstimate σ G d (beta (DepthProof.scale d)) := by
  have he := mt (excluded_iff hd).mp (not_lt.mpr hL)
  obtain ⟨hn,hw⟩ := not_or.mp he
  obtain ⟨T,hT⟩ := partition_exists hd (le_of_not_gt hn) (σ (d-1))
  let G := asPartition hd T
  exact ⟨le_of_not_gt hw,T,hT,(grid_bounds G).2,
    fun _ hp => blockSites_card_bounds G hp,
    fun i j _ h => h.trans (RouteReveal.radius_le G i j),
    LiteralScale.sharp_pair hσ hd (by omega) T hT⟩

/-- The comparison rate is chosen before the side, schedule, tiling, block
and exterior losses. Every whole group is admissible for that one choice. -/
theorem uniform_loss (hd : 550 ≤ d) {r : ℝ}
    (hr : exp (-beta (DepthProof.scale d)) < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (σ : ℕ → Fin 4) (L : ℕ), Cyclic σ → cutoff d ≤ L →
    ∀ (T : Tiling L d) (p : Point), p ∈ grid (groups L d) →
    ∀ (W : Site L → Gate Qubit) (B Y E : Finset (Site L)) (i : Site L),
    let V := blockSites (asPartition hd T) p
    Disjoint Y B → i ∉ Y → V ⊆ Y \ E →
    (∑ v ∈ V, specialSpin σ L d W B (Y \ insert v E) i) / (V.card : ℝ) ≤
      (1-η)*specialSpin σ L d W B (Y \ E) i +
        η/r*specialSpin σ L d W B (Y \ (E ∪ V)) i := by
  have hs := side_positive hd
  have hm : 0 < (groupSide d)^2 := pow_pos hs _
  obtain ⟨η,hη,hη',hu⟩ := uniform_special_prior_loss hm ((exp_pos _).trans hr) hr'
  refine ⟨η,hη,hη',?_⟩
  intro σ L hσ hL T p hp W B Y E i V hY hi hV
  have hw := (covers_bands hd).trans hL
  obtain ⟨ha,hb⟩ := blockSites_card_bounds (asPartition hd T) hp
  exact hu σ L d W B Y E V i hσ (by omega) (by omega) hY hi hV ha hb

/-- The integer cutoff is used only for the large-grid proof. The physical
sampling bound includes all positive side lengths with the same constants. -/
theorem uniform_scale (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → GroupAssembly.Scale σ d C c := by
  have hβ : 1 ≤ beta (DepthProof.scale d) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  have hm : 12*groupSide d ≤ cutoff d := by have := covers_bands hd; omega
  obtain ⟨_,C,c,_,_,_,_,hC,hc,_,H⟩ :=
    LiteralScale.of_pairs (side_positive hd) hβ (cutoff d) hm
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ
  refine H hσ (by omega) ?_
  intro L hL
  obtain ⟨_,T,_,_,_,_,hpair⟩ := geometry hσ hd hL
  exact ⟨groups L d,asPartition hd T,hpair⟩

/-- Depth counts individual matchings. The permutation and last phase are
independently quantified after the choice of the two error constants. -/
theorem ending_scale (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (perm : Equiv.Perm (Fin 4)) (e : Fin 4),
      GroupAssembly.Scale (ending perm e d) d C c ∧
      ∀ L : ℕ, ((List.range d).map fun t => matchingEdges L (ending perm e d t)) =
        ((List.range (d-1)).map fun t => matchingEdges L (ending perm e d t)) ++
          [matchingEdges L (perm e)] := by
  obtain ⟨C,c,hC,hc,H⟩ := uniform_scale hd
  exact ⟨C,c,hC,hc,fun perm e =>
    ⟨H (ending_cyclic perm e d),ending_layer perm e (by omega)⟩⟩

end
end Paper.NewDepth
