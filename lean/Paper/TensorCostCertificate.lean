import Paper.TensorCostCounters

/-!
# Storage certificate for the sampler and all its subqueries

The certificate is uniform over histories, including impossible ones.
It covers the loaded table, grid and mask scans, coefficient cache,
binary comparison, transfer workspace and the two work counters.
No assumptions on independence or on the conditioning probability are
needed for these storage bounds.
-/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.OracleInput Paper.FinitePrecision Paper.ReadoutSeeds
open Paper.IntegerQuery Paper.TensorChain

variable {L d r b w g u : ℕ} {U : Gates L d} {ls : Table L}

structure GridFits (L d w W : ℕ) : Prop where
  grid : L*L < 2^W
  time : d+1 < 2^W
  slots : d*(L*L) < 2^W
  linear : ∀ i : Site L, i.1.val * L < 2^W ∧ rank i < 2^W
  decode : ∀ i : Fin (L*L), i.val / L < 2^W ∧ i.val % L < 2^W
  window : ∀ i : Site L, i.1.val + w < 2^W
  distances : ∀ i j : Site L, gridDist i j < 2^W
  scans : ∀ T : Finset (Site L), T.card + 1 < 2^W
  cache : ∀ i : Fin (d*(L*L)), ∀ a c : Fin 4, ∀ k : Fin 2,
    i.val*64 + 2*(a.val*4+c.val) + k.val < 2^W
  page : ∀ i : Fin (L*L), ∀ j : Fin 16, 64*(d*(L*L)) + i.val*16 + j.val < 2^W

theorem grid_fits (L d w r b : ℕ) (hw : w ≤ L) : GridFits L d w (digitsIn L d r b) := by
  have hc := cells_bits L d w r b
  have hi := index_room (stripDim L d w) L d
  have hm := table_layout (stripDim L d w) L d
  have hq : L*L < 2^digitsIn L d r b := by omega
  refine ⟨hq, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hs := (address_bound (base := 0) i.1.isLt i.2.isLt le_rfl).2
    unfold rank
    omega
  · intro i
    exact ⟨(Nat.div_le_self _ _).trans_lt (i.isLt.trans hq),
      (Nat.mod_le _ _).trans_lt (i.isLt.trans hq)⟩
  · intro i
    omega
  · intro i j
    unfold gridDist
    omega
  · intro T
    have ht : T.card ≤ L*L := by simpa [Site] using card_le_univ T
    omega
  · intro i a c k
    omega
  · intro i j
    omega

structure SamplerFits (ls : Table L) (d r w b : ℕ) : Prop where
  input : TableBounds ls d r
  table : ∀ k ∈ ls.flatten, ∀ a c, mag (asGI (k.2.2 a c)) < 2^digitsIn L d r b
  addresses : GridFits L d w (digitsIn L d r b)
  storage : cells (stripDim L d w) L d + 64*wordBudget L d w < 2^digitsIn L d r b
  threshold : 2^b < 2^digitsIn L d r b
  events : ∀ T i x s,
    let A := context T w i
    let tab := cone ls A i
    EventFits tab.get A w i x s r b
  comparisons : ∀ T i x (word : Fin (2^b)),
    TossFits b (event ls T w i x false).1 (event ls T w i x true).1 word
      (eventBits L d r + b + 2)
  scratch : 2*digitsIn L d r b + 5 < width L d r b
  wordCount : wordBudget L d w < 2^digitsIn L d r b
  bitCount : LabelWords.budget (stripDim L d w) L d r b < 2^width L d r b

theorem sampler_fits (h : TableBounds ls d r) (hw : w ≤ L) (b : ℕ) :
    SamplerFits ls d r w b := by
  have hc := coefficient_room L d r b
  have hb := magnitude_room L d r b
  refine ⟨h, fun k hk a c => (h.values k hk a c).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega)), grid_fits _ _ _ _ _ hw,
    cells_bits _ _ _ _ _, Nat.pow_lt_pow_right (by decide) (by omega),
    fun T i x s => (h.selected _ _).event _ _ _ _ _ _ hw,
    fun T i x word => toss_size word (h.event_size T hw i x false)
      (h.event_size T hw i x true), digits_margin _ _ _ _, counter_room _ _ _ _ _,
    labels_budget_bits _ _ _ _ _⟩

theorem from_input_certificate {z : Input L d} (h : Answers U r z) (hw : w ≤ L)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    let W := digitsIn L d r b
    SamplerFits (stage z).1 d r w b ∧
    (∀ k a c, mag (asGI (z k a c)) < 2^W) ∧
    (circuitEdges L d).length < 2^W ∧
    g < 2^W ∧ u < 2^W ∧
    ∀ seed : Seed L b,
      (bitFromInput r z w g u seed).1 = simulate (build z) w g u seed ∧
      (bitFromInput r z w g u seed).2 ≤ sampleBudget (stripDim L d w) L d r b ∧
      (bitFromInput r z w g u seed).2 < 2^width L d r b := by
  have hs := sampler_fits (table_bounds (stage_accurate h)) hw b
  have hc := coefficient_room L d r b
  refine ⟨hs, ?_, (GatePrecision.gate_count L d).trans_lt hs.addresses.slots,
    hg.trans_lt hs.threshold, hu.trans_lt hs.threshold, ?_⟩
  · intro k a c
    exact ((h k).size a c).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro seed
    obtain ⟨he,ht⟩ := from_input_cost h w hw hg hu seed
    exact ⟨he, ht, ht.trans_lt ((Nat.le_add_right _ _).trans_lt hs.bitCount)⟩

theorem labels_certificate (h : Accurate U r ls) (hw : w ≤ L)
    (counts : Site L → LabelWords.Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) :
    SamplerFits ls d r w b ∧
    (∀ i (S : Finset LabelWords.Label), ∑ t ∈ S, counts i t < 2^digitsIn L d r b) ∧
    ∀ seed : Seed L b,
      (binaryLabels (digitsIn L d r b) ls w counts seed).1 = LabelWords.simulate ls w counts seed ∧
      (binaryLabels (digitsIn L d r b) ls w counts seed).2 ≤
        LabelWords.budget (stripDim L d w) L d r b ∧
      (binaryLabels (digitsIn L d r b) ls w counts seed).2 < 2^width L d r b := by
  have hs := sampler_fits (table_bounds h) hw b
  refine ⟨hs, ?_, ?_⟩
  · intro i S
    apply lt_of_le_of_lt _ hs.threshold
    rw [← htot i]
    exact sum_le_sum_of_subset (subset_univ S)
  · intro seed
    have ht := binaryLabels_cost h hw counts htot seed
    exact ⟨binaryLabels_eq h hw counts htot seed, ht, ht.trans_lt hs.bitCount⟩

end Paper.TensorCost
