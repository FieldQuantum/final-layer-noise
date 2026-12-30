import Paper.CoarseGrid
import Paper.LocalEstimateConcrete
import Paper.Sampler
import BandNoiseAudit

/-!
# Complete block rows outside a band and its preceding window

Indices are zero based. The endpoints below group exactly the same consecutive
cells as `CoarseGrid.blockOf`. The upper window boundary can cut only one
earlier band, so the cover estimate has slack of two block heights in total.
-/

set_option autoImplicit false

namespace Paper.BandGeometry

open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
noncomputable section

/-- SM's upper bound D on a block side. -/
def side (d : ℕ) : ℕ := 40 * d * K_of_d d

/-- First physical row of block row k, also defined at the exclusive endpoint N. -/
def rowStart (L d k : ℕ) : ℕ :=
  axisStart L (N_of_Ld L d * K_of_d d) (k * K_of_d d)

/-- Complete past rows in Y, above the clipped window. -/
def pastRows (L d w k : ℕ) : Finset ℕ :=
  (range k).filter fun j => rowStart L d (j + 1) ≤ rowStart L d k - w

/-- All complete rows outside the current band and the preceding w physical rows. -/
def outsideRows (L d w k : ℕ) : Finset ℕ :=
  pastRows L d w k ∪ Ico (k + 1) (N_of_Ld L d)

variable {L d w k : ℕ}

theorem side_pos (hd : 1 ≤ d) : 1 ≤ side d :=
  Nat.mul_pos (Nat.mul_pos (by decide) hd) (K_of_d_pos hd)

theorem grid_nonempty (hd : 1 ≤ d) (hbig : 12 * side d ≤ L) : 1 ≤ N_of_Ld L d := by
  unfold N_of_Ld
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) hd) (K_of_d_pos hd))]
  have h : 20 * d * K_of_d d ≤ side d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d (by decide))
  omega

theorem rowStart_mono {a b : ℕ} (h : a ≤ b) : rowStart L d a ≤ rowStart L d b :=
  axisStart_mono (Nat.mul_le_mul_right _ h)

theorem rowStart_end (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    rowStart L d (N_of_Ld L d) = L :=
  axisStart_end (Nat.mul_pos hN (K_of_d_pos hd))

theorem rowStart_gap (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {a b : ℕ} (h : a ≤ b) :
    rowStart L d b ≤ rowStart L d a + side d * (b - a) := by
  have hgap := axisStart_gap_le (L := L) (M := N_of_Ld L d * K_of_d d)
    (Nat.mul_le_mul_right (K_of_d d) h)
  have hbound : rowStart L d b - rowStart L d a ≤ side d * (b - a) := by
    refine (hgap.trans (Nat.mul_le_mul_left _ (cell_width_bounds hd hN).2)).trans_eq ?_
    rw [← Nat.sub_mul]
    unfold side
    ring
  omega

theorem rowStart_le (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (j : ℕ) :
    rowStart L d j ≤ side d * j := by
  have hzero : rowStart L d 0 = 0 := by simp [rowStart, axisStart_zero]
  simpa only [hzero, Nat.zero_add, Nat.sub_zero] using rowStart_gap hd hN (Nat.zero_le j)

/-- A physical site's actual block row contains its physical row coordinate. -/
theorem site_row_interval (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (x : Site L) :
    rowStart L d (blockOf L d x).1 ≤ x.1.val ∧
    x.1.val < rowStart L d ((blockOf L d x).1 + 1) := by
  have hK : 0 < K_of_d d := K_of_d_pos hd
  have hq : 0 < L / (N_of_Ld L d * K_of_d d) := by
    have := (cell_width_bounds hd hN).1
    omega
  have hs := axisIndex_spec (Nat.mul_pos hN hK) hq x.1.isLt
  let c := (cellOf L d x).1
  have hhi : c + 1 ≤ (c / K_of_d d + 1) * K_of_d d :=
    (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
  exact ⟨(axisStart_mono (Nat.div_mul_le_self c (K_of_d d))).trans hs.1,
    hs.2.trans_le (axisStart_mono hhi)⟩

theorem outsideRows_card (L d w k : ℕ) :
    (outsideRows L d w k).card = (pastRows L d w k).card + (N_of_Ld L d - (k + 1)) := by
  have hdis : Disjoint (pastRows L d w k) (Ico (k + 1) (N_of_Ld L d)) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    have := mem_range.mp (mem_filter.mp hj).1
    have := (mem_Ico.mp hj').1
    omega
  rw [outsideRows, card_union_of_disjoint hdis, Nat.card_Ico]

/-- Every counted row consists of whole blocks disjoint from any conditioning
set supported on the band and its preceding window. -/
theorem outsideRows_disjoint (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {S : Finset (Site L)} (hS : ∀ x ∈ S, rowStart L d k - w ≤ x.1.val ∧
      x.1.val < rowStart L d (k + 1))
    {j : ℕ} (hj : j ∈ outsideRows L d w k) (c : ℕ) :
    Disjoint (blockSites L d (j, c)) S := by
  refine disjoint_left.mpr fun x hx hxS => ?_
  have hi := site_row_interval hd hN x
  have heq : (blockOf L d x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
  rw [heq] at hi
  rcases mem_union.mp hj with hp | hf
  · exact not_le_of_gt (hi.2.trans_le (mem_filter.mp hp).2) (hS x hxS).1
  · exact not_le_of_gt (hS x hxS).2 ((rowStart_mono (mem_Ico.mp hf).1).trans hi.1)

/-- The clipped window can remove at most one partial past block row. -/
theorem past_cover (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w k : ℕ) :
    rowStart L d k ≤ side d * (pastRows L d w k).card + w + side d := by
  let b := (pastRows L d w k).card
  have hcut : rowStart L d k - w ≤ rowStart L d (b + 1) := by
    by_cases hb : k ≤ b + 1
    · exact (Nat.sub_le _ _).trans (rowStart_mono hb)
    by_contra! hlt
    have hsub : range (b + 1) ⊆ pastRows L d w k := by
      intro j hj
      have h := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (rowStart_mono (show j + 1 ≤ b + 1 by omega)).trans hlt.le⟩
    have hcard : b + 1 ≤ b := by simpa only [card_range] using card_le_card hsub
    omega
  have hu := rowStart_le hd hN (b + 1)
  rw [Nat.mul_add, Nat.mul_one] at hu
  change rowStart L d k ≤ side d * b + w + side d
  omega

/-- With M = b + f one has L ≤ D M + w + 2D, including the top and bottom edges. -/
theorem complete_rows_cover (hd : 1 ≤ d) (hk : k < N_of_Ld L d) (w : ℕ) :
    L ≤ side d * (outsideRows L d w k).card + w + 2 * side d := by
  have hN : 1 ≤ N_of_Ld L d := by omega
  have hp := past_cover hd hN w k
  have hc := rowStart_gap hd hN (show k ≤ k + 1 by omega)
  rw [Nat.add_sub_cancel_left, Nat.mul_one] at hc
  have hf := rowStart_gap hd hN (show k + 1 ≤ N_of_Ld L d from hk)
  rw [rowStart_end hd hN] at hf
  rw [outsideRows_card, Nat.mul_add]
  omega

/-- Integer form of M ≥ L/(2D) for each admissible band. -/
theorem complete_rows_lower (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L) :
    L ≤ 2 * side d * (outsideRows L d w k).card := by
  rw [Nat.mul_assoc]
  have := complete_rows_cover hd hk w
  omega

/-- Shape inequalities for the actual grid. In the scalar argument D²
is used as a common majorant for a block's side length and area. -/
theorem physical_rows (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L) :
    (L : ℝ)^2 ≤ (side d : ℝ)^2 * (N_of_Ld L d : ℝ)^2 ∧
    (L : ℝ) ≤ (side d : ℝ)^2 * N_of_Ld L d ∧
    (1 / (2 * (side d : ℝ))) * N_of_Ld L d ≤ ((outsideRows L d w k).card : ℝ) := by
  have hN : 1 ≤ N_of_Ld L d := by omega
  have hwidth := rowStart_le hd hN (N_of_Ld L d)
  rw [rowStart_end hd hN] at hwidth
  have hsize : N_of_Ld L d ≤ L := Nat.div_le_self _ _
  have hcover : L ≤ side d * (outsideRows L d w k).card + w + 3 * side d := by
    have := complete_rows_cover hd hk w
    omega
  apply BandAudit.physical_rows (w := (w : ℝ))
  · exact_mod_cast side_pos hd
  · positivity
  · exact_mod_cast hsize
  · exact_mod_cast hwidth
  · exact_mod_cast hw
  · exact_mod_cast hbig
  · exact_mod_cast hcover

/-- Reindex by the number f of future bands, as in the corner sum. -/
def pastCount (L d w f : ℕ) : ℕ :=
  (pastRows L d w (N_of_Ld L d - (f + 1))).card

theorem pastCount_lower (hd : 1 ≤ d) (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L)
    (f : ℕ) (hf : f < N_of_Ld L d) :
    (1 / (2 * (side d : ℝ))) * N_of_Ld L d ≤ ((f + pastCount L d w f : ℕ) : ℝ) := by
  have hk : N_of_Ld L d - (f + 1) < N_of_Ld L d := by omega
  have h := (physical_rows hd hk hw hbig).2.2
  rw [outsideRows_card, show N_of_Ld L d - (N_of_Ld L d - (f + 1) + 1) = f by omega,
    Nat.add_comm (pastRows _ _ _ _).card] at h
  exact h

/-- BandAudit's scalar sum specialized to n = L², the actual block side
bound, and the complete past rows counted from the physical window. -/
theorem sum_target_bounds {γ a c B : ℝ} (err : ℕ → ℕ → ℝ)
    (hd : 1 ≤ d) (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hc : 0 < c) (hrate : 2 * c * (side d : ℝ)^2 ≤ (1-a) * (1 / (2 * (side d : ℝ))) / 2)
    (hB : 0 ≤ B)
    (he : ∀ f < N_of_Ld L d, ∀ t < N_of_Ld L d,
      err f t ≤ B * BandAudit.capMean a (1-(1-γ)^N_of_Ld L d) (pastCount L d w f) f t w) :
    (∑ f ∈ range (N_of_Ld L d), ∑ t ∈ range (N_of_Ld L d), err f t) ≤
      B * ((N_of_Ld L d : ℝ)^2 * a^w +
        (Real.exp (-c*w) + Real.exp (-c*((L^2 : ℕ)*γ))) *
        (1/(1-Real.exp (-(1-a)/2)))^2) := by
  have hN := grid_nonempty hd hbig
  obtain ⟨hn, hL, _⟩ := physical_rows hd (show 0 < N_of_Ld L d from hN) hw hbig
  exact BandAudit.sum_target_bounds (pastCount L d w) err hg hg1 ha ha1
    (by positivity) hc hrate hL (by simpa only [Nat.cast_pow] using hn)
    (by omega) (pastCount_lower hd hw hbig) hB he

/-- Grid, size, width and cover fields for the scalar closure, uniformly in f. -/
theorem grid_shape (hd : 1 ≤ d) (hbig : 12 * side d ≤ L) (w : ℕ) :
    0 < N_of_Ld L d ∧ N_of_Ld L d ≤ L ∧
    (L : ℝ) ≤ (side d : ℝ) * N_of_Ld L d ∧
    ∀ f < N_of_Ld L d, (L : ℝ) ≤ (side d : ℝ) * ((f + pastCount L d w f : ℕ) : ℝ) +
      w + 3 * (side d : ℝ) := by
  have hN := grid_nonempty hd hbig
  refine ⟨hN, Nat.div_le_self _ _, ?_, ?_⟩
  · have h := rowStart_le hd hN (N_of_Ld L d)
    rw [rowStart_end hd hN] at h
    exact_mod_cast h
  intro f hf
  have hk : N_of_Ld L d - (f + 1) < N_of_Ld L d := by omega
  have h := complete_rows_cover hd hk w
  rw [outsideRows_card, show N_of_Ld L d - (N_of_Ld L d - (f + 1) + 1) = f by omega,
    Nat.add_comm (pastRows _ _ _ _).card] at h
  have hb : L ≤ side d * (f + pastCount L d w f) + w + 3 * side d := by
    unfold pastCount
    omega
  exact_mod_cast hb

/-- Select the leftmost block of each exterior row. These give precisely
the three geometric inputs to the circuit two-point estimate. -/
theorem outside_witnesses (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    {S : Finset (Site L)} (hS : ∀ x ∈ S, rowStart L d k - w ≤ x.1.val ∧
      x.1.val < rowStart L d (k + 1)) :
    ∃ P : Labels, P.card = (outsideRows L d w k).card ∧ P ⊆ grid (N_of_Ld L d) ∧
      (∀ x : ↥S, blockOf L d x.val ∉ P) ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) := by
  have hN : 1 ≤ N_of_Ld L d := by omega
  refine ⟨(outsideRows L d w k).image (fun j => (j, 0)),
    card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    refine grid_mem.mpr ⟨?_, hN⟩
    rcases mem_union.mp hj with hp | hf
    · exact (mem_range.mp (mem_filter.mp hp).1).trans hk
    · exact (mem_Ico.mp hf).2
  · intro x hx
    obtain ⟨j, hj, he⟩ := mem_image.mp hx
    exact disjoint_left.mp (outsideRows_disjoint hd hN hS hj 0)
      (mem_filter.mpr ⟨mem_univ _, he.symm⟩) x.property
  · intro a ha b hb hab he
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j', _, rfl⟩ := mem_image.mp hb
    exact hab (Prod.ext he rfl)

open Real Paper.CircuitDisintegration

/-- A single sliding-window reveal, on the actual circuit. The measured set
must lie in the target band and its preceding window. The two endpoints must
be separated by at least w+1 physical rows. No unread witnesses are assumed. -/
theorem sliding_two_point :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4 * w ≤ L → 12 * side d ≤ L →
      ∀ (S : Finset (Site L)) (i j : ↥S),
        (∀ x ∈ S, rowStart L d (blockOf L d i.val).1 - w ≤ x.1.val ∧
          x.1.val < rowStart L d ((blockOf L d i.val).1 + 1)) →
        w + 1 ≤ natDist i.val.1.val j.val.1.val →
        pairMean (circuitFlipMeasure L d S) (fun u => marginalDist L d S u.1) Prod.snd i j ≤
          16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-((w : ℝ) / side d - 1)) +
            exp (-((L : ℝ) / (2 * side d)))) := by
  obtain ⟨d₀, hd₀, hpair⟩ := Paper.LocalEstimateConcrete.concrete_two_point_estimate
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd L w hw hbig S i j hS hsep
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd1 hN i.val)).1
  obtain ⟨P, hcard, hgrid, hun, hdist⟩ := outside_witnesses hd1 hk hS
  obtain ⟨hspan, hR⟩ := row_dist_to_block_dist hd1 hN (x := i.val) (y := j.val) hsep
  have hD : (0 : ℝ) < side d := by exact_mod_cast (show 0 < side d from side_pos hd1)
  have hM : (L : ℝ) / (2 * side d) ≤ P.card := by
    rw [div_le_iff₀ (by positivity), mul_comm, hcard]
    exact_mod_cast complete_rows_lower hd1 hk hw hbig
  refine (hpair d hd L _ hN S i j P hgrid hun hdist hspan).2.trans ?_
  simp only [neg_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ (exp_le_exp.mpr (neg_le_neg hM))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply exp_le_exp.mpr
  apply neg_le_neg
  simpa only [side, Nat.cast_mul, Nat.cast_ofNat] using hR

/-- The fixed window before the band together with its retained row-major prefix,
written as the retained past clipped at the fixed window's upper boundary. -/
def extendedWindow (T : Finset (Site L)) (d w : ℕ) (i : Site L) : Finset (Site L) :=
  (T ∩ Sampler.pastOf i).filter fun x => rowStart L d (blockOf L d i).1 - w ≤ x.1.val

theorem retainedWindow_subset (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Sampler.retainedWindow T w i ⊆ extendedWindow T d w i := by
  intro x hx
  obtain ⟨hxT, hxw⟩ := mem_inter.mp hx
  obtain ⟨hp, hw⟩ := mem_filter.mp hxw
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hxT, hp⟩, ?_⟩
  have := (site_row_interval hd hN i).1
  omega

theorem extendedWindow_gap {T : Finset (Site L)} {i j : Site L}
    (hj : j ∈ extendedWindow T d w i \ Sampler.retainedWindow T w i) :
    w + 1 ≤ natDist i.1.val j.1.val := by
  obtain ⟨hjplus, hjwin⟩ := mem_sdiff.mp hj
  obtain ⟨hjT, hjpast⟩ := mem_inter.mp (mem_filter.mp hjplus).1
  have hjold : j ∈ Sampler.oldOf w i :=
    mem_sdiff.mpr ⟨hjpast, fun h => hjwin (mem_inter.mpr ⟨hjT, h⟩)⟩
  have := Sampler.oldOf_row_gap hjold
  unfold natDist
  omega

theorem extendedWindow_strip (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ x ∈ insert i (extendedWindow T d w i),
      rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1) := by
  intro x hx
  have hi := site_row_interval hd hN i
  rcases mem_insert.mp hx with rfl | he
  · exact ⟨(Nat.sub_le _ _).trans hi.1, hi.2⟩
  obtain ⟨hp, hlow⟩ := mem_filter.mp he
  have hlt := (mem_filter.mp (mem_inter.mp hp).2).2
  have hle : (Sampler.rowMajor L ((Sampler.rowMajor L).symm x)).1.val ≤
      (Sampler.rowMajor L ((Sampler.rowMajor L).symm i)).1.val :=
    Nat.div_le_div_right (Nat.le_of_lt hlt)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  exact ⟨hlow, hle.trans_lt hi.2⟩

/-- The one-reveal estimate with the sampler's actual moving window. It holds
for every order on the extra sites, since earlier reveals need only stay in
the extended window. This is a pair estimate before summing the reveals. -/
theorem sliding_reveal :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4 * w ≤ L → 12 * side d ≤ L →
      ∀ (T S : Finset (Site L)) (i j : ↥S),
        S ⊆ insert i.val (extendedWindow T d w i.val) →
        j.val ∈ extendedWindow T d w i.val \ Sampler.retainedWindow T w i.val →
        pairMean (circuitFlipMeasure L d S) (fun u => marginalDist L d S u.1) Prod.snd i j ≤
          16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-((w : ℝ) / side d - 1)) +
            exp (-((L : ℝ) / (2 * side d)))) := by
  obtain ⟨d₀, hd₀, hpair⟩ := sliding_two_point
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd L w hw hbig T S i j hS hj
  have hd1 : 1 ≤ d := by omega
  exact hpair d hd L w hw hbig S i j
    (fun x hx => extendedWindow_strip hd1 (grid_nonempty hd1 hbig) T w i.val x (hS hx))
    (extendedWindow_gap hj)

/-- Exact decomposition Bᵢ⁺ = Wₖ ∪ A_{<i}, including the truncated top window.
The second set is the physical-order prefix restricted to the same block row. -/
theorem extendedWindow_eq_union (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    extendedWindow T d w i =
      (T.filter fun x => rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
        x.1.val < rowStart L d (blockOf L d i).1) ∪
      ((T ∩ Sampler.pastOf i).filter fun x => (blockOf L d x).1 = (blockOf L d i).1) := by
  ext x
  have hi := site_row_interval hd hN i
  have hx := site_row_interval hd hN x
  rw [mem_union]
  constructor
  · intro h
    have htop := (extendedWindow_strip hd hN T w i x (mem_insert_of_mem h)).2
    obtain ⟨hp, hlow⟩ := mem_filter.mp h
    by_cases hbefore : x.1.val < rowStart L d (blockOf L d i).1
    · exact Or.inl (mem_filter.mpr ⟨(mem_inter.mp hp).1, hlow, hbefore⟩)
    right
    refine mem_filter.mpr ⟨hp, ?_⟩
    apply le_antisymm
    · by_contra! hlt
      exact not_le_of_gt htop ((rowStart_mono (Nat.succ_le_of_lt hlt)).trans hx.1)
    · by_contra! hlt
      exact hbefore (hx.2.trans_le (rowStart_mono (Nat.succ_le_of_lt hlt)))
  · rintro (h | h)
    · obtain ⟨hxT, hlow, hbefore⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨hxT, ?_⟩, hlow⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change x.1.val * L + x.2.val < i.1.val * L + i.2.val
      have hm := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (hbefore.trans_le hi.1))
      rw [Nat.succ_mul] at hm
      have := x.2.isLt
      omega
    · obtain ⟨hp, he⟩ := mem_filter.mp h
      rw [he] at hx
      exact mem_filter.mpr ⟨hp, (Nat.sub_le _ _).trans hx.1⟩

end
end Paper.BandGeometry
