import Paper.RoutePriorInduction
import Paper.ReviewBandchainGeometry
import Paper.ReviewTensorlocalGeometry

/-!
# S4. Permanent witnesses in the ordinary balanced grid

A counted row may be witnessed by any one wholly erased old block or
any block in a future band. Counted columns are any subset of the blocks
strictly to the right in this band. The finite reserve estimate and
shell estimate give the whole-block input to the ordered induction.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.WholeCost Paper.CycleCircuit
noncomputable section

variable {L d w : ℕ} {i : Site L} {T E : Finset (Site L)} {R Q : Labels}

theorem permanent_rows (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hE : E ⊆ oldRegion L d w (blockOf L d i).1)
    (hr : R ⊆ grid (N_of_Ld L d))
    (hdist : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.1 ≠ b.1)
    (hwhere : ∀ p ∈ R, blockSites L d p ⊆ E ∨ (blockOf L d i).1 < p.1)
    (T : Finset (Site L)) :
    Holes d (insert i (blockWindow T d w i ∪ (oldRegion L d w (blockOf L d i).1 \ E)))
      R Prod.fst := by
  refine ⟨hr,?_,hdist⟩
  intro x hx hp
  have hb : x ∈ blockSites L d (blockOf L d x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rcases hwhere _ hp with he|hf
  · have hxe := he hb
    rcases mem_insert.mp hx with rfl|hx
    · exact not_mem_oldRegion hd hN w _ (hE hxe)
    rcases mem_union.mp hx with hx|hx
    · exact disjoint_left.mp (blockWindow_disjoint_old hd hN T w i) hx (hE hxe)
    exact (mem_sdiff.mp hx).2 hxe
  exact disjoint_left.mp (future_disjoint hd hN T w i hf (blockOf L d x).2) hb
    (insert_subset_insert i (union_subset_union Subset.rfl sdiff_subset) hx)

theorem permanent_columns (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hq : Q ⊆ grid (N_of_Ld L d))
    (hwhere : ∀ p ∈ Q, p.1 = (blockOf L d i).1 ∧ (blockOf L d i).2 < p.2)
    (T E : Finset (Site L)) (w : ℕ) :
    Holes d (insert i (blockWindow T d w i ∪ (oldRegion L d w (blockOf L d i).1 \ E)))
      Q Prod.snd := by
  refine ⟨hq,?_,?_⟩
  · intro x hx hp
    obtain ⟨hr,hc⟩ := hwhere _ hp
    have hb : x ∈ blockSites L d ((blockOf L d i).1,(blockOf L d x).2) :=
      mem_filter.mpr ⟨mem_univ _,Prod.ext hr rfl⟩
    exact disjoint_left.mp (right_disjoint hd hN T w i hc) hb
      (insert_subset_insert i (union_subset_union Subset.rfl sdiff_subset) hx)
  · intro a ha b hb hab he
    exact hab (Prod.ext ((hwhere a ha).1.trans (hwhere b hb).1.symm) he)

/-- Both witness families work simultaneously for every partial reveal,
with the target and the site about to be revealed included. -/
theorem permanent_count (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hE : E ⊆ oldRegion L d w (blockOf L d i).1)
    (hr : R ⊆ grid (N_of_Ld L d))
    (hdist : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.1 ≠ b.1)
    (hrw : ∀ p ∈ R, blockSites L d p ⊆ E ∨ (blockOf L d i).1 < p.1)
    (hq : Q ⊆ grid (N_of_Ld L d))
    (hcw : ∀ p ∈ Q, p.1 = (blockOf L d i).1 ∧ (blockOf L d i).2 < p.2)
    {S : Finset (Site L)}
    (hS : S ⊆ insert i (blockWindow T d w i ∪ (oldRegion L d w (blockOf L d i).1 \ E))) :
    max R.card Q.card ≤ unreadCount d S := by
  exact max_le_max ((permanent_rows hd hN hE hr hdist hrw T).mono hS).le_projection
    ((permanent_columns hd hN hq hcw T E w).mono hS).le_projection

/-- The full shell contribution with the factor N² absorbed into n.
This estimate precedes the cap on the number of counted witnesses. -/
theorem distance_sum (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {C : Finset (Site L)} (hgap : ∀ x ∈ C, w < radius i x) :
    distanceSum d i C ≤ distanceCoefficient d * (sites L * exp (-WholeCost.rate d*w)) := by
  have hsize : (N_of_Ld L d : ℝ)^2 ≤ sites L := by
    rw [sites,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show N_of_Ld L d ≤ L from Nat.div_le_self _ _)) 2
  have hs := distance_tail hd hN i C hgap
  unfold distanceSum distanceCoefficient
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsize (by positivity)) hs
    (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)).trans_eq (by ring)

theorem coefficients_nonneg (d : ℕ) :
    0 ≤ distanceCoefficient d ∧ 0 ≤ reserveCoefficient d := by
  have := sub_pos.mpr discount_lt_one
  unfold distanceCoefficient reserveCoefficient
  constructor <;> positivity

/-- The whole-block leaf follows by summing the finite b-step list of
releases, then bounding the resulting parenthesis uniformly in L. -/
theorem finite_whole (hd : 1 ≤ d) (hp : UnreadPair d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (T C : Finset (Site L)) (i : Site L) (R Q : Labels)
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hr : Holes d (insert i (blockWindow T d w i ∪ C)) R Prod.fst)
    (hq : Holes d (insert i (blockWindow T d w i ∪ C)) Q Prod.snd) :
    SingleSiteConcrete.meanResidual L d (blockWindow T d w i) C i ≤
      (distanceCoefficient d + reserveCoefficient d) *
        (sites L * exp (-WholeCost.rate d*w) + discount^(R.card+Q.card)) := by
  have hN := grid_nonempty hd hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  have hcost := Methods.finite_reveal_cost hd hp hN T C i R Q hC hr hq
  have hres := Methods.finite_parenthesis hd hk hw hbig
  have hpw := pow_nonneg discount_pos.le (R.card+Q.card)
  obtain ⟨hdist,hrsv⟩ := coefficients_nonneg d
  have hn : 0 ≤ sites L * exp (-WholeCost.rate d*w) := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  have hgap (x : Site L) (hx : x ∈ C) : w < radius i x :=
    lt_of_lt_of_le (oldRegion_gap hd hN (hC hx)) (le_max_left _ _)
  refine hcost.trans ((add_le_add (distance_sum hd hN hgap)
    (mul_le_mul_of_nonneg_left hres (mul_nonneg (by positivity) hpw))).trans ?_)
  have h₁ := mul_nonneg hdist hpw
  have h₂ := mul_nonneg hrsv hn
  unfold reserveCoefficient at h₂ ⊢
  linarith only [h₁,h₂]

/-- The general partition used in the ordered induction agrees with the
physical block labeling of S4 on every site of a sufficiently large grid. -/
theorem balanced_block (hd : 1 ≤ d) (hL : 1 ≤ L) (hbig : 12*side d ≤ L) (x : Site L) :
    GroupOrder.blockOf (ReviewBandchain.grouped hL hd) x = blockOf L d x := by
  have hN : 2 ≤ N_of_Ld L d := by
    by_contra h
    have hlt : L < side d := ReviewBandchain.small_width hd h
    omega
  rw [ReviewBandchain.grouped_block,coarseBlock,if_pos hN]

theorem balanced_holes (hd : 1 ≤ d) (hL : 1 ≤ L) (hbig : 12*side d ≤ L)
    (S : Finset (Site L)) (R : Labels) (c : Point → ℕ) :
    GroupCost.Holes (ReviewBandchain.grouped hL hd) S R c ↔ Holes d S R c := by
  have hN : coarseCount L d = N_of_Ld L d :=
    max_eq_right (grid_nonempty hd hbig)
  have he := balanced_block hd hL hbig
  constructor
  · intro h
    refine ⟨hN ▸ h.inside,?_,h.distinct⟩
    intro x hx
    rw [← he]
    exact h.unread x hx
  · intro h
    refine ⟨by rw [hN]; exact h.inside,?_,h.distinct⟩
    intro x hx
    rw [he]
    exact h.unread x hx

theorem balanced_sites (hd : 1 ≤ d) (hL : 1 ≤ L) (hbig : 12*side d ≤ L) (p : Point) :
    GroupOrder.blockSites (ReviewBandchain.grouped hL hd) p = blockSites L d p := by
  simp only [GroupOrder.blockSites,blockSites,balanced_block hd hL hbig]

end
end Paper.RoutePrior
