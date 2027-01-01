import Paper.ReleaseRowsMoments
import Paper.ReviewIterateRow

/-!
# The band comparison uses the first row of the band (SM S4)

The sharper bound clips the fixed window above the band, while the
sampler still clips above each individual target. We identify exactly
which block rows and labels the band argument uses and compute the
capped statistic at each fixed exterior mask.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows.Band
open Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.BandFlags
open Paper.SingleSiteConcrete (maskWeightOn succRows)
open Paper.LiteralScale (future right)
noncomputable section

variable {L N D w : ℕ} {G : Partition L N D} {i : Site L}

/-- An auxiliary site at the top of the target's band. Its column
does not affect the old region. The physical target remains i. -/
def anchor (G : Partition L N D) (i : Site L) : Site L :=
  (⟨rowStart G (blockOf G i).1,(site_row_interval G i).1.trans_lt i.1.isLt⟩,i.2)

theorem old_eq (G : Partition L N D) (w : ℕ) (i : Site L) :
    oldOf w (anchor G i) = oldRegion G w (blockOf G i).1 := by
  ext x
  constructor
  · intro hx
    have hg := oldOf_row_gap hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change x.1.val < (anchor G i).1.val - w
    omega
  · intro hx
    have hg : x.1.val < (anchor G i).1.val - w := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨(ReviewIterate.Row.past_iff x.1 (anchor G i).1 x.2
      (anchor G i).2).mpr (Or.inl (show x.1.val < (anchor G i).1.val by omega)),?_⟩
    intro hw
    have := (mem_filter.mp hw).2
    omega

/-- The complete old block rows are an initial segment, even when
the physical cut passes through a block of nonuniform height. -/
theorem rows_eq (G : Partition L N D) (w : ℕ) (i : Site L) :
    pastRows G w (blockOf G i).1 = range (count G w (anchor G i)) := by
  ext j
  rw [pastRows,mem_filter,mem_range,mem_range,cut_iff]
  change _ ∧ _ ↔ rowStart G (j+1) ≤ rowStart G (blockOf G i).1 - w
  refine ⟨fun h => h.2,fun hj => ⟨?_,hj⟩⟩
  by_contra! h
  have ht : rowStart G ((blockOf G i).1+1) ≤ rowStart G (j+1) :=
    rowStart_mono (Nat.succ_le_succ h)
  have hi := site_row_interval G i
  omega

theorem complete (G : Partition L N D) (w : ℕ) (i : Site L) (j : ℕ) :
    j ∈ pastRows G w (blockOf G i).1 ↔
      j < N ∧ ∀ c < N, blockSites G (j,c) ⊆ oldRegion G w (blockOf G i).1 := by
  rw [rows_eq,mem_range,complete_iff,old_eq]

/-- The order-preserving labels used in LiteralScale.target are the
original zero-based block coordinates, with no permutation. -/
theorem label_eq (G : Partition L N D) (w : ℕ) (i : Site L)
    (p : Fin (pastRows G w (blockOf G i).1).card × Fin N) :
    GroupAssembly.pastLabel G w (blockOf G i).1 p = (p.1.val,p.2.val) := by
  let A := pastRows G w (blockOf G i).1
  have hA : A = range (count G w (anchor G i)) := rows_eq G w i
  have hc : A.card = count G w (anchor G i) := by rw [hA,card_range]
  have he : (fun t : Fin A.card => t.val) = A.orderEmbOfFin rfl := by
    refine orderEmbOfFin_unique rfl (fun t => ?_) (fun _ _ h => h)
    exact (Finset.ext_iff.mp hA t.val).mpr (mem_range.mpr (t.isLt.trans_eq hc))
  exact Prod.ext (congrFun he.symm p.1) rfl

/-- Fixing the exterior losses fixes both retention of i and the
actual block-order conditioning set. Only the old losses are free. -/
theorem exterior (G : Partition L N D) (w : ℕ) (i : Site L)
    {S R : Finset (Site L)} (hi : i ∉ R)
    (he : S ∩ (univ \ oldRegion G w (blockOf G i).1) = R) :
    i ∉ S ∧ blockWindow (univ \ S) G w i = blockWindow (univ \ R) G w i := by
  have hm (x : Site L) (hx : x ∉ oldRegion G w (blockOf G i).1) :
      x ∈ S ↔ x ∈ R := by rw [← he]; simp [hx]
  refine ⟨fun h => hi ((hm i (not_mem_oldRegion G w i)).mp h),blockWindow_congr G ?_⟩
  intro x hx
  simp only [mem_sdiff,hm x hx]

/-- The successful row set at the fixed exterior has the product law.
The identity holds for every valid representative array and includes
all zero-mass exterior events. -/
theorem row_law (J : Picks G w (anchor G i)) {R : Finset (Site L)}
    (hR : R ⊆ univ \ oldRegion G w (blockOf G i).1) (γ : ℝ)
    (g : Finset (Fin (count G w (anchor G i))) → ℝ) :
    let X := univ \ oldRegion G w (blockOf G i).1
    (∑ S : Finset (Site L), if S ∩ X = R then
      maskWeight γ S * g (succRows (flags (rep J) S)) else 0) =
      maskWeightOn X γ R * ∑ A, maskWeight (1-(1-γ)^N) A * g A := by
  intro X
  have hd : Disjoint X (oldOf w (anchor G i)) := by
    rw [old_eq]
    exact disjoint_sdiff_self_left
  rw [slice_flags J hR hd γ (fun pat => g (succRows pat)),LiteralScale.row_law]

/-- The exact statistic used in the second comparison. Future bands
and blocks to the right spend the budget before the successful old rows.
The retained-target case is obtained by taking i outside R. -/
theorem cap_mean (J : Picks G w (anchor G i)) {R : Finset (Site L)}
    (hR : R ⊆ univ \ oldRegion G w (blockOf G i).1) (γ a : ℝ) :
    let X := univ \ oldRegion G w (blockOf G i).1
    let b := (pastRows G w (blockOf G i).1).card
    let f := future G i
    let t := right G i
    (∑ S : Finset (Site L), if S ∩ X = R then
      maskWeight γ S * a^min w (f+t+successes J S) else 0) =
      maskWeightOn X γ R * BandAudit.capMean a (1-(1-γ)^N) b f t w := by
  intro X b f t
  have hb : b = count G w (anchor G i) := by unfold b; rw [rows_eq,card_range]
  unfold successes
  rw [row_law J hR γ (fun A => a^min w (f+t+A.card)),BandAudit.capMean,hb,
    LiteralScale.row_count _ _ (fun n => a^min w (f+t+n))]

end
end Paper.ReleaseRows.Band
