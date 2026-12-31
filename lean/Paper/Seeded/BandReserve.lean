import Paper.Seeded.BandIncrement
import Paper.Seeded.BandGeometry
import Paper.Seeded.BandTail

/-!
# A concrete reserve in column zero (arXiv SM, sm:bands, Summing the reveals)

For a fixed mask outside Y and an arbitrary surviving old set C, postpone
the first block of every complete past row. At stage q the first q such
blocks are still unread. The actual batches are differences of nested
finite sets. Empty batches and blocks already omitted from C are allowed.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandReserve

open Finset Real FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry Paper.Seeded.BandColumns
open Paper.Seeded.SingleSiteConcrete Paper.Seeded.BandIncrement

noncomputable section
variable {L d w : ℕ} {i : Site L} {C B : Finset (Site L)}

def v : ℝ := exp (-(1:ℝ)/3)
theorem v_pos : 0 < v := exp_pos _
theorem v_lt : v < 1 := exp_lt_one_iff.mpr (by norm_num)

/-- Exact conditioning sites in the old region after the first batch and
all reserved blocks with row index at least q have been exposed. -/
def stage (d : ℕ) (C : Finset (Site L)) (q : ℕ) :=
  C.filter fun j => q ≤ bandRow d j ∨ bandCol d j ≠ 0

theorem stage_sub (d : ℕ) (C : Finset (Site L)) (q : ℕ) : stage d C q ⊆ C :=
  filter_subset _ _

theorem step_sub (d : ℕ) (C : Finset (Site L)) (q : ℕ) :
    stage d C (q+1) ⊆ stage d C q := by
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
    (mem_filter.mp hj).2.imp_left (Nat.le_trans (by omega : q ≤ q+1))⟩

theorem batch_sub (d : ℕ) (C : Finset (Site L)) (q : ℕ) :
    stage d C q \ stage d C (q+1) ⊆ blockSites L d (q,0) := by
  intro j hj
  simp only [mem_sdiff, stage, mem_filter] at hj
  have h : ¬ (q+1 ≤ bandRow d j ∨ bandCol d j ≠ 0) :=
    fun a => hj.2 ⟨hj.1.1,a⟩
  have h' := hj.1.2
  exact mem_filter.mpr ⟨mem_univ _, Prod.ext (show bandRow d j = q by omega)
    (show bandCol d j = 0 by omega)⟩

private theorem old_block_unread (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hB : B ⊆ blockPrefix d w i)
    {r c : ℕ} (hr : r < pastCount d w i) (hc : c < N_of_Ld L d)
    (hC : Disjoint (blockSites L d (r,c)) C) :
    (r,c) ∈ unread d (insert i (B ∪ C)) := by
  have hlt := hr.trans_le (pastCount_le hd hN w i)
  apply unread_of_disjoint (grid_mem.mpr ⟨hlt.trans (bandRow_lt hd hN i),hc⟩)
  refine disjoint_left.mpr fun j hj h => ?_
  have hy := past_block_subset hd hN hr c hj
  rcases mem_insert.mp h with rfl|h
  · exact self_notMem_earlier hd hN w _ hy
  rcases mem_union.mp h with hb|hc'
  · exact disjoint_left.mp (disjoint_earlier_blockPrefix hd hN w i) hy (hB hb)
  exact disjoint_left.mp hC hj hc'

/-- Delete a collection of blocks in distinct complete past rows. -/
def selected (L d b : ℕ) (K : Finset (Fin b × Fin (N_of_Ld L d))) :=
  K.biUnion fun rc => blockSites L d (rc.1,rc.2)

theorem selected_rows (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hB : B ⊆ blockPrefix d w i)
    (K : Finset (Fin (pastCount d w i) × Fin (N_of_Ld L d)))
    (hk : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → a.1 ≠ b.1)
    (hC : C ⊆ earlier d w (bandRow d i) \ selected L d _ K) :
    K.card + futureCount d i ≤
      ((unread d (insert i (B ∪ C))).image Prod.fst).card := by
  let rows := K.image fun rc => rc.1.val
  have hc : rows.card = K.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    exact by_contra fun hn => hk a ha b hb hn (Fin.ext he)
  rw [← hc]
  apply block_rows_unread hd hN
    (insert_subset_insert i (union_subset_union hB (hC.trans sdiff_subset)))
  · intro r hr
    obtain ⟨a,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr a.1.isLt
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    refine ⟨a.2.val,a.2.isLt,old_block_unread hd hN hB a.1.isLt a.2.isLt ?_⟩
    exact disjoint_left.mpr fun j hj hj' =>
      (mem_sdiff.mp (hC hj')).2 (mem_biUnion.mpr ⟨a,ha,hj⟩)

/-- During either phase there are three simultaneous lower bounds on m.
Their witnesses can overlap. -/
theorem stage_discount (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hB : B ⊆ blockPrefix d w i) (hC : C ⊆ earlier d w (bandRow d i))
    {s q : ℕ} (hq : q ≤ pastCount d w i)
    (hs : s + futureCount d i ≤ ((unread d (insert i (B ∪ C))).image Prod.fst).card) :
    let m := unreadCount (unread d (insert i (B ∪ stage d C q)))
    exp (-(m:ℝ)) ≤ v^(futureCount d i + rightCount d i + s) * v^(q + futureCount d i) := by
  intro m
  have hsub := insert_subset_insert (a := i) (union_subset_union hB ((stage_sub d C q).trans hC))
  have ht : rightCount d i ≤ m := (right_unread hd hN hsub).trans (le_max_right _ _)
  have hsf : s + futureCount d i ≤ m := hs.trans ((card_le_card (image_subset_image
    (unread_anti d (insert_subset_insert i (union_subset_union (Subset.refl B) (stage_sub d C q)))
    ))).trans (le_max_left _ _))
  have hr : q + futureCount d i ≤ m := by
    have hu := block_rows_unread hd hN hsub (range q) (range_mono hq) (by
      intro r hr
      refine ⟨0,hN,old_block_unread hd hN hB ((mem_range.mp hr).trans_le hq) hN ?_⟩
      apply disjoint_left.mpr
      intro j hu hv
      have ha := (mem_filter.mp hu).2
      have h1 : bandRow d j = r := congrArg Prod.fst ha
      have h2 : bandCol d j = 0 := congrArg Prod.snd ha
      have h3 := (mem_filter.mp hv).2
      have := mem_range.mp hr
      omega)
    rw [card_range] at hu
    exact hu.trans (le_max_left _ _)
  have hnum : (↑(futureCount d i + rightCount d i + s) : ℝ) + ↑(q + futureCount d i) ≤ 3 * m := by
    exact_mod_cast (show futureCount d i + rightCount d i + s + (q + futureCount d i) ≤ 3 * m by omega)
  unfold v
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  linarith


/-- Scalar telescope for the two phases. The distance charge is paid once
per site. The unread-block charge is paid per reserve and decays with q. -/
theorem sum_batches {b f : ℕ} {H A W V : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (F count : ℕ → ℝ)
    (initial : F b ≤ count b * (A * (W + V * v^(b+f))))
    (step : ∀ q < b, F q ≤ F (q+1) + (count q - count (q+1)) *
      (A * (W + V * v^(q+f))))
    (sizes : ∀ q < b, 0 ≤ count q - count (q+1) ∧ count q - count (q+1) ≤ H) :
    F 0 ≤ A * (count 0 * W + V * (count b * v^(b+f) + H * (1/(1-v)))) := by
  have aux (q : ℕ) (hq : q ≤ b) :
      F 0 ≤ F q + A * ((count 0 - count q) * W + V * H * ∑ t ∈ range q, v^t) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hqb : q < b := hq
      obtain ⟨hd,hu⟩ := sizes q hqb
      have hpow : v^(q+f) ≤ v^q :=
        pow_le_pow_of_le_one v_pos.le v_lt.le (Nat.le_add_right _ _)
      have hh := mul_le_mul hu hpow (pow_nonneg v_pos.le _) hH
      rw [sum_range_succ]
      linarith only [ih hqb.le, step q hqb,
        mul_le_mul_of_nonneg_left hh (mul_nonneg hA hV)]
  have hgeom := BandTail.finite_geom v_pos.le v_lt b
  linarith only [aux b le_rfl,initial,
    mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg hA hV) hH)]

def distanceCost (L d w : ℕ) : ℝ :=
  (N_of_Ld L d : ℝ)^2 * exp (1 - (w : ℝ) / (40 * (d : ℝ) * K_of_d d))

/-- Physical batches supplying the hypotheses of sum_batches. -/
theorem reserve_bound (pair : PairBound d) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hB : B ⊆ blockPrefix d w i) (hC : C ⊆ earlier d w (bandRow d i))
    {s : ℕ}
    (hs : s + futureCount d i ≤ ((unread d (insert i (B ∪ C))).image Prod.fst).card) :
    let b := pastCount d w i
    let f := futureCount d i
    meanResidual L d B C i ≤ 16 * exp 1 * ((C.card : ℝ) * distanceCost L d w +
      v^(f + rightCount d i + s) *
        (((stage d C b).card : ℝ) * v^(b+f) + (blockCap d : ℝ) * (1/(1-v)))) := by
  intro b f
  let F := fun q => meanResidual L d B (stage d C q) i
  let count := fun q => ((stage d C q).card : ℝ)
  let V := v^(f + rightCount d i + s)
  let A : ℝ := 16 * exp 1
  have hA : 0 ≤ A := by unfold A; positivity
  have hdis (q : ℕ) : Disjoint B (stage d C q) :=
    (disjoint_earlier_blockPrefix hd hN w i).symm.mono hB ((stage_sub d C q).trans hC)
  have hnot (q : ℕ) : i ∉ B ∪ stage d C q := by
    intro h
    rcases mem_union.mp h with h|h
    · exact self_notMem_blockPrefix hd hN w i (hB h)
    · exact self_notMem_earlier hd hN w i (hC (stage_sub d C q h))
  have hold (q : ℕ) : stage d C q ⊆ Paper.Seeded.Sampler.oldOf w i :=
    (stage_sub d C q).trans (hC.trans (earlier_subset_oldOf hd hN w i))
  have he (q : ℕ) (hq : q ≤ b) (T : Finset (Site L)) (ht : T ⊆ stage d C q) :
      F q ≤ meanResidual L d B T i + ((stage d C q \ T).card : ℝ) *
        (A * (distanceCost L d w + V * v^(q+f))) := by
    let m := unreadCount (unread d (insert i (B ∪ stage d C q)))
    refine (residual_extend pair hd hN (hdis q) (hnot q) ht (hold q) (m:=m) le_rfl).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (stage_discount hd hN hB hC hq hs)) hA) (Nat.cast_nonneg _))
  have hdiff (q : ℕ) : ((stage d C q \ stage d C (q+1)).card : ℝ) =
      count q - count (q+1) := by
    rw [card_sdiff (step_sub d C q), Nat.cast_sub (card_le_card (step_sub d C q))]
  have hx : stage d C 0 = C := by simp [stage]
  have h := sum_batches (b:=b) (f:=f) (H:=(blockCap d:ℝ)) (A:=A)
    (W:=distanceCost L d w) (V:=V) (by positivity) hA (pow_nonneg v_pos.le _) F count
    (by simpa only [residual_empty, sdiff_empty, zero_add] using he b le_rfl ∅ (empty_subset _))
    (fun q hq => by rw [← hdiff]; exact he q hq.le _ (step_sub d C q))
    (by
      intro q hq
      have hr := (hq.trans_le (pastCount_le hd hN w i)).trans (bandRow_lt hd hN i)
      rw [← hdiff]
      exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((card_le_card (batch_sub d C q)).trans
        (blockSites_card_bounds (v:=(q,0)) hd hN (grid_mem.mpr ⟨hr,hN⟩)).2)⟩)
  dsimp only [F, count] at h
  rwa [hx] at h

/-- The unrestricted first batch costs a constant depending only on d. -/
theorem first_batch {D n m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (h : n ≤ (2 * D * m)^2) : n * exp (-m/3) ≤ (12*D)^2 := by
  have h1 : 2*D*m ≤ 12*D * exp (m/6) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (m/6)) hD]
  have h2 := h.trans (pow_le_pow_left₀ (by positivity) h1 2)
  rw [mul_pow, ← exp_nat_mul] at h2
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos (-m/3)).le).trans_eq ?_
  rw [mul_assoc, ← exp_add, show (↑(2:ℕ):ℝ)*(m/6) + -m/3 = 0 by push_cast; ring, exp_zero, mul_one]


private theorem first_charge (hd : 1 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (i : Site L) (T : Finset (Site L)) :
    (T.card : ℝ) * v^(pastCount d w i + futureCount d i) ≤ (12*(D d : ℝ))^2 := by
  let m := pastCount d w i + futureCount d i
  have hm : L ≤ 2 * D d * m := complete_rows_cover hd hL hw i
  have ht : T.card ≤ L * L := (card_le_univ T).trans_eq (by simp [Site])
  have h : (T.card : ℝ) ≤ (2 * (D d : ℝ) * m)^2 := by
    rw [sq]
    exact_mod_cast ht.trans (Nat.mul_le_mul hm hm)
  have eq : v^m = exp (-(m:ℝ)/3) := by
    unfold v
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [eq]
  exact first_batch (by positivity) (by positivity) h

private theorem distance_charge (d w : ℕ) (T : Finset (Site L)) :
    (T.card : ℝ) * distanceCost L d w ≤
      exp 1 * ((↑(L*L):ℝ)^2 * exp (-(1/(D d:ℝ))*w)) := by
  have h : N_of_Ld L d ≤ L := Nat.div_le_self _ _
  have h1 : (T.card : ℝ) ≤ ↑(L*L) := Nat.cast_le.mpr
    ((card_le_univ T).trans_eq (by simp [Site]))
  have h2 : (N_of_Ld L d : ℝ)^2 ≤ ↑(L*L) := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul h h
  have he : 1 - (w:ℝ)/(40 * (d:ℝ) * K_of_d d) = 1 + -(1/(D d:ℝ))*w := by
    simp only [D, Nat.cast_mul, Nat.cast_ofNat]
    ring
  unfold distanceCost
  rw [he, exp_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  ring

def reserveCost (d : ℕ) : ℝ :=
  (12*(D d:ℝ))^2 + (blockCap d:ℝ) * (1/(1-v))

def amplitude (d : ℕ) : ℝ := 16 * exp 1 * max (exp 1) (reserveCost d)

theorem amplitude_pos (d : ℕ) : 0 < amplitude d :=
  mul_pos (by positivity) ((exp_pos 1).trans_le (le_max_left _ _))

/-- The deterministic leaf bound for any set of erased blocks lying in
distinct past rows, even if all or none of those blocks lie in column zero. -/
theorem whole_bound (pair : PairBound d) (hd : 1 ≤ d) (hL : 12 * D d ≤ L)
    (hw : w ≤ L / 4) (hB : B ⊆ blockPrefix d w i)
    (K : Finset (Fin (pastCount d w i) × Fin (N_of_Ld L d)))
    (hk : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → a.1 ≠ b.1) :
    meanResidual L d B (earlier d w (bandRow d i) \ selected L d _ K) i ≤
      amplitude d * ((↑(L*L):ℝ)^2 * exp (-(1/(D d:ℝ))*w) +
        v^(futureCount d i + rightCount d i + K.card)) := by
  let C := earlier d w (bandRow d i) \ selected L d _ K
  have hN := blocks_pos hd hL
  have hs := selected_rows hd hN hB K hk (Subset.refl C)
  refine (reserve_bound pair hd hN hB sdiff_subset hs).trans ?_
  unfold amplitude
  rw [mul_assoc (16 * exp 1), mul_add (max _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact (distance_charge d w C).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (first_charge hd hL hw i _) le_rfl).trans (le_max_right _ (reserveCost d)))
      (pow_nonneg v_pos.le _)

end
end Paper.Seeded.BandReserve
