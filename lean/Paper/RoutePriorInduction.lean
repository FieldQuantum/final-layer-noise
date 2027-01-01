import Paper.RoutePrior
import Paper.GroupCostPair

/-!
# S4. Ordered induction on single-site deletions

The physical row witnesses and the column witnesses are tracked separately.
The first whole block is promoted to a new row witness only on the
second branch. Neither branch changes the known sites or the columns.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real FinalLayer
open Paper.Circuit Paper.GroupOrder Paper.GroupCost Paper.BandClosure Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L N D d w j : ℕ} {σ : ℕ → Fin 4} {P : Parameters}
variable {G : GroupOrder.Partition L N D} {B Y E : Finset (Site L)}
variable {i : Site L} {R Q : Labels}

abbrev blocks (G : GroupOrder.Partition L N D) (a : Fin j → Point) :=
  fun k => blockSites G (a k)

/-- Geometric data of a node with j extra blocks. There is no separation
assumption between the families of row and column witnesses. -/
structure Available (G : GroupOrder.Partition L N D) (B Y : Finset (Site L))
    (i : Site L) (w : ℕ) (E : Finset (Site L)) (R Q : Labels) (a : Fin j → Point) : Prop where
  prior : E ⊆ Y
  rows : Holes G (insert i (B ∪ (Y \ E))) R Prod.fst
  cols : Holes G (insert i (B ∪ (Y \ E))) Q Prod.snd
  grid : ∀ k, a k ∈ FinalLayer.grid N
  free : ∀ k, blockSites G (a k) ⊆ Y \ E
  different : ∀ k l, k ≠ l → (a k).1 ≠ (a l).1
  fresh : ∀ k, ∀ p ∈ R, (a k).1 ≠ p.1
  cap : j + (R.card + Q.card) ≤ w

section Branches

variable {a : Fin (j+1) → Point}

theorem Available.disjoint_first (h : Available G B Y i w E R Q a) (k : Fin j) :
    Disjoint (blockSites G (a 0)) (blockSites G (a k.succ)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  exact h.different 0 k.succ (Fin.succ_ne_zero _).symm
    (congrArg Prod.fst ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))

theorem Available.keep (h : Available G B Y i w E R Q a) :
    Available G B Y i w E R Q (fun k : Fin j => a k.succ) := by
  refine ⟨h.prior,h.rows,h.cols,fun k => h.grid _,fun k => h.free _,?_,
    fun k => h.fresh _,?_⟩
  · exact fun k l hkl => h.different _ _ (fun he => hkl (Fin.succ_injective _ he))
  · exact (Nat.add_le_add_right (Nat.le_succ _) _).trans h.cap

theorem Available.new_row (h : Available G B Y i w E R Q a)
    (hBY : Disjoint B Y) (hi : i ∉ Y) :
    (insert (a 0) R).card = R.card + 1 ∧
    Holes G (insert i (B ∪ (Y \ (E ∪ blockSites G (a 0))))) (insert (a 0) R) Prod.fst := by
  have hn : a 0 ∉ R := fun ha => h.fresh 0 _ ha rfl
  have he : E ⊆ E ∪ blockSites G (a 0) := subset_union_left
  have hs := insert_subset_insert i
    (union_subset_union (Subset.rfl (s := B)) (sdiff_subset_sdiff (Subset.rfl (s := Y)) he))
  refine ⟨card_insert_of_not_mem hn,insert_subset (h.grid 0) h.rows.inside,?_,?_⟩
  · intro x hx hp
    rcases mem_insert.mp hp with ha|hr
    · have hxV : x ∈ blockSites G (a 0) := mem_filter.mpr ⟨mem_univ _,ha⟩
      have hy := (mem_sdiff.mp (h.free 0 hxV)).1
      rcases mem_insert.mp hx with rfl|hx
      · exact hi hy
      rcases mem_union.mp hx with hb|hy'
      · exact disjoint_left.mp hBY hb hy
      exact (mem_sdiff.mp hy').2 (mem_union_right _ hxV)
    exact h.rows.unread _ (hs hx) hr
  · intro p hp q hq hpq
    rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
    · exact (hpq rfl).elim
    · exact h.fresh 0 _ hq
    · exact (h.fresh 0 _ hp).symm
    · exact h.rows.distinct _ hp _ hq hpq

/-- The remaining blocks are still available outside the enlarged prior
loss. The permanent column witnesses and the same cap are preserved. -/
theorem Available.erase (h : Available G B Y i w E R Q a)
    (hBY : Disjoint B Y) (hi : i ∉ Y) :
    Available G B Y i w (E ∪ blockSites G (a 0)) (insert (a 0) R) Q
      (fun k : Fin j => a k.succ) := by
  obtain ⟨hc,hr⟩ := h.new_row hBY hi
  refine ⟨union_subset h.prior ((h.free 0).trans sdiff_subset),hr,
    h.cols.mono (insert_subset_insert i (union_subset_union Subset.rfl
      (sdiff_subset_sdiff Subset.rfl subset_union_left))),
    h.keep.grid,?_,h.keep.different,?_,?_⟩
  · intro k x hx
    obtain ⟨hy,he⟩ := mem_sdiff.mp (h.free k.succ hx)
    refine mem_sdiff.mpr ⟨hy,fun h' => ?_⟩
    exact (mem_union.mp h').elim he (fun hx' => disjoint_left.mp (h.disjoint_first k) hx' hx)
  · intro k p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact h.different _ _ (Fin.succ_ne_zero _)
    · exact h.fresh _ _ hp
  · rw [hc]
    have := h.cap
    omega

end Branches

theorem absorb_once {x : ℝ} {u : ℕ}
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hcap : u ≤ w)
    (hx : x ≤ P.B * (sites L * exp (-P.lam*w) + P.v ^ u)) :
    x ≤ 2*P.B * P.ξ^u := by
  have hξ := P.discount.trans P.discount_le
  have h₁ := (BandAudit.window_budget w hwin P.window).trans
    (pow_le_pow_of_le_one hξ (P.gap.trans P.strict).le hcap)
  have h₂ := pow_le_pow_left₀ P.discount P.discount_le u
  exact hx.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) P.leaf_nn).trans_eq (by ring))

/-- The identity used after applying the two induction hypotheses, with
the additional unread row charged on the second branch alone. -/
theorem factor_step (P : Parameters) (j s t : ℕ) :
    (1-P.η) * (2*P.B * alpha P^j * P.ξ^(s+t)) +
      P.η/P.r * (2*P.B * alpha P^j * P.ξ^(s+1+t)) =
      2*P.B * alpha P^(j+1) * P.ξ^(s+t) := by
  rw [show s+1+t = s+t+1 by omega,pow_succ (alpha P),pow_succ P.ξ]
  unfold alpha
  ring

/-- S4, Eq. two. The only whole-loss input is a deterministic estimate
for prescribed unread witnesses. The proof is an induction on the ordered
family itself. Each step uses the first block with every later pick fixed. -/
theorem induction_on_first (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hu : CompactRate (D^2) P.r P.η)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hwhole : ∀ (A : Finset (Site L)) (S : Labels), A ⊆ Y →
      Holes G (insert i (B ∪ (Y \ A))) S Prod.fst →
      Holes G (insert i (B ∪ (Y \ A))) Q Prod.snd →
      meanResidual σ L d B (Y \ A) i ≤ P.B * (sites L * exp (-P.lam*w) + P.v^(S.card+Q.card)))
    {a : Fin j → Point} (h : Available G B Y i w E R Q a) :
    average (F σ d W B Y i) E (blocks G a) ≤
      2*P.B * alpha P^j * P.ξ^(R.card+Q.card) := by
  induction j generalizing E R with
  | zero =>
    rw [average_zero,(integral_F hσ hL hd W hBY i E).2,pow_zero,mul_one]
    exact absorb_once hwin (by simpa using h.cap) (hwhole E R h.prior h.rows h.cols)
  | succ j ih =>
    obtain ⟨hlo,hhi⟩ := blockSites_card_bounds G (h.grid 0)
    have hr := ((exp_pos _).trans_le P.window).trans P.gap
    have hstep := average_step (V := blocks G a) hσ hL hd hu W hBY hi
      (h.free 0) hlo hhi h.disjoint_first
    have h₀ := ih h.keep
    have h₁ := ih (h.erase hBY hi)
    rw [(h.new_row hBY hi).1] at h₁
    exact hstep.trans ((add_le_add
      (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr P.mix_le))
      (mul_le_mul_of_nonneg_left h₁ (div_nonneg P.mix.le hr.le))).trans_eq
        (factor_step P j R.card Q.card))

theorem relax (P : Parameters) (j u : ℕ) :
    2*P.B * alpha P^j * P.ξ^u ≤ 2*P.B * alpha P^(j+u) := by
  have hx := (exp_pos _).trans_le P.window
  have ha := BandAudit.contraction P.mix P.mix_le hx P.gap P.strict
  rw [pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ha.1 u)
    (mul_nonneg (mul_nonneg (by norm_num) P.leaf_nn) (pow_nonneg (alpha_bounds P).1.le _))

end
end Paper.RoutePrior
