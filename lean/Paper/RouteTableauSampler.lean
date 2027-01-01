import Paper.RouteTableauPrediction
import Paper.RouteClifford

/-!
# The parity sampler after site loss

Window records can have zero target probability. The first such window on
a proposed string already forces a zero transition at an earlier site.
Consequently the parity sampler can omit any explicit consistency check,
while matching the whole window law, including its zero probabilities.
-/

set_option autoImplicit false
namespace Paper.RouteTableau

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical.Binary
noncomputable section

variable {L d : ℕ} {p : (Site L → Bool) → ℝ}

private theorem previous {T : Finset (Site L)} {w : ℕ} {i : Site L}
    (h : (retainedWindow T w i).Nonempty) :
    ∃ j ∈ T, (rowMajor L).symm j < (rowMajor L).symm i ∧
      retainedWindow T w i ⊆ insert j (retainedWindow T w j) := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ (rowMajor L).symm h
  have ht := mem_inter.mp hj
  have hj' := (mem_filter.mp ((mem_filter.mp ht.2).1)).2
  have hrow : j.1.val ≤ i.1.val := by
    have hd : (rowMajor L ((rowMajor L).symm j)).1.val ≤
        (rowMajor L ((rowMajor L).symm i)).1.val :=
      Nat.div_le_div_right (Fin.le_def.mp hj'.le)
    simpa using hd
  refine ⟨j,ht.1,hj',fun k hk => ?_⟩
  rcases (hmax k hk).eq_or_lt with he | hl
  · exact mem_insert.mpr (Or.inl ((rowMajor L).symm.injective he))
  · obtain ⟨hk',hw⟩ := mem_inter.mp hk
    exact mem_insert_of_mem (mem_inter.mpr ⟨hk',mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,hrow.trans (mem_filter.mp hw).2⟩⟩)

/-- A null window is unreachable from positive conditional transitions.
The total prefix can be impossible while all its individual windows are
still possible. -/
theorem null_window (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) (x : Site L → Bool)
    (h : ¬ ∀ i ∈ T, 0 < marginalOn p (retainedWindow T w i) x) :
    ∃ j ∈ T, 0 < marginalOn p (retainedWindow T w j) x ∧
      condBitOn p (retainedWindow T w j) j x (x j) = 0 := by
  classical
  let bad := T.filter fun i => ¬ 0 < marginalOn p (retainedWindow T w i) x
  have hb : bad.Nonempty := by
    by_contra hn
    exact h fun i hi => by_contra fun h' => hn ⟨i,mem_filter.mpr ⟨hi,h'⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ (rowMajor L).symm hb
  have hi' := (mem_filter.mp hi).2
  have hne : (retainedWindow T w i).Nonempty := by
    by_contra hn
    apply hi'
    have hem : univ.filter (agreeOn (∅ : Finset (Site L)) x) = univ := by
      ext; simp [agreeOn]
    rw [not_nonempty_iff_eq_empty.mp hn,marginalOn,hem,sp]
    exact zero_lt_one
  obtain ⟨j,hj,hl,hsub⟩ := previous hne
  have hpos : 0 < marginalOn p (retainedWindow T w j) x := by
    by_contra hh
    exact not_le_of_gt hl (hmin j (mem_filter.mpr ⟨hj,hh⟩))
  refine ⟨j,hj,hpos,?_⟩
  by_contra hn
  have hc := lt_of_le_of_ne (condBitOn_nonneg hp (retainedWindow T w j) j x (x j)) (Ne.symm hn)
  have hx := mul_pos hpos hc
  rw [marginalOn_mul_condBitOn hp] at hx
  obtain ⟨y,hy,hy'⟩ := record_lift hp hx
  apply hi'
  exact hy'.trans_le (single_le_sum (fun a _ => hp a)
    (mem_filter.mpr ⟨mem_univ _,fun k hk => hy k (hsub hk)⟩))

/-- SM S2, arbitrary fallback. For any finite law, agreeing on every
positive window record suffices for equality of the entire product.
Even the values on unreachable inputs need no bound for this identity. -/
theorem fallback_independent (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) (K : Site L → (Site L → Bool) → Bool → ℝ)
    (hk : ∀ i ∈ T, ∀ x, 0 < marginalOn p (retainedWindow T w i) x →
      ∀ b, K i x b = condBitOn p (retainedWindow T w i) i x b) :
    (fun z => ∏ i ∈ T, K i (pad T z) (pad T z i)) = rowSampler p T w := by
  funext z
  rw [rowSampler]
  by_cases h : ∀ i ∈ T, 0 < marginalOn p (retainedWindow T w i) (pad T z)
  · exact prod_congr rfl fun i hi => hk i hi _ (h i hi) _
  · obtain ⟨j,hj,hpos,hz⟩ := null_window hp sp T w (pad T z) h
    exact (prod_eq_zero hj ((hk j hj _ hpos _).trans hz)).trans (prod_eq_zero hj hz).symm

/-- This law uses only per-site signed parity predictions and fair coins. -/
def generated (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ)
    (z : ↥T → Bool) : ℝ :=
  ∏ i ∈ T, chance (predict (table gs) (gs.map encode) T w i (pad T z)) (pad T z i)

theorem generated_law (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    generated gs T w = rowSampler (run gs).law T w :=
  fallback_independent (run gs).law_nonneg (run gs).law_sum T w
    (fun i x => chance (predict (table gs) (gs.map encode) T w i x))
    (fun i _ x hx b => predict_bit gs T w i x b hx)

theorem full_window (T : Finset (Site L)) (i : Site L) :
    retainedWindow T L i = T ∩ pastOf i := by
  have hi (j : Site L) : i.1.val ≤ j.1.val + L := by have := i.1.isLt; omega
  simp [retainedWindow,windowOf,hi]

theorem generated_full (gs : List (Pulse (Site L))) (T : Finset (Site L)) :
    generated gs T L = marginalDist (run gs).law T := by
  rw [generated_law]
  funext z
  have he := exact_prefix_prod (run gs).law_nonneg (run gs).law_sum T (L*L) le_rfl (pad T z)
  rw [prefixSites_full,inter_univ] at he
  simpa only [rowSampler,full_window,marginalDist] using he

open Classical in
/-- For one fixed mask and trajectory the TV equals the probability of
violating at least one signed retained parity. -/
theorem rejection (gs : List (Pulse (Site L))) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist (run gs).law T) (generated gs T w) =
      ∑ z ∈ univ.filter (fun z => ¬ accepts gs T (pad T z)), generated gs T w z := by
  rw [generated_law,(Paper.RouteClifford.retained_tv (run gs).law_nonneg
    (run gs).law_sum (run_spectrum gs) T w).1]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  have h := marginalOn_nonneg (run gs).law_nonneg T (pad T z)
  simp only [mem_filter,mem_univ,true_and,accepts_iff,marginalDist,not_lt]
  exact ⟨fun e => e.le,fun h' => le_antisymm h' h⟩

/-- Both the full retained law and the window law of a physical Clifford
circuit are realized by the same predictor under an arbitrary erasure mask. -/
theorem site_loss (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) (S : Finset (Site L)) (w : ℕ) :
    let T := univ \ S
    generated (clean U hu) T L = marginalDist (circuitBorn L d U) T ∧
      generated (clean U hu) T w = rowSampler (circuitBorn L d U) T w := by
  intro T
  rw [generated_full,generated_law,clean_law]
  exact ⟨rfl,rfl⟩

end
end Paper.RouteTableau
