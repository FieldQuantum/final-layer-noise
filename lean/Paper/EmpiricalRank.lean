import Paper.EmpiricalBinary

/-!
# SM S10. Exact binary rank test for the conditional error

At a positive-mass record the predicted bit is deterministic precisely
when adjoining its row does not increase the binary projection rank.
Otherwise a translation interchanges the two values in that record.
A site therefore contributes exactly one half when only the full context
determines its bit, and contributes zero in every other case.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.Sampler
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {p : (V → Bool) → ℝ}

def project (D : Submodule F (V → F)) (A : Finset V) : D →ₗ[F] (↥A → F) where
  toFun s i := s.val i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def observedRank (D : Submodule F (V → F)) (A : Finset V) : ℕ :=
  Module.finrank F (LinearMap.range (project D A))

omit [Fintype V] [DecidableEq V] in
theorem ker_iff (D : Submodule F (V → F)) (A : Finset V) (s : D) :
    s ∈ LinearMap.ker (project D A) ↔ ∀ i ∈ A, s.val i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i i.property

/-- Rank-nullity converts the test into a condition on translations that
do not change the given record. -/
theorem rank_iff (D : Submodule F (V → F)) (A : Finset V) (i : V) :
    observedRank D (insert i A) = observedRank D A ↔
      ∀ s ∈ D, (∀ j ∈ A, s j = 0) → s i = 0 := by
  have hle : LinearMap.ker (project D (insert i A)) ≤ LinearMap.ker (project D A) := by
    intro s hs
    rw [ker_iff] at *
    exact fun j hj => hs _ (mem_insert_of_mem hj)
  have ha := (project D A).finrank_range_add_finrank_ker
  have hb := (project D (insert i A)).finrank_range_add_finrank_ker
  unfold observedRank
  constructor
  · intro hr s hs hz
    have he := Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hm : (⟨s,hs⟩ : D) ∈ LinearMap.ker (project D (insert i A)) := by
      rw [he, ker_iff]
      exact hz
    exact (ker_iff _ _ _).mp hm i (mem_insert_self _ _)
  · intro h
    have he : LinearMap.ker (project D (insert i A)) = LinearMap.ker (project D A) := by
      refine le_antisymm hle ?_
      intro s hs
      rw [ker_iff] at hs ⊢
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact h s.val s.property hs
      · exact hs j hj
    rw [he] at hb
    omega

theorem rank_mono (D : Submodule F (V → F)) {A B : Finset V} (hBA : B ⊆ A) (i : V)
    (h : observedRank D (insert i B) = observedRank D B) :
    observedRank D (insert i A) = observedRank D A := by
  rw [rank_iff] at h ⊢
  exact fun s hs hA => h s hs (fun j hj => hA _ (hBA hj))

private theorem mass_pos (hp : ∀ x, 0 ≤ p x) {x : V → Bool} (hx : 0 < p x)
    (A : Finset V) : 0 < marginalOn p A x :=
  hx.trans_le (single_le_sum (fun y _ => hp y)
    (mem_filter.mpr ⟨mem_univ x, show agreeOn A x x from fun _ _ => rfl⟩))

theorem determined (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) (A : Finset V) (i : V) {x : V → Bool} (hx : 0 < p x)
    (h : observedRank (directions p) (insert i A) = observedRank (directions p) A) :
    condBitOn p A i x true = oneBit (x i) := by
  rw [rank_iff] at h
  have hz : marginalOn p A x * (oneBit (x i) - condBitOn p A i x true) = 0 := by
    rw [marginalOn, sum_mul, ← bit_centered p hp A i x]
    refine sum_congr rfl fun y hy => ?_
    rcases (hp y).eq_or_lt with hy₀ | hy₀
    · rw [← hy₀, zero_mul, zero_mul]
    have he := h _ (difference_mem hp sp hd hx hy₀)
      (fun j hj => by simp [difference, (mem_filter.mp hy).2 j hj])
    have hxy : x i = y i := by
      by_contra hne
      simp [difference, hne] at he
    rw [hxy]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mass_pos hp hx A).ne')).symm

theorem fair (hp : ∀ x, 0 ≤ p x) (A : Finset V) (i : V) {x : V → Bool} (hx : 0 < p x)
    (h : observedRank (directions p) (insert i A) ≠ observedRank (directions p) A) :
    condBitOn p A i x true = 1 / 2 := by
  rw [Ne, rank_iff] at h
  push_neg at h
  obtain ⟨s,hs,hA,hi⟩ := h
  let S := univ.filter (agreeOn A x)
  let c := condBitOn p A i x true
  have hmem (y) (hy : y ∈ S) : toggle s y ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    rw [toggle, if_pos (hA j hj)]
    exact (mem_filter.mp hy).2 j hj
  have h₀ : (∑ y ∈ S, p y * (oneBit (y i) - c)) = 0 := bit_centered p hp A i x
  have h₁ : (∑ y ∈ S, p y * (1 - oneBit (y i) - c)) = 0 := by
    rw [← h₀]
    refine sum_bij' (fun y _ => toggle s y) (fun y _ => toggle s y)
      hmem hmem (fun y _ => toggle_twice s y) (fun y _ => toggle_twice s y) ?_
    intro y _
    simp only [toggle_invariant hs]
    simp only [toggle, hi, ite_false]
    cases y i <;> norm_num [oneBit]
  have e : marginalOn p A x * (1 - 2 * c) = 0 := by
    have hh := congrArg₂ (· + ·) h₀ h₁
    dsimp only at hh
    rw [← sum_add_distrib, zero_add] at hh
    rw [marginalOn, sum_mul, ← hh]
    exact sum_congr rfl fun _ _ => by ring
  have he := (mul_eq_zero.mp e).resolve_left (mass_pos hp hx A).ne'
  change c = 1 / 2
  linarith

theorem conditional_rank (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) (A : Finset V) (i : V) {x : V → Bool} (hx : 0 < p x) :
    condBitOn p A i x true =
      if observedRank (directions p) (insert i A) = observedRank (directions p) A
      then oneBit (x i) else 1 / 2 := by
  split
  · exact determined hp sp hd A i hx ‹_›
  · exact fair hp A i hx ‹_›

def rankError (D : Submodule F (V → F)) (A B : Finset V) (i : V) : ℝ :=
  if observedRank D (insert i A) = observedRank D A ∧
      observedRank D (insert i B) ≠ observedRank D B then 1 / 2 else 0

theorem rank_error (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) {A B : Finset V} (hBA : B ⊆ A) (i : V) :
    (∑ x, p x * |condBitOn p A i x true - condBitOn p B i x true|) =
      rankError (directions p) A B i := by
  calc
    _ = ∑ x, p x * rankError (directions p) A B i := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hp x).eq_or_lt with hz | hx
      · rw [← hz, zero_mul, zero_mul]
      rw [conditional_rank hp sp hd A i hx, conditional_rank hp sp hd B i hx]
      have hm := rank_mono (directions p) hBA i
      unfold rankError
      split_ifs <;> first | tauto | (cases x i <;> norm_num [oneBit])
    _ = _ := by rw [← sum_mul, sp, one_mul]

section Row
variable {L : ℕ} {q : (Site L → Bool) → ℝ}

def rankSite (D : Submodule F (Site L → F)) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) : ℝ :=
  rankError D (T ∩ pastOf i) (retainedWindow T w i) i

/-- The numeric sum of the bit errors equals the binary-rank count on
this particular distribution. -/
theorem rank_sum (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1) (hd : DiscreteSpectrum q)
    (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, bitError q T w i) = ∑ i ∈ T, rankSite (directions q) T w i := by
  refine sum_congr rfl fun i hi => ?_
  have hh : retainedWindow T w i ⊆ T ∩ pastOf i :=
    inter_subset_inter Subset.rfl (windowOf_subset_pastOf w i)
  rw [bit_error_eq, deltaSite, if_pos hi, rankSite, ← rank_error hq sq hd hh i]
  simp only [abs_bit_spin, ← mul_div_assoc, ← sum_div]

end Row
end
end Paper.Empirical.Binary
