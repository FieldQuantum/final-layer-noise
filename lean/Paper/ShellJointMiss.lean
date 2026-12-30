import Paper.ShellJointSelected
import Paper.ShellJointNumbers

/-!
# First missed shells

A single inactive center has a unique first miss. Repeated inactive centers
are indexed by a set M. Their missed regions are united, so the same averaging
projection may be used at multiple centers without any multiplicity cost.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real MeasureTheory FinalLayer Paper.DepthProof
open scoped Classical
noncomputable section

variable {I Ω : Type*} [DecidableEq I]
  {N : ℕ} {Q : Point → ℕ → Finset I} {W M : Finset Point}

omit [DecidableEq I] in
theorem mem_active {v : Point} {S : Finset I} :
    v ∈ active N Q S ↔ v ∈ grid N ∧ ∀ a ∈ Icc 1 6000, ¬Disjoint (Q v a) S := by
  simp only [DepthProof.active, mem_filter]

def firstMiss (Q : Point → ℕ → Finset I) (v : Point) (a : ℕ) (p : SupportPair I) : Prop :=
  Disjoint (Q v a) (occupied p) ∧
    ∀ b ∈ Ico 1 a, ¬Disjoint (Q v b) (occupied p)

theorem firstMiss_unique (Q : Point → ℕ → Finset I) (v : Point)
    {a b : ℕ} (ha : a ∈ Icc 1 6000) (hb : b ∈ Icc 1 6000)
    (p : SupportPair I) (h : firstMiss Q v a p) (h' : firstMiss Q v b p) : a = b := by
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (h'.2 a (mem_Ico.mpr ⟨(mem_Icc.mp ha).1,hlt⟩) h.1).elim
  · exact he
  · exact (h.2 b (mem_Ico.mpr ⟨(mem_Icc.mp hb).1,hgt⟩) h'.1).elim

theorem inactive_iff (Q : Point → ℕ → Finset I) {v : Point} (hv : v ∈ grid N)
    (p : SupportPair I) :
    v ∉ active N Q (occupied p) ↔ ∃ a ∈ Icc 1 6000, firstMiss Q v a p := by
  constructor
  · intro hn
    let misses := (Icc 1 6000).filter fun a => Disjoint (Q v a) (occupied p)
    have hne : misses.Nonempty := by
      by_contra hempty
      exact hn (mem_active.mpr ⟨hv, fun a ha hd =>
        hempty ⟨a,mem_filter.mpr ⟨ha,hd⟩⟩⟩)
    obtain ⟨ha,hd⟩ := mem_filter.mp (min'_mem misses hne)
    refine ⟨_,ha,hd,?_⟩
    intro b hb hbad
    obtain ⟨hbl,hba⟩ := mem_Ico.mp hb
    have hb' : b ∈ misses := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hbl, hba.le.trans (mem_Icc.mp ha).2⟩, hbad⟩
    exact not_le_of_gt hba (min'_le misses b hb')
  · rintro ⟨a,ha,hd,_⟩ h
    exact (mem_active.mp h).2 a ha hd

/-- Active centers require all shells. Inactive centers require only
shells strictly before their specified first miss. -/
def required (W : Finset Point) (a : Point → ℕ) (v : Point) : Finset ℕ :=
  if v ∈ W then Icc 1 6000 else Ico 1 (a v)

theorem required_subset {a : Point → ℕ} (ha : ∀ v ∈ M, a v ∈ Icc 1 6000)
    (v : Point) (hv : v ∈ W ∪ M) :
    required W a v ⊆ Icc 1 6000 := by
  by_cases h : v ∈ W
  · rw [required, if_pos h]
  rw [required, if_neg h]
  intro b hb
  obtain ⟨hl,hu⟩ := mem_Ico.mp hb
  exact mem_Icc.mpr ⟨hl,hu.le.trans (mem_Icc.mp (ha v ((mem_union.mp hv).resolve_left h))).2⟩

theorem required_count (W M : Finset Point) (a : Point → ℕ) :
    6000 * W.card ≤ (hits (W ∪ M) (required W a)).card := by
  have hsub : hits W (fun _ => Icc 1 6000) ⊆ hits (W ∪ M) (required W a) := by
    intro e he
    obtain ⟨hv,ha⟩ := mem_sigma.mp he
    refine mem_sigma.mpr ⟨mem_union.mpr (Or.inl hv),?_⟩
    rw [required, if_pos hv]
    exact ha
  simpa only [hits, card_sigma, Nat.card_Icc, sum_const, smul_eq_mul,
    Nat.add_sub_cancel, Nat.mul_comm W.card] using card_le_card hsub

def misses (Q : Point → ℕ → Finset I) (M : Finset Point) (a : Point → ℕ) : Finset I :=
  M.biUnion fun v => Q v (a v)

theorem firstMiss_test (hW : W ⊆ grid N) (hd : Disjoint W M) (Q : Point → ℕ → Finset I)
    (a : Point → ℕ) (p : SupportPair I) :
    (W ⊆ active N Q (occupied p) ∧ ∀ v ∈ M, firstMiss Q v (a v) p) ↔
      test Q (hits (W ∪ M) (required W a)) (occupied p) ∧
        Disjoint (misses Q M a) (occupied p) := by
  rw [test_iff, misses, disjoint_biUnion_left]
  constructor
  · rintro ⟨hact,hfirst⟩
    refine ⟨?_,fun v hv => (hfirst v hv).1⟩
    intro v hv
    by_cases hv' : v ∈ W
    · rw [required, if_pos hv']
      exact (mem_active.mp (hact hv')).2
    · rw [required, if_neg hv']
      exact (hfirst v ((mem_union.mp hv).resolve_left hv')).2
  · rintro ⟨hreq,hmiss⟩
    constructor
    · intro v hv
      have h := hreq v (mem_union.mpr (Or.inl hv))
      rw [required, if_pos hv] at h
      exact mem_active.mpr ⟨hW hv,h⟩
    · intro v hv
      have h := hreq v (mem_union.mpr (Or.inr hv))
      rw [required, if_neg (disjoint_right.mp hd hv)] at h
      exact ⟨hmiss v hv,h⟩

variable [Fintype I] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {m : Ω → Finset I → ℝ} {x : ℝ}

/-- All misses can be contracted as one projection. Each selected center
still has a specified shell missing on both copies. -/
theorem fixed_misses (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) (hW : W ⊆ grid N) (hM : M ⊆ grid N) (hd : Disjoint W M)
    (hm : M.card ≤ 4*W.card) (hside : ∀ v ∈ W, ∃ w ∈ M, side v w)
    (a : Point → ℕ) (ha : ∀ v ∈ M, a v ∈ Icc 1 6000) :
    charge ν m i j (fun p => W ⊆ active N Q (occupied p) ∧
      ∀ v ∈ M, firstMiss Q v (a v) p) ≤ branchBudget x W.card := by
  have hex : ∀ v ∈ W ∪ M, ∃ w ∈ M, w = v ∨ side v w := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨w,hw,hs⟩ := hside v hv
      exact ⟨w,hw,Or.inr hs⟩
    · exact ⟨v,hv,Or.inl rfl⟩
  choose! z hz hs using hex
  let Z := fun v => Q (z v) (a (z v))
  have hZ : ∀ v ∈ W ∪ M, ∃ w ∈ grid N, (w = v ∨ side v w) ∧
      ∃ b ∈ Icc 1 6000, Z v = Q w b :=
    fun v hv => ⟨z v,hM (hz v hv),hs v hv,_,ha _ (hz v hv),rfl⟩
  have hD : ∀ v ∈ W ∪ M, Z v ⊆ misses Q M a :=
    fun v hv _ ht => mem_biUnion.mpr ⟨z v, hz v hv, ht⟩
  have hu : (W ∪ M).card ≤ 5*W.card := (card_union_le W M).trans (by omega)
  rw [show (fun p => W ⊆ active N Q (occupied p) ∧ ∀ v ∈ M, firstMiss Q v (a v) p) =
    (fun p => test Q (hits (W ∪ M) (required W a)) (occupied p) ∧
      Disjoint (misses Q M a) (occupied p))
    from funext fun p => propext (firstMiss_test hW hd Q a p)]
  exact (all_hits hf hc i j (union_subset hW hM) (required_subset ha) hZ hD).trans
    (branch_cost hx hu (required_count W M a))

/-- Sum the first-miss alternatives on distinct inactive centers. A center
prescribed as both active and inactive forces the multiplier to vanish. -/
theorem inactive_cost (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) (hW : W ⊆ grid N) (hM : M ⊆ grid N)
    (hm : M.card ≤ 4*W.card) (hside : ∀ v ∈ W, ∃ w ∈ M, side v w) :
    charge ν m i j (fun p => W ⊆ active N Q (occupied p) ∧
      ∀ v ∈ M, v ∉ active N Q (occupied p)) ≤ missBudget x W.card := by
  have h := charge_signed hf i j
  by_cases hd : Disjoint W M
  · have he : (fun p => W ⊆ active N Q (occupied p) ∧
        ∀ v ∈ M, v ∉ active N Q (occupied p)) =
        (fun p => W ⊆ active N Q (occupied p) ∧
          ∀ v ∈ M, ∃ a ∈ Icc 1 6000, firstMiss Q v a p) := by
      funext p
      exact propext (and_congr_right fun _ => forall_congr' fun v => forall_congr'
        fun hv => inactive_iff Q (hM hv) p)
    rw [he]
    have hcst := h.assign M (Icc 1 6000)
      (fun p => W ⊆ active N Q (occupied p)) (firstMiss Q)
      (fun v _ _ ha _ hb => firstMiss_unique Q v ha hb)
      (fixed_misses hx hf hc i j hW hM hd hm hside)
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_ofNat] at hcst
    exact hcst.trans (first_count x hm)
  · have he : (fun p => W ⊆ active N Q (occupied p) ∧
        ∀ v ∈ M, v ∉ active N Q (occupied p)) = (fun _ => False) := by
      funext p
      apply propext
      exact iff_false_intro fun hh => hd (disjoint_left.mpr fun v hv hm' =>
        hh.2 v hm' (hh.1 hv))
    rw [he,h.zero]
    exact missBudget_nonneg _ _

end
end Paper.ShellJoint
