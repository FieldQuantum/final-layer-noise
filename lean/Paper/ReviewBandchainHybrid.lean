import Paper.BandChainSweep

/-!
# Exact one-step hybrid cost and conditional normalization in SM S2

The TV comparison keeps the entire prefix including the current bit in
the output. Thus the common suffix preserves the distance exactly. The
same argument gives normalization of a band on every earlier record,
independently of its Born mass.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open FinalLayer Finset Paper.Circuit Paper.Sampler Paper.BandChain
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem record_bit_iff (x y : V → Bool) (A : Finset V) :
    agreeOn A x y ↔ ∀ v ∈ A, signBit (y v) = signBit (x v) := by
  refine ⟨fun h v hv => congrArg signBit (h v hv), ?_⟩
  intro h v hv
  have he := h v hv
  cases hx : x v <;> cases hy : y v <;> norm_num [hx, hy, signBit] at he ⊢

theorem binary_tv (p q : ℝ) :
    tv (bit p) (bit q) = |bit p true - bit q true| := by
  rw [tv_bit, bit, bit, if_pos rfl, if_pos rfl]
  rw [show 2*p-1-(2*q-1) = -2*((1-p)-(1-q)) by ring, abs_mul]
  norm_num

/-- Normalization of a product conditional for each fixed earlier record.
Using an indicator keeps the earlier coordinates in the output. -/
theorem extensions {H W D : Finset V} (e : Fin n ≃ V)
    (hW : W ⊆ H) (hD : Disjoint H D)
    {q : V → (V → Bool) → ℝ} (hq : ∀ i ∈ D, Reads (seen e W D i) (q i))
    (z : ↥H → Bool) :
    records (H ∪ D) (fun x =>
      if Sampler.restrict H x = z then factors D q x else 0) = 1 := by
  let f := fun x : V → Bool => if Sampler.restrict H x = z then (1:ℝ) else 0
  have hf : Reads H f := by
    intro x y h
    have he : Sampler.restrict H x = Sampler.restrict H y :=
      funext fun v => (h v v.property).symm
    simp only [f,he]
  have hh : records H f = 1 := by
    have he (u : ↥H → Bool) : Sampler.restrict H (pad H u) = u := by
      funext v
      simp [Sampler.restrict,pad,v.property]
    simp [records,f,he]
  simpa only [f,ite_mul,one_mul,zero_mul] using (sum_kernel e hW hD hq hf).trans hh

theorem exact_extensions {H W D : Finset V} (e : Fin n ≃ V)
    (hW : W ⊆ H) (hD : Disjoint H D) (p : (V → Bool) → ℝ) (z : ↥H → Bool) :
    records (H ∪ D) (fun x =>
      if Sampler.restrict H x = z then conditional p e W D x else 0) = 1 :=
  extensions e hW hD (q := fun i => condFalseOn p (seen e W D i) i)
    (fun _ _ _ _ h => condFalseOn_congr h) z

theorem empty_conditional (p : (V → Bool) → ℝ) (e : Fin n ≃ V)
    (W : Finset V) (x : V → Bool) : conditional p e W ∅ x = 1 := by
  simp [conditional, factors]

variable {L : ℕ} {p : (Site L → Bool) → ℝ} {T : Finset (Site L)}
  {i : Site L} {w t : ℕ}

theorem suffix_reads (q : WindowRule L) (T H : Finset (Site L)) (w : ℕ)
    (j : Site L) :
    Reads (seen (rowMajor L) H (T \ H) j) (rule q T w j) := by
  intro x y h
  apply q.congr
  intro k hk
  obtain ⟨hkT,hkw⟩ := mem_inter.mp hk
  apply h
  by_cases hkH : k ∈ H
  · exact mem_union_left _ hkH
  exact mem_union_right _ (mem_inter.mpr
    ⟨mem_sdiff.mpr ⟨hkT,hkH⟩,windowOf_subset_pastOf w j hkw⟩)

theorem suffix_normalized (q : WindowRule L) {H : Finset (Site L)}
    (hH : H ⊆ T) (w : ℕ) (z : ↥H → Bool) :
    records T (fun x => if Sampler.restrict H x = z then factors (T \ H) (rule q T w) x
      else 0) = 1 := by
  have h := extensions (rowMajor L) Subset.rfl disjoint_sdiff
    (fun j _ => suffix_reads q T H w j) z
  rwa [union_sdiff_of_subset hH] at h

theorem hybrid_split (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (T : Finset (Site L)) (w : ℕ) (ht : t ≤ L*L) (z : ↥T → Bool) :
    let H := T ∩ prefixSites L t
    q.hybrid p T w t z =
      marginalOn p H (pad T z) * factors (T \ H) (rule q T w) (pad T z) := by
  intro H
  have hH : H ⊆ T := inter_subset_left
  rw [WindowRule.hybrid, ← prod_sdiff hH, mul_comm,
    ← exact_prefix_prod hp hs T t ht]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    rw [if_pos (mem_filter.mp (mem_inter.mp hj).2).2]
  · refine prod_congr rfl fun j hj => ?_
    have hn : ¬ ((rowMajor L).symm j).val < t :=
      fun h => (mem_sdiff.mp hj).2
        (mem_inter.mpr ⟨(mem_sdiff.mp hj).1,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rw [if_neg hn]
    rfl

/-- Pointwise hybrid difference. The chosen bit has row-major rank t.
The suffix starts strictly after it. -/
theorem hybrid_difference (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (T : Finset (Site L)) (w : ℕ) (ht : t < L*L)
    (hi : rowMajor L ⟨t,ht⟩ ∈ T) (z : ↥T → Bool) :
    let i := rowMajor L ⟨t,ht⟩
    let H := T ∩ pastOf i
    let x := pad T z
    q.hybrid p T w (t+1) z - q.hybrid p T w t z =
      marginalOn p H x *
        (condBitOn p H i x (x i) - q.kernel (retainedWindow T w i) i x (x i)) *
        factors (T \ insert i H) (rule q T w) x := by
  intro i H x
  have he : T ∩ prefixSites L t = H := by
    rw [← pastOf_eq_prefixSites ht]
  have he' : T ∩ prefixSites L (t+1) = insert i H := by
    rw [prefixSites_succ ht, inter_insert_of_mem hi, he]
  have hn : i ∉ H := fun h => not_mem_pastOf i (mem_inter.mp h).2
  have htail : T \ H = insert i (T \ insert i H) := by
    ext j
    by_cases h : j = i
    · simp [h,hn,hi,i]
    simp [h]
  have hfactor : factors (T \ H) (rule q T w) x =
      q.kernel (retainedWindow T w i) i x (x i) * factors (T \ insert i H) (rule q T w) x := by
    rw [htail,factors,prod_insert (by simp)]
    rfl
  rw [hybrid_split hp hs q T w (Nat.succ_le_of_lt ht), hybrid_split hp hs q T w ht.le,
    he, he', ← marginalOn_mul_condBitOn hp, hfactor]
  ring

private theorem weighted_gap (hp : ∀ x, 0 ≤ p x)
    {H : Finset (Site L)} (hn : i ∉ H)
    {q : (Site L → Bool) → ℝ} (hq : Reads H q) :
    records (insert i H) (fun x =>
      |marginalOn p H x * (condBitOn p H i x (x i) - bit (q x) (x i))|) =
      shift p H i q := by
  have hread : Reads H (fun x => |condSpinOn p H i x - (2*q x - 1)|) := by
    intro x y h
    dsimp only
    rw [condSpinOn_congr h,hq h]
  rw [records_insert hn, shift, ← records_marginal p H hread]
  refine congrArg (records H) ?_
  funext x
  have hgap (b : Bool) :
      |marginalOn p H (Function.update x i b) *
        (condBitOn p H i (Function.update x i b) (Function.update x i b i) -
          bit (q (Function.update x i b)) (Function.update x i b i))| =
        marginalOn p H x * |condBitOn p H i x b - bit (q x) b| := by
    have ha := reads_update hn x b
    rw [← marginalOn_congr ha, ← condBitOn_congr ha, ← hq ha, Function.update_self,
      abs_mul, abs_of_nonneg (marginalOn_nonneg hp H x)]
  simp only [hgap, ← Finset.mul_sum]
  apply congrArg (marginalOn p H x * ·)
  have ht := tv_bit (condFalseOn p H i x) (q x)
  unfold tv at ht
  exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp ht

/-- Exact cost, also for any normalized implementation of a moving
window kernel. The delta uses the exact prefix distribution. -/
theorem window_hybrid_tv (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (T : Finset (Site L)) (w : ℕ) (ht : t < L*L) :
    tv (q.hybrid p T w (t+1)) (q.hybrid p T w t) =
      q.delta p T w (rowMajor L ⟨t,ht⟩) / 2 := by
  let i := rowMajor L ⟨t,ht⟩
  by_cases hi : i ∈ T
  · let H := T ∩ pastOf i
    let E := insert i H
    let f := fun x => |marginalOn p H x *
      (condBitOn p H i x (x i) - q.kernel (retainedWindow T w i) i x (x i))|
    have hH : H ⊆ T := inter_subset_left
    have hE : E ⊆ T := insert_subset hi hH
    have hW : retainedWindow T w i ⊆ H := inter_subset_inter Subset.rfl
      (windowOf_subset_pastOf w i)
    have hq : Reads H (rule q T w i) := by
      intro x y h
      exact q.congr fun j hj => h j (hW hj)
    have hf : Reads E f := by
      intro x y h
      have ha : agreeOn H x y := fun j hj => h j (mem_insert_of_mem hj)
      have hb : agreeOn (retainedWindow T w i) x y := fun j hj => ha j (hW hj)
      simp only [f,marginalOn_congr ha, condBitOn_congr ha,q.kernel_congr hb,
        h i (mem_insert_self _ _)]
    have hn : i ∉ H := fun h => not_mem_pastOf i (mem_inter.mp h).2
    have htail := sum_kernel (rowMajor L) Subset.rfl disjoint_sdiff
      (fun j _ => suffix_reads q T E w j) hf
    rw [union_sdiff_of_subset hE] at htail
    rw [tv,WindowRule.delta,if_pos hi]
    apply congrArg (· / (2:ℝ))
    refine Eq.trans ?_ (htail.trans (weighted_gap hp hn hq))
    refine sum_congr rfl fun z _ => ?_
    have hnonneg : 0 ≤ factors (T \ E) (rule q T w) (pad T z) :=
      prod_nonneg fun _ _ => q.kernel_nonneg _ _ _ _
    rw [hybrid_difference hp hs q T w ht hi,abs_mul, abs_of_nonneg hnonneg]
  · have he : T ∩ prefixSites L (t+1) = T ∩ prefixSites L t := by
      rw [prefixSites_succ ht]
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · change j ≠ rowMajor L ⟨t,ht⟩ at hj
        simp [hj]
    have eq : q.hybrid p T w (t+1) = q.hybrid p T w t := by
      funext z
      rw [hybrid_split hp hs q T w (Nat.succ_le_of_lt ht),hybrid_split hp hs q T w ht.le,he]
    rw [eq,WindowRule.delta,if_neg hi]
    simp [tv]

theorem hybrid_tv (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) (ht : t < L*L) :
    tv (hybridDist p T w (t+1)) (hybridDist p T w t) =
      deltaSite p T w (rowMajor L ⟨t,ht⟩) / 2 :=
  window_hybrid_tv hp hs (WindowRule.exactRule hp) T w ht

end
end Paper.ReviewBandchain
