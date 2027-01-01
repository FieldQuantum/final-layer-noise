import Paper.BandChainOrder

/-!
# Two chain rules on a single band

The first comparison uses the full history H and an arbitrary block order.
The second uses only W from H, and the order of the implemented kernels.
Both terms are bounded by expectations in the original law p.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Sampler
noncomputable section

/-- One binary step in the unnormalized L¹ distance. -/
theorem bit_step {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q ∧ q ≤ 1) (b r : ℝ) :
    (∑ t, |a * bit r t - b * bit q t|) ≤
    |a - b| + a * |(2*r - 1) - (2*q - 1)| := by
  have hq0 (t : Bool) : 0 ≤ bit q t := by
    cases t
    · exact hq.1
    · exact sub_nonneg.mpr hq.2
  have hsum : ∑ t, bit q t = 1 := by simp [bit]
  have hbit : (∑ t, |bit r t - bit q t|) = |(2*r - 1) - (2*q - 1)| := by
    have h := tv_bit r q
    unfold tv at h
    linarith
  calc
    _ ≤ ∑ t, (|a - b| * bit q t + a * |bit r t - bit q t|) := by
      apply sum_le_sum
      intro t _
      refine (abs_sub_le (a * bit r t) (a * bit q t) (b * bit q t)).trans_eq ?_
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg (hq0 t), add_comm]
    _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hbit, mul_one]

variable {V : Type} [DecidableEq V] {n : ℕ}

/-- L¹ distance of laws written as functions of ambient bit strings. -/
def l1 (A : Finset V) (f g : (V → Bool) → ℝ) : ℝ :=
  records A (fun x => |f x - g x|)

theorem l1_triangle (A : Finset V) (f g h : (V → Bool) → ℝ) :
    l1 A f h ≤ l1 A f g + l1 A g h := by
  unfold l1
  rw [← records_add]
  exact records_mono A fun x => abs_sub_le _ _ _

theorem l1_insert {A : Finset V} {i : V} (hi : i ∉ A)
    {f g r q : (V → Bool) → ℝ} (hf : Reads A f) (hg : Reads A g)
    (hr : Reads A r) (hq : Reads A q) (hpos : ∀ x, 0 ≤ f x)
    (hbound : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    l1 (insert i A) (fun x => f x * bit (r x) (x i)) (fun x => g x * bit (q x) (x i)) ≤
      l1 A f g + records A (fun x => f x * |(2*r x - 1) - (2*q x - 1)|) := by
  unfold l1
  rw [records_insert hi, ← records_add]
  apply records_mono
  intro x
  dsimp only
  refine le_trans (le_of_eq ?_) (bit_step (hpos x) (hbound x) (g x) (r x))
  apply sum_congr rfl
  intro b _
  have h := reads_update hi x b
  rw [← hf h, ← hg h, ← hr h, ← hq h, Function.update_self]

variable [Fintype V] {p : (V → Bool) → ℝ}

/-- Physical expectation of the one-site absolute spin shift. -/
def shift (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (q : (V → Bool) → ℝ) : ℝ :=
  ∑ x, p x * |condSpinOn p A i x - (2*q x - 1)|

/-- The increment for a site appended after the ordered prefix D. -/
theorem append_bit (hp : ∀ x, 0 ≤ p x)
    (e : Fin n ≃ V) {H W D : Finset V} (hW : W ⊆ H) (hD : Disjoint H D)
    {i : V} (hi : i ∉ H ∪ D) {g q : (V → Bool) → ℝ}
    (hg : Reads (H ∪ D) g) (hq : Reads (W ∪ D) q) (hb : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    l1 (insert i (H ∪ D))
      (fun x => marginalOn p H x * conditional p e W D x *
        condBitOn p (W ∪ D) i x (x i))
      (fun x => g x * bit (q x) (x i)) ≤
    l1 (H ∪ D) (fun x => marginalOn p H x * conditional p e W D x) g +
      shift p (W ∪ D) i q := by
  have hsub : W ∪ D ⊆ H ∪ D := union_subset_union hW Subset.rfl
  have hleft : Reads (H ∪ D) (fun x => marginalOn p H x * conditional p e W D x) :=
    Reads.mul (Reads.mono (fun _ _ h => marginalOn_congr h) subset_union_left)
      ((conditional_reads p e W D).mono hsub)
  have hright : Reads (W ∪ D) (condFalseOn p (W ∪ D) i) :=
    fun _ _ h => condFalseOn_congr h
  have hshift : Reads (W ∪ D) (fun x => |condSpinOn p (W ∪ D) i x - (2*q x - 1)|) := by
    intro x y h
    dsimp only
    rw [condSpinOn_congr h, hq h]
  refine (l1_insert hi hleft hg (hright.mono hsub) (hq.mono hsub)
    (fun x => mul_nonneg (marginalOn_nonneg hp H x) (conditional_nonneg hp e W D x))
    hb).trans_eq ?_
  exact congrArg (_ + ·) (prefix_weight hp hW hD e hshift)

/-- Compare the conditional from W against a sequence of arbitrary binary
kernels. The initial right law g on H may differ from the true history law. -/
theorem chain (hp : ∀ x, 0 ≤ p x) (e : Fin n ≃ V) {H W D : Finset V}
    (hW : W ⊆ H) (hD : Disjoint H D) {g : (V → Bool) → ℝ} (hg : Reads H g)
    {q : V → (V → Bool) → ℝ} (hread : ∀ i ∈ D, Reads (seen e W D i) (q i))
    (hb : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1) :
    l1 (H ∪ D) (fun x => marginalOn p H x * conditional p e W D x)
      (fun x => g x * factors D q x) ≤
    l1 H (marginalOn p H) g + ∑ i ∈ D, shift p (seen e W D i) i (q i) := by
  induction D using orderInduct e with
  | base => simp [conditional, factors]
  | step i D hi hlast ih =>
    obtain ⟨hiH,hD'⟩ := disjoint_insert_right.mp hD
    have hread' (j : V) (hj : j ∈ D) : Reads (seen e W D j) (q j) := by
      rw [← seen_earlier (hlast j hj)]
      exact hread j (mem_insert_of_mem hj)
    have hqi : Reads (W ∪ D) (q i) := by
      rw [← seen_last hlast W]
      exact hread i (mem_insert_self _ _)
    have hprev : Reads (H ∪ D) (fun x => g x * factors D q x) := by
      refine Reads.mul (hg.mono subset_union_left) (factors_reads subset_union_right ?_)
      exact fun j hj => (hread' j hj).mono ((seen_subset e W D j).trans
        (union_subset_union hW Subset.rfl))
    have hstep := append_bit hp e hW hD' (i := i) (by simp [hi, hiH]) hprev hqi (hb i)
    have hprefix := ih hD' hread'
    have hright (x : V → Bool) :
        g x * factors (insert i D) q x = g x * factors D q x * bit (q i x) (x i) := by
      unfold factors
      rw [prod_insert hi, mul_comm (bit _ _), mul_assoc]
    have hleft (x : V → Bool) :
        marginalOn p H x * conditional p e W (insert i D) x =
        marginalOn p H x * conditional p e W D x * condBitOn p (W ∪ D) i x (x i) := by
      rw [conditional_insert p hi hlast, mul_assoc]
    have hsum : (∑ j ∈ D, shift p (seen e W (insert i D) j) j (q j)) =
        ∑ j ∈ D, shift p (seen e W D j) j (q j) :=
      sum_congr rfl fun j hj => by rw [seen_earlier (hlast j hj)]
    simp only [union_insert, hleft, hright, sum_insert hi, hsum, seen_last hlast W]
    rw [add_comm (shift _ _ _ _), ← add_assoc]
    exact hstep.trans (add_le_add_right hprefix _)

end
end Paper.BandChain
