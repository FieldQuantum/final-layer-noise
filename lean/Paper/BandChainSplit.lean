import Paper.BandChainCompare

/-!
# Weighted band split

All quantities in this file are L¹ distances, so the conversion to TV is
made once, after the sum over bands. Kernels are normalized even on an
earlier record with no probability under the true law.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Sampler
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
  {H W D : Finset V} {p : (V → Bool) → ℝ} {q : V → (V → Bool) → ℝ}

/-- Summing a normalized product kernel over the band leaves any statistic
of its earlier record unchanged. The statistic may be a point indicator. -/
theorem sum_kernel (e : Fin n ≃ V) (hW : W ⊆ H) (hD : Disjoint H D)
    (hread : ∀ i ∈ D, Reads (seen e W D i) (q i))
    {f : (V → Bool) → ℝ} (hf : Reads H f) :
    records (H ∪ D) (fun x => f x * factors D q x) = records H f := by
  induction D using orderInduct e with
  | base => simp [factors]
  | step i D hi hlast ih =>
    obtain ⟨hiH,hD'⟩ := disjoint_insert_right.mp hD
    have hread' (j : V) (hj : j ∈ D) : Reads (seen e W D j) (q j) := by
      rw [← seen_earlier (hlast j hj)]
      exact hread j (mem_insert_of_mem hj)
    have hsub : W ∪ D ⊆ H ∪ D := union_subset_union hW Subset.rfl
    have hqi : Reads (H ∪ D) (q i) := by
      apply Reads.mono _ hsub
      rw [← seen_last hlast W]
      exact hread i (mem_insert_self _ _)
    have hd : Reads (H ∪ D) (factors D q) :=
      factors_reads subset_union_right fun j hj =>
        (hread' j hj).mono ((seen_subset e W D j).trans hsub)
    have hi' : i ∉ H ∪ D := by simp [hi, hiH]
    rw [union_insert, records_insert hi', ← ih hD' hread']
    apply congrArg (records (H ∪ D))
    funext x
    have hterm (b : Bool) :
        f (Function.update x i b) * factors (insert i D) q (Function.update x i b) =
        f x * factors D q x * bit (q i x) b := by
      have hx := reads_update hi' x b
      have hfac : factors (insert i D) q (Function.update x i b) =
          bit (q i x) b * factors D q x := by
        rw [hd hx]
        unfold factors
        rw [prod_insert hi, ← hqi hx, Function.update_self]
      rw [hfac, ← hf (reads_update hiH x b), mul_comm (bit _ _), mul_assoc]
    simp only [hterm, ← Finset.mul_sum]
    rw [show (∑ b, bit (q i x) b) = 1 by simp [bit], mul_one]

/-- A common band kernel preserves the L¹ distance of the prefix laws. -/
theorem common_kernel (e : Fin n ≃ V) (hW : W ⊆ H) (hD : Disjoint H D)
    (hread : ∀ i ∈ D, Reads (seen e W D i) (q i))
    (hb : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1)
    {f g : (V → Bool) → ℝ} (hf : Reads H f) (hg : Reads H g) :
    l1 (H ∪ D) (fun x => f x * factors D q x) (fun x => g x * factors D q x) =
    l1 H f g := by
  have hfac (x : V → Bool) : 0 ≤ factors D q x := by
    apply prod_nonneg
    intro i _
    cases x i
    · exact (hb i x).1
    · exact sub_nonneg.mpr (hb i x).2
  unfold l1
  simp only [← sub_mul, abs_mul, abs_of_nonneg (hfac _)]
  apply sum_kernel e hW hD hread
  intro x y h
  dsimp only
  rw [hf h, hg h]

/-- L¹ of P and R weighted by P(H). -/
def blockDistance (p : (V → Bool) → ℝ) (e : Fin n ≃ V) (H W D : Finset V) : ℝ :=
  l1 (H ∪ D) (fun x => marginalOn p H x * conditional p e H D x)
    (fun x => marginalOn p H x * conditional p e W D x)

/-- L¹ of R and Q weighted by the same P(H), using the second order. -/
def rowDistance (p : (V → Bool) → ℝ) (e : Fin n ≃ V) (H W D : Finset V)
    (q : V → (V → Bool) → ℝ) : ℝ :=
  l1 (H ∪ D) (fun x => marginalOn p H x * conditional p e W D x)
    (fun x => marginalOn p H x * factors D q x)

/-- One band in S6a. First compare the two exact conditionals, change
orders within R, then compare R to the actual product kernel. -/
theorem band_split (hp : ∀ x, 0 ≤ p x) (e₁ e₂ : Fin n ≃ V)
    (hW : W ⊆ H) (hD : Disjoint H D)
    (hread : ∀ i ∈ D, Reads (seen e₂ W D i) (q i))
    (hb : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1)
    {g : (V → Bool) → ℝ} (hg : Reads H g) :
    l1 (H ∪ D) (marginalOn p (H ∪ D)) (fun x => g x * factors D q x) ≤
    l1 H (marginalOn p H) g + (blockDistance p e₁ H W D + rowDistance p e₂ H W D q) := by
  let a := fun x => marginalOn p H x * factors D q x
  let r := fun x => marginalOn p H x * conditional p e₂ W D x
  have hcommon : l1 (H ∪ D) a (fun x => g x * factors D q x) =
      l1 H (marginalOn p H) g :=
    common_kernel e₂ hW hD hread hb (fun _ _ h => marginalOn_congr h) hg
  have hblock : l1 (H ∪ D) (marginalOn p (H ∪ D)) r = blockDistance p e₁ H W D := by
    simp only [blockDistance, conditional_exact hp e₁ H D, change_order hp e₁ e₂ hW D, r]
  rw [add_comm (l1 H _ _)]
  refine (l1_triangle _ _ a _).trans (add_le_add ?_ hcommon.le)
  exact (l1_triangle _ _ r _).trans (add_le_add hblock.le le_rfl)

theorem blockDistance_le (hp : ∀ x, 0 ≤ p x) (e : Fin n ≃ V)
    (hW : W ⊆ H) (hD : Disjoint H D) :
    blockDistance p e H W D ≤
      ∑ i ∈ D, shift p (seen e H D i) i (condFalseOn p (seen e W D i) i) := by
  have hread (i : V) (_ : i ∈ D) :
      Reads (seen e H D i) (condFalseOn p (seen e W D i) i) :=
    Reads.mono (fun _ _ h => condFalseOn_congr h) (union_subset_union hW Subset.rfl)
  have hg : Reads H (marginalOn p H) := fun _ _ h => marginalOn_congr h
  have hzero : l1 H (marginalOn p H) (marginalOn p H) = 0 := by simp [l1, records]
  have h := chain hp e Subset.rfl hD hg hread
    (fun i => condFalseOn_bounds hp (seen e W D i) i)
  rw [hzero, zero_add] at h
  exact h

theorem rowDistance_le (hp : ∀ x, 0 ≤ p x) (e : Fin n ≃ V)
    (hW : W ⊆ H) (hD : Disjoint H D)
    (hread : ∀ i ∈ D, Reads (seen e W D i) (q i))
    (hb : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1) :
    rowDistance p e H W D q ≤ ∑ i ∈ D, shift p (seen e W D i) i (q i) := by
  have hg : Reads H (marginalOn p H) := fun _ _ h => marginalOn_congr h
  have hzero : l1 H (marginalOn p H) (marginalOn p H) = 0 := by simp [l1, records]
  have h := chain hp e hW hD hg hread hb
  rw [hzero, zero_add] at h
  exact h

end
end Paper.BandChain
