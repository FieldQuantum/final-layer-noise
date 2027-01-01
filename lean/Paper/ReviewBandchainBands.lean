import Paper.ReviewBandchainKernel

/-!
# Explicit record-by-record form of S6a

The sum over records on a history and a disjoint band is a double sum.
This gives the exact TV form with a single intermediate band kernel in
both distances. The kernel is defined on every history, including those
whose true probability is zero.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.BandChain
open Paper.GroupOrder
noncomputable section

variable {V : Type} [DecidableEq V] {H A W : Finset V}

theorem restrict_left (H A : Finset V) (u : ↥H → Bool) (v : ↥A → Bool) :
    Sampler.restrict H (padPair H A u v) = u := by
  funext i
  simp [Sampler.restrict,padPair,i.property]

theorem restrict_right (h : Disjoint H A) (u : ↥H → Bool) (v : ↥A → Bool) :
    Sampler.restrict A (padPair H A u v) = v := by
  funext i
  have hn := disjoint_left.mp h.symm i.property
  simp [Sampler.restrict,padPair,i.property,hn]

theorem pad_restrict_pair (H A : Finset V) (u : ↥H → Bool) (v : ↥A → Bool) :
    pad (H ∪ A) (Sampler.restrict (H ∪ A) (padPair H A u v)) = padPair H A u v := by
  funext i
  by_cases hi : i ∈ H ∪ A
  · simp [Sampler.restrict,pad,hi]
  have h := not_or.mp (mt mem_union.mpr hi)
  simp [Sampler.restrict,pad,hi,padPair,h.1,h.2]

def pairEquiv (h : Disjoint H A) :
    ((↥H → Bool) × (↥A → Bool)) ≃ (↥(H ∪ A) → Bool) where
  toFun x := Sampler.restrict (H ∪ A) (padPair H A x.1 x.2)
  invFun z := (Sampler.restrict H (pad (H ∪ A) z),Sampler.restrict A (pad (H ∪ A) z))
  left_inv x := by dsimp only; rw [pad_restrict_pair,restrict_left,restrict_right h]
  right_inv z := by
    funext i
    have hi := i.property
    by_cases hh : i.val ∈ H
    · simp [Sampler.restrict,padPair,pad,hh,hi]
    have ha := (mem_union.mp hi).resolve_left hh
    simp [Sampler.restrict,padPair,pad,hh,ha,hi]

theorem records_union (h : Disjoint H A) (f : (V → Bool) → ℝ) :
    records (H ∪ A) f = ∑ u, ∑ v, f (padPair H A u v) := by
  rw [records,← Equiv.sum_comp (pairEquiv h) (fun z => f (pad (H ∪ A) z)),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
    congrArg f (pad_restrict_pair _ _ u v)

def bandKernel (H A : Finset V) (f : (V → Bool) → ℝ)
    (u : ↥H → Bool) (v : ↥A → Bool) := f (padPair H A u v)

theorem bandKernel_normalized (h : Disjoint H A) (f : (V → Bool) → ℝ)
    (hf : ∀ u, records (H ∪ A) (fun x =>
      if Sampler.restrict H x = u then f x else 0) = 1) (u : ↥H → Bool) :
    ∑ v, bandKernel H A f u v = 1 := by
  have hu := hf u
  rw [records_union h] at hu
  simpa [restrict_left,bandKernel,← ite_sum_zero] using hu

variable [Fintype V] {p : (V → Bool) → ℝ}

theorem weighted_tv (hp : ∀ x, 0 ≤ p x) (h : Disjoint H A) (f g : (V → Bool) → ℝ) :
    l1 (H ∪ A) (fun x => marginalOn p H x * f x)
      (fun x => marginalOn p H x * g x) / 2 =
    ∑ u, marginalDist p H u * tv (bandKernel H A f u) (bandKernel H A g u) := by
  rw [l1,records_union h,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [tv,← mul_div_assoc,mul_sum]
  apply congrArg (· / (2:ℝ))
  refine sum_congr rfl fun v _ => ?_
  have ha : agreeOn H (pad H u) (padPair H A u v) := by
    intro x hx
    simp [pad,padPair,hx]
  rw [← mul_sub,abs_mul,abs_of_nonneg (marginalOn_nonneg hp _ _),← marginalOn_congr ha]
  rfl

variable {n : ℕ}

omit [Fintype V] in
theorem band_history (hw : W ⊆ H) (h : Disjoint H A) {f : (V → Bool) → ℝ}
    (hf : Reads (W ∪ A) f) {u u' : ↥H → Bool}
    (hu : ∀ x : ↥W, u ⟨x.val,hw x.property⟩ = u' ⟨x.val,hw x.property⟩) :
    bandKernel H A f u = bandKernel H A f u' := by
  funext v
  apply hf
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · simpa only [padPair,dif_pos (hw hx)] using (hu ⟨x,hx⟩).symm
  · simp [padPair,disjoint_left.mp h.symm hx]


theorem band_stochastic_exact (hp : ∀ x, 0 ≤ p x) (e : Fin n ≃ V)
    (hw : W ⊆ H) (h : Disjoint H A) :
    Stochastic (bandKernel H A (conditional p e W A)) :=
  ⟨fun _ _ => conditional_nonneg hp _ _ _ _,
    bandKernel_normalized h _ (exact_extensions e hw h p)⟩

theorem band_stochastic_factors (e : Fin n ≃ V) (hw : W ⊆ H) (h : Disjoint H A)
    {q : V → (V → Bool) → ℝ} (hq : ∀ i ∈ A, Reads (seen e W A i) (q i))
    (hb : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1) :
    Stochastic (bandKernel H A (factors A q)) := by
  refine ⟨fun u v => ?_,bandKernel_normalized h _ (extensions e hw h hq)⟩
  let x := padPair H A u v
  refine prod_nonneg fun i _ => ?_
  obtain ⟨hl,hu⟩ := hb i x
  change 0 ≤ bit (q i x) (x i)
  cases x i <;> simp [bit,hl,hu]

theorem comparison_tv (hp : ∀ x, 0 ≤ p x) (e₁ e₂ : Fin n ≃ V)
    (hw : W ⊆ H) (h : Disjoint H A) (q : V → (V → Bool) → ℝ) :
    (blockDistance p e₁ H W A + rowDistance p e₂ H W A q) / 2 =
      ∑ u, marginalDist p H u *
        (tv (bandKernel H A (conditional p e₁ H A) u)
            (bandKernel H A (conditional p e₁ W A) u) +
         tv (bandKernel H A (conditional p e₁ W A) u)
            (bandKernel H A (factors A q) u)) := by
  have he : (fun x => marginalOn p H x * conditional p e₂ W A x) =
      (fun x => marginalOn p H x * conditional p e₁ W A x) :=
    funext (change_order hp e₂ e₁ hw A)
  rw [blockDistance,rowDistance,he,add_div,weighted_tv hp h,weighted_tv hp h,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm

/-- S6a in TV units, summing over histories first. The two appearances
of R refer to the very same stochastic kernel, even on null histories. -/
theorem bands_tv {L N D : ℕ} (P : Partition L N D)
    {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤ ∑ k ∈ range N,
      let B := band T P k
      let H := history T P k
      let W := fixedWindow T P w k
      let K := bandKernel H B (conditional p (blockMajor P) H B)
      let R := bandKernel H B (conditional p (blockMajor P) W B)
      let Q := bandKernel H B (factors B (rule q T w))
      ∑ u, marginalDist p H u * (tv (K u) (R u) + tv (R u) (Q u)) := by
  have h := GroupChain.sweep_split P hp hs q T w
  have h' := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_comm (2:ℝ),mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_div] at h'
  refine h'.trans_eq (sum_congr rfl fun k _ => ?_)
  exact comparison_tv hp (blockMajor P) (rowMajor L) (fixedWindow_subset_history P T w k)
    (GroupChain.history_disjoint_band T P k) (rule q T w)

end
end Paper.ReviewBandchain
