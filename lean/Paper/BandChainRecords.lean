import Paper.Sampler

/-!
# Marginalizing unused histories in the band comparison

A sum over records evaluates a function of full strings on their canonical
zero extensions. This lets us compare kernels with different conditioning
sets using the same ambient sample space. The marginalization identities use
finite sums throughout, including on histories of probability zero.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Sampler
noncomputable section

variable {V : Type} [DecidableEq V]

/-- Dependence only on the recorded coordinates. -/
def Reads (A : Finset V) (f : (V → Bool) → ℝ) : Prop :=
  ∀ ⦃x y⦄, agreeOn A x y → f x = f y

omit [DecidableEq V] in
theorem Reads.mono {A B : Finset V} {f : (V → Bool) → ℝ}
    (hf : Reads A f) (hAB : A ⊆ B) : Reads B f :=
  fun _ _ h => hf (fun v hv => h v (hAB hv))

omit [DecidableEq V] in
theorem Reads.mul {A : Finset V} {f g : (V → Bool) → ℝ}
    (hf : Reads A f) (hg : Reads A g) : Reads A (fun x => f x * g x) := by
  intro x y h
  exact congrArg₂ (· * ·) (hf h) (hg h)

/-- Sum of a statistic over all bit records on A. -/
def records (A : Finset V) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ z : ↥A → Bool, f (pad A z)

theorem records_add (A : Finset V) (f g : (V → Bool) → ℝ) :
    records A (fun x => f x + g x) = records A f + records A g := by
  simp only [records, sum_add_distrib]

theorem records_mono (A : Finset V) {f g : (V → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : records A f ≤ records A g :=
  sum_le_sum (fun z _ => h (pad A z))

theorem reads_update {A : Finset V} {i : V} (hi : i ∉ A) (x : V → Bool) (b : Bool) :
    agreeOn A x (Function.update x i b) := by
  intro v hv
  rw [Function.update_of_ne (show v ≠ i from fun he => hi (he ▸ hv))]

private def insertEquiv {A : Finset V} {i : V} (hi : i ∉ A) :
    ((↥A → Bool) × Bool) ≃ (↥(insert i A) → Bool) where
  toFun z := Sampler.restrict (insert i A) (Function.update (pad A z.1) i z.2)
  invFun z := (Sampler.restrict A (pad (insert i A) z), pad (insert i A) z i)
  left_inv z := by
    refine Prod.ext ?_ ?_
    · funext v
      have hv : v.val ≠ i := fun he => hi (he ▸ v.property)
      simp [Sampler.restrict, pad, v.property, Function.update_of_ne hv]
    · simp [pad, Sampler.restrict]
  right_inv z := by
    funext v
    rcases v with ⟨v,hv⟩
    rcases mem_insert.mp hv with rfl | hvA
    · simp [pad, Sampler.restrict]
    · have hne : v ≠ i := fun he => hi (he ▸ hvA)
      simp [pad, Sampler.restrict, hvA, Function.update_of_ne hne]

/-- Expose one bit of a record, without any choice of its probability law. -/
theorem records_insert {A : Finset V} {i : V} (hi : i ∉ A) (f : (V → Bool) → ℝ) :
    records (insert i A) f =
      records A (fun x => ∑ b, f (Function.update x i b)) := by
  unfold records
  rw [← (insertEquiv hi).sum_comp (fun z => f (pad (insert i A) z)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  apply congrArg f
  funext v
  by_cases h : v ∈ insert i A
  · simp [pad, h, insertEquiv, Sampler.restrict]
  · have hne : v ≠ i := fun e => h (mem_insert.mpr (Or.inl e))
    have hA : v ∉ A := fun hv => h (mem_insert_of_mem hv)
    simp [pad, h, Function.update_of_ne hne, hA]

variable [Fintype V] {p : (V → Bool) → ℝ}

/-- Integration against an exact marginal equals integration against the
original law for every statistic of the recorded coordinates. -/
theorem records_marginal (p : (V → Bool) → ℝ) (A : Finset V)
    {f : (V → Bool) → ℝ} (hf : Reads A f) :
    records A (fun x => marginalOn p A x * f x) = ∑ x, p x * f x := by
  unfold records
  rw [← sum_fiberwise univ (Sampler.restrict A) (fun x => p x * f x)]
  apply sum_congr rfl
  intro z _
  have hfilt : univ.filter (fun x => Sampler.restrict A x = z) =
      univ.filter (agreeOn A (pad A z)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, agreeOn_pad_iff (Subset.refl A)]
    exact ⟨fun h v => congrFun h v, fun h => funext fun v => h v⟩
  dsimp only
  rw [hfilt, marginalOn, Finset.sum_mul]
  exact sum_congr rfl fun x hx => by rw [hf (mem_filter.mp hx).2]

/-- Sum out all earlier coordinates H ∖ W. The coordinates in D still
carry counting measure. This equality is the marginalization step of S6b. -/
theorem records_forget {H W D : Finset V} (hW : W ⊆ H) (hD : Disjoint H D)
    (p : (V → Bool) → ℝ) {f : (V → Bool) → ℝ} (hf : Reads (W ∪ D) f) :
    records (H ∪ D) (fun x => marginalOn p H x * f x) =
    records (W ∪ D) (fun x => marginalOn p W x * f x) := by
  induction D using Finset.induction_on generalizing f with
  | empty =>
    rw [union_empty] at hf
    rw [union_empty, union_empty, records_marginal p H (hf.mono hW),
      records_marginal p W hf]
  | @insert i D hi ih =>
    obtain ⟨hiH,hD'⟩ := disjoint_insert_right.mp hD
    have hiW : i ∉ W := fun h => hiH (hW h)
    have hs (A : Finset V) (ha : i ∉ A) :
        records (A ∪ insert i D) (fun x => marginalOn p A x * f x) =
        records (A ∪ D) (fun x => marginalOn p A x * ∑ b, f (Function.update x i b)) := by
      rw [union_insert, records_insert (by simp [ha, hi])]
      apply congrArg (records (A ∪ D))
      funext x
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro b _
      rw [← marginalOn_congr (reads_update ha x b)]
    rw [hs H hiH, hs W hiW]
    apply ih hD'
    intro x y h
    dsimp only
    apply sum_congr rfl
    intro b _
    apply @hf (Function.update x i b) (Function.update y i b)
    rw [union_insert]
    intro j hj
    by_cases he : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    rw [Function.update_of_ne he, Function.update_of_ne he]
    exact h j ((mem_insert.mp hj).resolve_left he)

/-- Multiply a conditional kernel by the longer true history law and then
forget the unused history. No division by a prefix probability is involved. -/
theorem records_conditional {H W D : Finset V} (hW : W ⊆ H) (hD : Disjoint H D)
    {r f : (V → Bool) → ℝ} (hr : Reads (W ∪ D) r) (hf : Reads (W ∪ D) f)
    (hm : ∀ x, marginalOn p W x * r x = marginalOn p (W ∪ D) x) :
    records (H ∪ D) (fun x => marginalOn p H x * r x * f x) =
      ∑ x, p x * f x := by
  simp only [mul_assoc]
  rw [records_forget hW hD p (hr.mul hf)]
  simp only [← mul_assoc, hm]
  exact records_marginal p (W ∪ D) hf

end
end Paper.BandChain
