import Paper.Seeded.MainTheorems

/-!
# Counting unread blocks by rows or columns

Supplementary material (arXiv), `sm:bands`, "Two comparisons for a row of blocks"
and "Summing the reveals". Apply `sm:eq:hole` with the larger of the two counts.

Only the *labels* of the coarse square grid are transposed. The physical sites,
gates, layer order, Walsh coefficients and all probability measures stay fixed.
In particular the argument requires no claim of invariance of the circuit under
interchanging horizontal and vertical gates.

* `concrete_two_point_columns` transports the repaired local estimates.
* `concrete_two_point_max` selects a representative per occupied coordinate
  of a set of unread blocks, on the more numerous axis.
* `condCovOn_max` states the resulting inequality in the variables of a reveal.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandColumns

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.CircuitDisintegration Paper.FixedInterfaces
open Paper.Seeded.LocalEstimateConcrete Paper.HaarMeasure

noncomputable section

/-! ## Transposition of the label space -/

private def transposeSet (T : Labels) : Labels := T.image Prod.swap

private lemma mem_transpose {x : Point} {T : Labels} :
    x ∈ transposeSet T ↔ x.swap ∈ T := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hy
  · intro hx
    exact mem_image.mpr ⟨x.swap, hx, rfl⟩

private lemma transpose_card (T : Labels) : (transposeSet T).card = T.card :=
  card_image_of_injective _ Prod.swap_injective

private lemma transpose_mono {V W : Labels} (h : V ⊆ W) :
    transposeSet V ⊆ transposeSet W :=
  fun _ hx => mem_transpose.mpr (h (mem_transpose.mp hx))

private lemma transpose_inside {N : ℕ} {T : Labels} (h : T ⊆ grid N) :
    transposeSet T ⊆ grid N :=
  fun _ hx => grid_mem.mpr (grid_mem.mp (h (mem_transpose.mp hx))).symm

private lemma transpose_subset {V W : Labels} :
    V ⊆ transposeSet W ↔ transposeSet V ⊆ W := by
  constructor
  · intro h x hx
    exact mem_transpose.mp (h (mem_transpose.mp hx))
  · intro h x hx
    exact mem_transpose.mpr (h (mem_transpose.mpr hx))

private lemma transpose_separated {T : Labels} (h : separated 5 T) :
    separated 5 (transposeSet T) := by
  intro x hx y hy hne
  have hsep := h x.swap (mem_transpose.mp hx) y.swap (mem_transpose.mp hy)
    (fun he => hne (Prod.swap_injective he))
  rcases hsep with a | b | c | e
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr b))
  · exact Or.inl c
  · exact Or.inr (Or.inl e)

private lemma transpose_span {x y : Point} {R : ℕ} (h : spanAtLeast x y R) :
    spanAtLeast x.swap y.swap R := by
  obtain ⟨d, hd⟩ := h
  exact ⟨!d, by cases d <;> exact hd⟩

private lemma touch_transpose {x y : Point} (h : touch x y) : touch x.swap y.swap :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

private lemma transpose_marked {N : ℕ} {A B : Labels}
    (h : markedBoundary (grid N) A B) :
    markedBoundary (grid N) (transposeSet A) (transposeSet B) := by
  intro x hx y hy hxy
  obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
  apply mem_transpose.mpr
  exact h x.swap (mem_transpose.mp hx) y.swap
    (mem_sdiff.mpr ⟨grid_mem.mpr (grid_mem.mp hy).symm, fun e => hy' (mem_transpose.mpr e)⟩)
    ⟨touch_transpose hxy.1, hxy.2.symm⟩

/-! ## Transport the full local witnesses, including the split into two copies -/

section
variable {Ω I X : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [DecidableEq X]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ} {i j : I}

private lemma pattern_transpose {F : Finset I → Finset X} {t : Finset X × Finset X}
    {W : Labels} {K : ℕ} {loss : ℝ}
    (h : StrictLayerPattern ν m i j F t (transposeSet W) K loss) :
    StrictLayerPattern ν m i j F t W K loss := by
  obtain ⟨A, ha⟩ := h
  refine ⟨transposeSet A, ?_⟩
  intro T hT hsep
  have hi : transposeSet T ∩ A = transposeSet (T ∩ transposeSet A) := by
    ext x
    simp only [mem_transpose, mem_inter, Prod.swap_swap]
  have hd : transposeSet T \ A = transposeSet (T \ transposeSet A) := by
    ext x
    simp only [mem_transpose, mem_sdiff, Prod.swap_swap]
  simpa only [hi, hd, transpose_card] using
    ha (transposeSet T) (transpose_mono hT) (transpose_separated hsep)

private def boxes_transpose {N : ℕ} {B : Finset I → Labels}
    (h : StrictLayerBoxes ν m i j N B X) :
    StrictLayerBoxes ν m i j N (fun S => transposeSet (B S)) X where
  limit := h.limit
  loss := h.loss
  scale := h.scale
  inside := fun S => transpose_inside (h.inside S)
  localize := by
    intro W hW
    obtain ⟨F, U, J, hc, hu, hj, hp⟩ := h.localize (transposeSet W) (transpose_inside hW)
    rw [transpose_card] at hc
    exact ⟨F, U, J, hc, hu, fun A C => transpose_subset.trans (hj A C),
      fun A ha C hc' hj' => pattern_transpose (hp A ha C hc' hj')⟩

end

/-! ## Column estimate for the original circuit and its original measure -/

private lemma layout_columns {L d R : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {M : Finset (Site L)} {i j : ↥M} {P : Labels}
    (hP : P ⊆ grid (N_of_Ld L d)) (hun : ∀ x : ↥M, blockOf L d x.1 ∉ P)
    (hcol : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 ≠ b.2)
    (hspan : spanAtLeast (blockOf L d i.1) (blockOf L d j.1) R) :
    BlockLayout (fun x : ↥M => (blockOf L d x.1).swap) (N_of_Ld L d) R
      (transposeSet P) (fun S => transposeSet (defectBlocks L d (S.image Subtype.val))) i j where
  inside x := grid_mem.mpr (grid_mem.mp (blockOf_in_grid hd hN x.1)).symm
  holes := transpose_inside hP
  unread x hx := hun x (mem_transpose.mp hx)
  distinct := by
    intro x hx y hy he
    by_contra hne
    exact hcol x.swap (mem_transpose.mp hx) y.swap (mem_transpose.mp hy)
      (fun e => hne (Prod.swap_injective e)) he
  distance := transpose_span hspan
  marked S := by
    have h := transpose_marked (defectBlocks_markedBoundary hd hN (S.image Subtype.val))
    simpa only [transposeSet, image_image, Function.comp_def] using h

private lemma moments_columns {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M : Finset (Site L)) (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    LocalMoments (fun x : ↥M => (blockOf L d x.1).swap)
      (walsh (marginalDist L d M U)) := by
  intro A B hdisj
  rw [walsh_marginalDist, walsh_marginalDist, walsh_marginalDist, image_union]
  apply circuit_block_localMoments hd hN U
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact fun h => hdisj a ha b hb (touch_transpose h)

private lemma columns_of_boxes {L d R : ℕ} (hd1 : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {M : Finset (Site L)} {i j : ↥M} {P : Labels}
    (hP : P ⊆ grid (N_of_Ld L d)) (hun : ∀ x : ↥M, blockOf L d x.1 ∉ P)
    (hcol : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 ≠ b.2)
    (hspan : spanAtLeast (blockOf L d i.1) (blockOf L d j.1) R)
    (boxes : StrictLayerBoxes (circuitFlipMeasure L d M) (circuitSignedWalsh L d M)
      i j (N_of_Ld L d) (fun S => defectBlocks L d (S.image Subtype.val)) Point) :
    StrictPairRecords (N_of_Ld L d) R P.card
      (pairMean (circuitFlipMeasure L d M) (fun u => marginalDist L d M u.1) Prod.snd i j) := by
  obtain ⟨hmi, hmn⟩ := circuitFlip_cellEntries_mass_eq_one L d M i j
  let Ω := (Fin (circuitEdges L d).length → Gate EdgeSpace) × (↥M → Bool)
  let p : Ω → (↥M → Bool) → ℝ := fun u => marginalDist L d M u.1
  let z : Ω → ↥M → Bool := Prod.snd
  have hL := layout_columns (i := i) (j := j) hd1 hN hP hun hcol hspan
  have hp : ∀ u y, 0 ≤ p u y := fun u y => marginalDist_nonneg L d M u.1 y
  have hlocal : ∀ u, LocalMoments (fun x : ↥M => (blockOf L d x.1).swap) (walsh (p u)) :=
    fun u => moments_columns hd1 hN M u.1
  have hstat : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S) := circuitSignedWalsh_stat L d M
  let hboxes := boxes_transpose boxes
  exact StrictPairRecords.region hL p z hp hmi hmn hlocal hstat hboxes (transpose_card P)

/-- The column analogue of `concrete_two_point_estimate`. No axis swap is made
in the Haar circuit. Only the coarse witnesses are transposed. -/
theorem concrete_two_point_columns :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L R : ℕ), 1 ≤ N_of_Ld L d →
      ∀ (M : Finset (Site L)) (i j : ↥M) (P : Labels),
        P ⊆ grid (N_of_Ld L d) →
        (∀ x : ↥M, blockOf L d x.1 ∉ P) →
        (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 ≠ b.2) →
        spanAtLeast (blockOf L d i.1) (blockOf L d j.1) R →
        StrictPairRecords (N_of_Ld L d) R P.card
          (pairMean (circuitFlipMeasure L d M)
            (fun u => marginalDist L d M u.1) Prod.snd i j) ∧
        pairMean (circuitFlipMeasure L d M)
          (fun u => marginalDist L d M u.1) Prod.snd i j ≤
          16 * exp 1 * (((N_of_Ld L d : ℝ) ^ 2) * exp (-(1 : ℝ) * R) +
            exp (-(1 : ℝ) * P.card)) := by
  obtain ⟨d₀, h₀, hfeas⟩ := exists_d0_feasibility
  refine ⟨max d₀ 4097, h₀.trans (le_max_left _ _), ?_⟩
  intro d hd L R hN M i j P hP hun hcol hspan
  have hd₀ := (le_max_left _ _).trans hd
  have hd16 := h₀.trans hd₀
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 16) hd16
  have hK : 8 ≤ K_of_d d :=
    le_of_lt (K_of_d_gt_of_pow4_lt (show 8 ^ 4 < d by
      have h := (le_max_right _ _).trans hd
      omega))
  obtain ⟨hscale, h9, ha, ha', ht, hs⟩ := hfeas d hd₀
  have boxes := concrete_layer_boxes hd16 hscale h9 ha ha' ht hs hK hN M i j
  have recs := columns_of_boxes hd1 hN hP hun hcol hspan boxes
  exact ⟨recs, strict_bound_pair recs⟩

/-! ## The stronger of the two counts -/

/-- The larger of the numbers of block rows and block columns meeting `P`. -/
def unreadCount (P : Labels) : ℕ := max (P.image Prod.fst).card (P.image Prod.snd).card

/-- Choose exactly one block for each value attained by the coordinate `f`. -/
private lemma representatives (P : Labels) (f : Point → ℕ) :
    ∃ T ⊆ P, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → f a ≠ f b) ∧ T.card = (P.image f).card := by
  classical
  have hex : ∀ x ∈ P.image f, ∃ y ∈ P, f y = x := fun _ h => mem_image.mp h
  choose! g hg he using hex
  have inj : Set.InjOn g (↑(P.image f) : Set ℕ) :=
    fun x hx y hy eq => (he x hx).symm.trans ((congrArg f eq).trans (he y hy))
  refine ⟨(P.image f).image g, ?_, ?_, card_image_of_injOn inj⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hg x hx
  · intro a ha b hb hne eq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact hne (congrArg g ((he x hx).symm.trans (eq.trans (he y hy))))

/-- Simultaneously valid for *every* set of unread blocks, with no distinctness
assumption on it. The threshold is chosen before all grid, mask and reveal data. -/
theorem concrete_two_point_max :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L R : ℕ), 1 ≤ N_of_Ld L d →
      ∀ (M : Finset (Site L)) (i j : ↥M) (P : Labels),
        P ⊆ grid (N_of_Ld L d) →
        (∀ x : ↥M, blockOf L d x.1 ∉ P) →
        spanAtLeast (blockOf L d i.1) (blockOf L d j.1) R →
        StrictPairRecords (N_of_Ld L d) R (unreadCount P)
          (pairMean (circuitFlipMeasure L d M)
            (fun u => marginalDist L d M u.1) Prod.snd i j) ∧
        pairMean (circuitFlipMeasure L d M)
          (fun u => marginalDist L d M u.1) Prod.snd i j ≤
          16 * exp 1 * (((N_of_Ld L d : ℝ) ^ 2) * exp (-(1 : ℝ) * R) +
            exp (-(1 : ℝ) * unreadCount P)) := by
  obtain ⟨d₁, h₁, rows⟩ := concrete_two_point_estimate
  obtain ⟨d₂, _, cols⟩ := concrete_two_point_columns
  refine ⟨max d₁ d₂, h₁.trans (le_max_left _ _), ?_⟩
  intro d hd L R hN M i j P hP hun hspan
  obtain ⟨hd₁, hd₂⟩ := max_le_iff.mp hd
  unfold unreadCount
  rcases le_total (P.image Prod.fst).card (P.image Prod.snd).card with h | h
  · obtain ⟨T, ht, hinj, hcard⟩ := representatives P Prod.snd
    rw [max_eq_right h, ← hcard]
    exact cols d hd₂ L R hN M i j T (ht.trans hP)
      (fun x hx => hun x (ht hx)) hinj hspan
  · obtain ⟨T, ht, hinj, hcard⟩ := representatives P Prod.fst
    rw [max_eq_left h, ← hcard]
    exact rows d hd₁ L R hN M i j T (ht.trans hP)
      (fun x hx => hun x (ht hx)) hinj hspan

/-- A two-point estimate at a fixed depth. The conditioning record is `A`,
the target and the next revealed site are `i,j`. Unread blocks must avoid
the record and both endpoints. Taking the whole complement of their block
image gives exactly the maximum in the manuscript. -/
def PairBound (d : ℕ) : Prop :=
  ∀ (L R : ℕ), 1 ≤ N_of_Ld L d →
    ∀ (A : Finset (Site L)) (i j : Site L), i ≠ j → i ∉ A → j ∉ A →
    ∀ P : Labels, P ⊆ grid (N_of_Ld L d) →
      (∀ x ∈ insert i (insert j A), blockOf L d x ∉ P) →
      spanAtLeast (blockOf L d i) (blockOf L d j) R →
      (∫ U, (∑ x : Site L → Bool, circuitBorn L d U x *
        |Paper.Seeded.Sampler.condCovOn (circuitBorn L d U) A i j x|)
        ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
        16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-(1 : ℝ) * R) +
          exp (-(1 : ℝ) * unreadCount P))

/-- ArXiv SM `sm:bands`, L1746 and L1783–1788. The same circuit, record,
and pair of endpoints are used for both projection counts. -/
theorem condCovOn_max : ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, PairBound d := by
  obtain ⟨d₀, h₀, h⟩ := concrete_two_point_max
  refine ⟨d₀, h₀, ?_⟩
  intro d hd L R hN A i j hij hi hj P hp hun hspan
  let M := insert i (insert j A)
  let i' : ↥M := ⟨i, mem_insert_self _ _⟩
  let j' : ↥M := ⟨j, mem_insert_of_mem (mem_insert_self _ _)⟩
  exact (Paper.Seeded.MainTheorems.pairMean_eq_integral_condCovOn (d := d) A hij hi hj).symm.le.trans
    (h d hd L R hN M i' j' P hp (fun x => hun x.1 x.2) hspan).2

end
end Paper.Seeded.BandColumns
