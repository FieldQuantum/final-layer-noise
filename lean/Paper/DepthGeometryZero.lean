import Paper.DepthGeometryLines

/-!
# A missed shell forces the common label to be zero
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {B : Box} {S : Finset Point} {b : Bool} {a z j U : ℕ}

/-- A straight segment of a missed wall, indexed by lines in direction `b`. -/
structure ZeroSegment (B : Box) (S : Finset Point) (b : Bool) (a z j : ℕ) : Prop where
  span : Icc a z ⊆ B.axis b
  fixed : j ∈ B.axis (!b)
  zero : ∀ i ∈ Icc a z, atLine b i j ∉ S

theorem ZeroSegment.mixed_span (hz : ZeroSegment B S b a z j)
    (hc : Common B S True) : Icc a z ⊆ mixed B.sites S b := by
  intro i hi
  have hm := hc.mixed_of_opposite (Box.mem_line.mpr ⟨hz.span hi,hz.fixed⟩)
    (fun he => hz.zero i hi (he.mpr trivial)) b
  simpa only [coord_line] using hm

/-- A line with at most one change and a zero at `j` is zero all the way to
one of its ends. Both candidate intervals have at least `w` points. -/
theorem extend_zero {i w : ℕ} (hi : i ∈ B.axis b) (hj : j ∈ B.axis (!b))
    (hz : atLine b i j ∉ S) (hu : (lineCuts B.sites S b i).card < 2)
    (hl : B.lo (!b) + w ≤ j + 1) (hr : j + w ≤ B.hi (!b) + 1) :
    ∃ D ⊆ B.axis (!b), w ≤ D.card ∧ ∀ k ∈ D, atLine b i k ∉ S := by
  have hj' := Box.mem_axis.mp hj
  by_cases h : ∀ l ∈ Icc (B.lo (!b)) j, atLine b i l ∉ S
  · exact ⟨Icc (B.lo (!b)) j, Icc_subset_Icc le_rfl hj'.2, by rw [Nat.card_Icc]; omega, h⟩
  push_neg at h
  obtain ⟨l,hl',hone⟩ := h
  obtain ⟨hbl,hlj⟩ := mem_Icc.mp hl'
  refine ⟨Icc j (B.hi (!b)), Icc_subset_Icc hj'.1 le_rfl, by rw [Nat.card_Icc]; omega, ?_⟩
  intro r hr' hone'
  obtain ⟨hjr,hbr⟩ := mem_Icc.mp hr'
  exact not_le.mpr hu (two_changes (S := S) hi hj
    (Box.mem_axis.mpr ⟨hbl, hlj.trans hj'.2⟩)
    (Box.mem_axis.mpr ⟨hj'.1.trans hjr,hbr⟩)
    hlj hjr (fun h' => hz (h'.mp hone)) (fun h' => hz (h'.mpr hone')))

theorem two_directions_zero {a' z' j' : ℕ}
    (h₁ : ZeroSegment B S b a z j) (h₂ : ZeroSegment B S (!b) a' z' j')
    (hu : disagreements B.sites S < (Icc a z).card + (Icc a' z').card) :
    ¬ Common B S True := by
  intro hc
  exact not_le.mpr hu ((Nat.add_le_add (card_le_card (h₁.mixed_span hc))
    (card_le_card (h₂.mixed_span hc))).trans (mixed_sum B.sites S b))

private theorem clean_sides {M : Finset ℕ} {s t lo hi : ℕ}
    (hs : s ≤ (Icc a z).card) (hspos : 0 < s) (htl : lo + t ≤ a) (htr : z + t ≤ hi)
    (hm : M.card < s + t) :
    (∃ l ∈ Icc lo z, l ∉ M) ∧ (∃ r ∈ Icc a hi, r ∉ M) := by
  rw [Nat.card_Icc] at hs
  constructor <;> apply avoid_of_card <;> rw [Nat.card_Icc] <;> omega

/-- A single zero segment suffices for a neighboring miss. The transverse
buffer `t` can vanish when the rectangle touches a physical boundary. -/
theorem one_direction_zero {s w t : ℕ} (hz : ZeroSegment B S b a z j)
    (hs : s ≤ (Icc a z).card) (hspos : 0 < s)
    (hl : B.lo (!b) + w ≤ j + 1) (hr : j + w ≤ B.hi (!b) + 1)
    (htl : B.lo b + t ≤ a) (htr : z + t ≤ B.hi b)
    (hu₁ : disagreements B.sites S < 2 * s)
    (hu₂ : disagreements B.sites S < s + 2 * w)
    (hu₃ : disagreements B.sites S < s + w + t) :
    ¬ Common B S True := by
  intro hc
  have hmix := hz.mixed_span hc
  have hsm := hs.trans (card_le_card hmix)
  have hsc := hsm.trans (mixed_le _ _ _)
  have hsum := cuts_sum B.sites S b
  obtain ⟨i, hi, hui⟩ : ∃ i ∈ Icc a z, (lineCuts B.sites S b i).card < 2 := by
    by_contra! h
    have := pay_lines h
    omega
  obtain ⟨D,hD,hw,hzero⟩ := extend_zero (hz.span hi) hz.fixed (hz.zero i hi) hui hl hr
  have hwM : D ⊆ mixed B.sites S (!b) := by
    intro k hk
    have hm := hc.mixed_of_opposite (Box.mem_line.mpr ⟨hz.span hi,hD hk⟩)
      (fun he => hzero k hk (he.mpr trivial)) (!b)
    simpa only [coord_other] using hm
  have hwc := (hw.trans (card_le_card hwM)).trans (mixed_le _ _ _)
  have hm : (mixed B.sites S b).card < s + t := by
    have := mixed_le B.sites S b
    omega
  obtain ⟨⟨l,hl',hcl⟩,⟨r,hr',hcr⟩⟩ := clean_sides hs hspos htl htr hm
  obtain ⟨hbl,hlz⟩ := mem_Icc.mp hl'
  obtain ⟨har,hbr⟩ := mem_Icc.mp hr'
  have hla : l < a := by
    by_contra! hn
    exact hcl (hmix (mem_Icc.mpr ⟨hn,hlz⟩))
  have hzr : z < r := by
    by_contra! hn
    exact hcr (hmix (mem_Icc.mpr ⟨har,hn⟩))
  have hil := mem_Icc.mp hi
  have hlv : l ∈ B.axis b := Box.mem_axis.mpr ⟨hbl,by omega⟩
  have hrv : r ∈ B.axis b := Box.mem_axis.mpr ⟨by omega,hbr⟩
  have hh : 2 * D.card ≤ (cuts B.sites S (!b)).card := by
    apply pay_lines
    intro k hk
    have hop : ¬ (atLine (!b) k i ∈ S ↔ True) := by
      rw [← line_swap]
      exact fun he => hzero k hk (he.mpr trivial)
    exact hc.two_changes (hD hk) (by simpa using hz.span hi) hop (l := l) (r := r)
      (by simpa using hlv) (by simpa using hrv) (by simpa using hcl) (by simpa using hcr)
      (by omega) (by omega)
  omega



/-- Geometric alternatives for the missed shell. The integer threshold
`U` may be the ceiling of the cap in the stopping test. -/
inductive Miss (B : Box) (S : Finset Point) (U : ℕ) : Prop where
  | own {b : Bool} {a z j a' z' j' : ℕ}
      (h₁ : ZeroSegment B S b a z j) (h₂ : ZeroSegment B S (!b) a' z' j')
      (hsize : U ≤ (Icc a z).card + (Icc a' z').card)
  | neighbor {b : Bool} {a z j s w t : ℕ} (hz : ZeroSegment B S b a z j)
      (hs : s ≤ (Icc a z).card) (hspos : 0 < s)
      (hl : B.lo (!b) + w ≤ j + 1) (hr : j + w ≤ B.hi (!b) + 1)
      (htl : B.lo b + t ≤ a) (htr : z + t ≤ B.hi b)
      (hu₁ : U ≤ 2 * s) (hu₂ : U ≤ s + 2 * w) (hu₃ : U ≤ s + w + t)

theorem Miss.common_zero (hm : Miss B S U)
    (hsize : ∀ b, U ≤ (B.axis b).card) (hu : disagreements B.sites S < U) :
    Common B S False := by
  obtain ⟨c,hc⟩ := exists_common fun b => hu.trans_le (hsize b)
  by_cases h : c
  · have ht : Common B S True := by simpa only [iff_true_intro h] using hc
    exfalso
    cases hm with
    | own h₁ h₂ hh => exact two_directions_zero h₁ h₂ (hu.trans_le hh) ht
    | neighbor hz hs hp hl hr htl htr h₁ h₂ h₃ =>
      exact one_direction_zero hz hs hp hl hr htl htr
        (hu.trans_le h₁) (hu.trans_le h₂) (hu.trans_le h₃) ht
  · simpa only [iff_false_intro h] using hc

/-- Under the common-zero condition all ones are in mixed rows and columns. -/
theorem Common.black_area (hc : Common B S False) :
    4 * (B.sites ∩ S).card ≤ (disagreements B.sites S)^2 := by
  let M := mixed B.sites S
  have hs : B.sites ∩ S ⊆ M true ×ˢ M false := by
    intro p hp
    obtain ⟨hv,hb⟩ := mem_inter.mp hp
    exact mem_product.mpr ⟨hc.mixed_of_opposite hv (fun he => he.mp hb) true,
      hc.mixed_of_opposite hv (fun he => he.mp hb) false⟩
  have h := card_le_card hs
  rw [card_product] at h
  have ht : (M true).card + (M false).card ≤ disagreements B.sites S :=
    mixed_sum _ _ true
  have amgm : ∀ a b : ℕ, 4*(a*b) ≤ (a+b)^2 := by
    intro a b
    zify
    nlinarith [sq_nonneg ((a:ℤ) - b)]
  exact (Nat.mul_le_mul_left _ h).trans ((amgm _ _).trans (Nat.pow_le_pow_left ht _))


end

end Paper.DepthGeometry
