import Paper.RouteClifford

/-!
# arXiv S11. Limits on interpreting the resource plots

The last-row statistic alone does not control the TV of a full sweep on
an arbitrary law. Equal-rate and readout-only scans do not identify a
gate-only threshold without further relations between the two noise parameters.
-/

set_option autoImplicit false
namespace Paper.NewResources
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical
open Paper.MainTheorems Paper.Empirical.Binary Paper.RouteClifford
noncomputable section

private def topSite : Site 4 := (0,0)
private def copySite : Site 4 := (2,0)
private def blank : Site 4 → Bool := fun _ => false
private def repeated (i : Site 4) : Bool := decide (i = topSite ∨ i = copySite)

/-- A fair bit at the first site is copied two rows later. Every other site
is fixed to zero. -/
def copyLaw (x : Site 4 → Bool) : ℝ :=
  (if x = blank then 1/2 else 0) + (if x = repeated then 1/2 else 0)

private theorem nonneg (x : Site 4 → Bool) : 0 ≤ copyLaw x := by
  unfold copyLaw
  split_ifs <;> norm_num

private theorem total : ∑ x, copyLaw x = 1 := by
  simp only [copyLaw, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  norm_num

private theorem affine : DiscreteSpectrum copyLaw := by
  intro A
  simp only [walsh, copyLaw, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ↓reduceIte]
  have h (x : Site 4 → Bool) : character x A = 1 ∨ character x A = -1 :=
    sq_eq_one_iff.mp (character_sq x A)
  rcases h blank with ha | ha <;> rcases h repeated with hb | hb <;> norm_num [ha,hb]

private theorem positive : 0 < copyLaw blank ∧ 0 < copyLaw repeated := by
  simp only [copyLaw, if_true]
  split_ifs <;> norm_num

private theorem translated (s : Site 4 → F) (hs : s ∈ directions copyLaw) :
    (∀ i, s i = 0) ∨ (∀ i, s i = 0 ↔ i ≠ topSite ∧ i ≠ copySite) := by
  have h : 0 < copyLaw (Binary.toggle s blank) := by rw [toggle_invariant hs]; exact positive.1
  by_cases h₀ : Binary.toggle s blank = blank
  · left
    intro i
    have := congrFun h₀ i
    simpa [Binary.toggle,blank] using this
  right
  have h₁ : Binary.toggle s blank = repeated := by
    by_cases hn : Binary.toggle s blank = repeated
    · exact hn
    · simp [copyLaw,h₀,hn] at h
  intro i
  have he := congrFun h₁ i
  have eq : (Binary.toggle s blank i = false) ↔ (repeated i = false) := by rw [he]
  simpa [Binary.toggle,blank,repeated,not_or] using eq

private theorem other_fixed {i : Site 4} (ha : i ≠ topSite) (hb : i ≠ copySite)
    (A : Finset (Site 4)) :
    observedRank (directions copyLaw) (insert i A) = observedRank (directions copyLaw) A := by
  rw [rank_iff]
  intro s hs _
  rcases translated s hs with h | h
  · exact h i
  · exact (h i).mpr ⟨ha,hb⟩

private theorem first_known :
    observedRank (directions copyLaw) (insert copySite (univ ∩ pastOf copySite)) =
      observedRank (directions copyLaw) (univ ∩ pastOf copySite) := by
  rw [rank_iff]
  intro s hs ht
  rcases translated s hs with h | h
  · exact h copySite
  · have he := (h topSite).mp (ht topSite (by decide +kernel))
    exact (he.1 rfl).elim

private theorem lost {i : Site 4} {A : Finset (Site 4)}
    (hi : i = topSite ∨ i = copySite) (ha : topSite ∉ A) (hb : copySite ∉ A) :
    observedRank (directions copyLaw) (insert i A) ≠ observedRank (directions copyLaw) A := by
  intro h
  have he := (rank_iff _ _ _).mp h _
    (difference_mem nonneg total affine positive.1 positive.2) (by
      intro j hj
      have hn : j ≠ topSite := fun e => ha (e ▸ hj)
      have hm : j ≠ copySite := fun e => hb (e ▸ hj)
      simp [difference,blank,repeated,hn,hm])
  simp [difference,blank,repeated,hi] at he

private theorem one_miss :
    misses (directions copyLaw) univ 1 = {copySite} := by
  ext i
  simp only [misses,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨h,h'⟩
    by_contra hb
    by_cases ha : i = topSite
    · subst i
      exact lost (Or.inl rfl) (by decide +kernel) (by decide +kernel) h
    · exact h' (other_fixed ha hb _)
  · rintro rfl
    exact ⟨first_known,lost (Or.inr rfl) (by decide +kernel) (by decide +kernel)⟩

/-- Zero local prediction error can coexist with TV equal to one half.
This is a statement about inference from the statistic alone, independent
of any Haar ensemble hypothesis. -/
theorem last_row_gap :
    (∀ x, 0 ≤ copyLaw x) ∧ (∑ x, copyLaw x) = 1 ∧
    lastRow (fun j : Fin 4 => (3,j)) copyLaw univ 1 = 0 ∧
    tv (marginalDist copyLaw univ) (rowSampler copyLaw univ 1) = 1/2 := by
  refine ⟨nonneg,total,?_,?_⟩
  · have hz (j : Fin 4) : bitError copyLaw univ 1 (3,j) = 0 := by
      let i : Site 4 := (3,j)
      have hn := other_fixed (i:=i) (by simp [i,topSite]) (by simp [i,copySite])
      have hs : retainedWindow univ 1 i ⊆ univ ∩ pastOf i :=
        inter_subset_inter Subset.rfl (windowOf_subset_pastOf 1 i)
      have h := rank_error nonneg total affine hs i
      rw [rankError, if_neg (fun hx => hx.2 (hn _))] at h
      change bitError copyLaw univ 1 i = 0
      rw [bit_error_eq,deltaSite,if_pos (mem_univ i)]
      simpa only [abs_bit_spin, ← mul_div_assoc, ← sum_div] using h
    simp [lastRow,hz]
  · rw [(retained_tv nonneg total affine univ 1).2,one_miss,card_singleton,pow_one]
    norm_num

def Rate (x : ℝ) := x ∈ Set.Icc (0:ℝ) (1/2)

/-- Two-dimensional functions compatible with the basic numeric restrictions
on an idealized monotone scan over the physical range. -/
def Response (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ g r, Rate g → Rate r → f g r ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ g g' r, Rate g → Rate g' → Rate r → g ≤ g' → f g' r ≤ f g r) ∧
  (∀ g r r', Rate g → Rate r → Rate r' → r ≤ r' → f g r' ≤ f g r)

/-- Even perfect knowledge of the diagonal and the readout axis, supplemented
by coordinatewise monotonicity, need not identify the gate-only crossing.
These are example response functions, without a claim of physical realization. -/
theorem scan_gap :
    ∃ f h : ℝ → ℝ → ℝ, Response f ∧ Response h ∧
      (∀ p, f p p = h p p ∧ f 0 p = h 0 p) ∧
      (∀ p, Rate p → (f p 0 ≤ 1/10 ↔ 2/5 ≤ p) ∧
        (h p 0 ≤ 1/10 ↔ 1/3 ≤ p)) := by
  let f := fun g r : ℝ => 3/20 - g/8 - r/10
  let h := fun g r : ℝ => f g r - 3*g*(g-r)/40
  refine ⟨f,h,?_,?_,?_,?_⟩
  · unfold Response Rate f
    simp only [Set.mem_Icc]
    refine ⟨?_,?_,?_⟩
    · rintro g r ⟨_,_⟩ ⟨_,_⟩
      constructor <;> linarith
    · intros; linarith
    · intros; linarith
  · unfold Response Rate h f
    simp only [Set.mem_Icc]
    refine ⟨?_,?_,?_⟩
    · rintro g r ⟨_,_⟩ ⟨_,_⟩
      constructor <;> nlinarith
    · rintro g g' r ⟨_,_⟩ ⟨_,_⟩ ⟨_,hr⟩ hg
      nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hr)]
    · rintro g r r' ⟨_,hg⟩ ⟨_,_⟩ ⟨_,_⟩ hr
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hg)]
  · intro p
    simp [h]
  · rintro p ⟨hp,_⟩
    unfold h f
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro; linarith
    · intro; linarith
    · intro h₀
      by_contra! hl
      nlinarith [mul_pos (sub_pos.mpr hl) (by linarith : 0 < p+2)]
    · intro h₀
      nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (by linarith : 0 ≤ p+2)]

end
end Paper.NewResources
