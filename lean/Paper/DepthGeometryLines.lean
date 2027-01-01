import Paper.DepthGeometry

/-!
# Monochromatic lines and the cost of two changes in one line
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {B : Box} {S : Finset Point} {b : Bool} {i j k : ℕ}

theorem avoid_of_card {α : Type*} {I M : Finset α} (h : M.card < I.card) :
    ∃ i ∈ I, i ∉ M :=
  not_subset.mp fun hsub => not_le.mpr h (card_le_card hsub)

/-- Unequal edges along the specified line. -/
def lineCuts (V S : Finset Point) (b : Bool) (i : ℕ) : Finset Edge :=
  (cuts V S b).filter fun e => coord b e.1 = i

theorem lineCuts_nonempty {V : Finset Point} :
    (lineCuts V S b i).Nonempty ↔ i ∈ mixed V S b := by
  simp [lineCuts, mixed, Finset.Nonempty]

theorem pay_lines {V : Finset Point} {I : Finset ℕ} {n : ℕ}
    (h : ∀ i ∈ I, n ≤ (lineCuts V S b i).card) :
    n * I.card ≤ (cuts V S b).card := by
  have hdis : (↑I : Set ℕ).PairwiseDisjoint (lineCuts V S b) := by
    intro a _ c _ hne
    refine disjoint_left.mpr fun e ha hc => ?_
    exact hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hc).2)
  have hs : I.biUnion (lineCuts V S b) ⊆ cuts V S b := by
    intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact (mem_filter.mp ha).1
  have ht := card_le_card hs
  rw [card_biUnion hdis] at ht
  simpa [mul_comm] using (sum_le_sum h).trans ht

theorem change_between (hi : i ∈ B.axis b)
    (hj : j ∈ B.axis (!b)) (hk : k ∈ B.axis (!b)) (hjk : j ≤ k)
    (hne : ¬ (atLine b i j ∈ S ↔ atLine b i k ∈ S)) :
    ∃ e ∈ lineCuts B.sites S b i, j ≤ coord (!b) e.1 ∧ coord (!b) e.1 < k := by
  by_contra! hn
  apply hne
  apply interval_constant (fun t => atLine b i t ∈ S) hjk
  intro t hjt htk
  by_contra hd
  have hu : atLine b i t ∈ B.sites := by
    apply Box.mem_line.mpr
    exact ⟨hi,Box.mem_axis.mpr ⟨(Box.mem_axis.mp hj).1.trans hjt,
      htk.le.trans (Box.mem_axis.mp hk).2⟩⟩
  have hv : atLine b i (t+1) ∈ B.sites := by
    apply Box.mem_line.mpr
    exact ⟨hi,Box.mem_axis.mpr ⟨(Box.mem_axis.mp hj).1.trans (by omega),
      htk.trans_le (Box.mem_axis.mp hk).2⟩⟩
  have he : (atLine b i t, atLine b i (t+1)) ∈ lineCuts B.sites S b i :=
    mem_filter.mpr ⟨mem_cuts.mpr ⟨hu,hv,(inc_line b i t).symm,hd⟩,coord_line b i t⟩
  have hf := hn _ he
  simp only [coord_other] at hf
  omega

theorem same_on_clean_line (hi : i ∈ B.axis b) (hc : i ∉ mixed B.sites S b)
    (hj : j ∈ B.axis (!b)) (hk : k ∈ B.axis (!b)) :
    atLine b i j ∈ S ↔ atLine b i k ∈ S := by
  by_contra hd
  apply hc
  apply lineCuts_nonempty.mp
  rcases le_total j k with h | h
  · obtain ⟨e,he,_⟩ := change_between hi hj hk h hd
    exact ⟨e,he⟩
  · obtain ⟨e,he,_⟩ := change_between (S := S) hi hk hj h (fun h' => hd h'.symm)
    exact ⟨e,he⟩

/-- Every line without a change carries the same color. -/
def Common (B : Box) (S : Finset Point) (c : Prop) : Prop :=
  ∀ p ∈ B.sites, ∀ b, coord b p ∉ mixed B.sites S b → (p ∈ S ↔ c)

theorem exists_common (hu : ∀ b, disagreements B.sites S < (B.axis b).card) :
    ∃ c : Prop, Common B S c := by
  choose a ha hclean using fun b =>
    avoid_of_card ((mixed_le_total B.sites S b).trans_lt (hu b))
  refine ⟨(a true,a false) ∈ S, ?_⟩
  intro p hp b hline
  have hfirst := same_on_clean_line (Box.mem_sites.mp hp b) hline
    (Box.mem_sites.mp hp (!b)) (ha (!b))
  rw [line_coord, line_swap] at hfirst
  have hsecond := same_on_clean_line (ha (!b)) (hclean (!b))
    (show coord b p ∈ B.axis (!(!b)) by simpa using Box.mem_sites.mp hp b)
    (show a b ∈ B.axis (!(!b)) by simpa using ha b)
  apply hfirst.trans
  cases b <;> exact hsecond

variable {c : Prop}

theorem Common.mixed_of_opposite (hc : Common B S c)
    {p : Point} (hp : p ∈ B.sites) (hopp : ¬ (p ∈ S ↔ c)) (b : Bool) :
    coord b p ∈ mixed B.sites S b := by
  by_contra hn
  exact hopp (hc p hp b hn)

theorem Common.on_line (hc : Common B S c)
    (hi : i ∈ B.axis b) (hj : j ∈ B.axis (!b))
    (hclean : j ∉ mixed B.sites S (!b)) :
    atLine b i j ∈ S ↔ c := by
  apply hc _ (Box.mem_line.mpr ⟨hi,hj⟩) (!b)
  simpa only [coord_other] using hclean


theorem two_changes {l r : ℕ} (hi : i ∈ B.axis b)
    (hj : j ∈ B.axis (!b)) (hl : l ∈ B.axis (!b)) (hr : r ∈ B.axis (!b))
    (hlj : l ≤ j) (hjr : j ≤ r)
    (hdl : ¬ (atLine b i l ∈ S ↔ atLine b i j ∈ S))
    (hdr : ¬ (atLine b i j ∈ S ↔ atLine b i r ∈ S)) :
    2 ≤ (lineCuts B.sites S b i).card := by
  obtain ⟨e,he,_,hel⟩ := change_between hi hl hj hlj hdl
  obtain ⟨f,hf,hfr,_⟩ := change_between hi hj hr hjr hdr
  have hne : e ≠ f := by intro h; rw [h] at hel; omega
  exact one_lt_card.mpr ⟨e,he,f,hf,hne⟩

theorem Common.two_changes {l r : ℕ} (hc : Common B S c)
    (hi : i ∈ B.axis b) (hj : j ∈ B.axis (!b))
    (hopp : ¬ (atLine b i j ∈ S ↔ c))
    (hl : l ∈ B.axis (!b)) (hr : r ∈ B.axis (!b))
    (hcl : l ∉ mixed B.sites S (!b)) (hcr : r ∉ mixed B.sites S (!b))
    (hlj : l ≤ j) (hjr : j ≤ r) :
    2 ≤ (lineCuts B.sites S b i).card :=
  Paper.DepthGeometry.two_changes hi hj hl hr hlj hjr
    (fun he => hopp (he.symm.trans (hc.on_line hi hl hcl)))
    (fun he => hopp (he.trans (hc.on_line hi hr hcr)))

theorem Common.two_of_clearance {n : ℕ} (hc : Common B S c)
    (hu : disagreements B.sites S < n)
    (hi : i ∈ B.axis b) (hj : j ∈ B.axis (!b))
    (hopp : ¬ (atLine b i j ∈ S ↔ c))
    (hl : B.lo (!b) + n ≤ j) (hr : j + n ≤ B.hi (!b)) :
    2 ≤ (lineCuts B.sites S b i).card := by
  have hm := (mixed_le_total B.sites S (!b)).trans_lt hu
  obtain ⟨l,hl',hcl⟩ := avoid_of_card (I := Icc (j-n) j) (hm.trans_le (by
    rw [Nat.card_Icc]; omega))
  obtain ⟨r,hr',hcr⟩ := avoid_of_card (I := Icc j (j+n)) (hm.trans_le (by
    rw [Nat.card_Icc]; omega))
  simp only [mem_Icc] at hl' hr'
  exact hc.two_changes hi hj hopp (l := l) (r := r) (by simp; omega) (by simp; omega)
    hcl hcr hl'.2 hr'.1

theorem Common.two_of_buffer {n : ℕ} (hc : Common B S c)
    (hu : disagreements B.sites S < n) {p : Point} (hp : p ∈ B.sites)
    (hopp : ¬ (p ∈ S ↔ c)) (b : Bool)
    (hl : B.lo (!b) + n ≤ coord (!b) p)
    (hr : coord (!b) p + n ≤ B.hi (!b)) :
    2 ≤ (lineCuts B.sites S b (coord b p)).card :=
  hc.two_of_clearance hu (Box.mem_sites.mp hp b) (Box.mem_sites.mp hp (!b))
    (by simpa only [line_coord] using hopp) hl hr

theorem lineCuts_le (V S : Finset Point) (b : Bool) (i : ℕ) :
    (lineCuts V S b i).card ≤ (cuts V S b).card :=
  card_le_card (filter_subset _ _)

theorem two_lines_le {V : Finset Point} {j : ℕ} (hne : i ≠ j) :
    (lineCuts V S b i).card + (lineCuts V S b j).card ≤ (cuts V S b).card := by
  have hd : Disjoint (lineCuts V S b i) (lineCuts V S b j) := by
    apply disjoint_left.mpr
    intro e he he'
    exact hne ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))


end

end Paper.DepthGeometry
