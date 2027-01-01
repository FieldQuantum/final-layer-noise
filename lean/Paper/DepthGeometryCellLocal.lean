import Paper.DepthGeometryWitness

/-!
# The local cell estimate with double weights at physical boundaries
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {L ℓ r : ℕ} {E T : Box} {S : Finset Point} {x p : Point}

/-- A physical endpoint lies within ten sites in one coordinate. -/
def nearEnd (L : ℕ) (p : Point) : Prop :=
  ∃ b, coord b p < 10 ∨ L ≤ coord b p + 10

/-- Count a change twice if its lower endpoint is near the physical boundary. -/
def edgeCost (L : ℕ) (e : Edge) : ℕ := if nearEnd L e.1 then 2 else 1

def boxCost (L : ℕ) (E : Box) (S : Finset Point) : ℕ :=
  ∑ e ∈ badEdges (gridEdges E.sites) S, edgeCost L e

theorem disagreement_le_cost (L : ℕ) (E : Box) (S : Finset Point) :
    disagreements E.sites S ≤ boxCost L E S := by
  have hh (e : Edge) (_ : e ∈ badEdges (gridEdges E.sites) S) : 1 ≤ edgeCost L e := by
    unfold edgeCost
    split <;> omega
  simpa only [disagreements,boxCost,sum_const,smul_eq_mul,mul_one] using sum_le_sum hh

theorem boxCost_mono {C : Box} (hc : C.sites ⊆ E.sites) :
    boxCost L C S ≤ boxCost L E S :=
  sum_le_sum_of_subset_of_nonneg (bad_mono hc S) (fun _ _ _ => Nat.zero_le _)

/-- Under a common-zero background, a one forces a change along each of
the two axes within the clipped radius-four square. -/
theorem local_mixed (hc : Common E S False) (hu : disagreements E.sites S < 4)
    (hw : ∀ b, 5 ≤ (E.axis b).card) (hp : p ∈ E.sites) (hb : p ∈ S) (b : Bool) :
    coord b p ∈ mixed (E.clip p 4).sites S b := by
  obtain ⟨j,hj,hclean⟩ := avoid_of_card
    (((mixed_le_total E.sites S (!b)).trans_lt hu).trans_le
      ((by decide : 4 ≤ 5).trans (Box.clip_width hp (!b) 4 (hw _))))
  have hp' := Box.center_clip hp 4
  have hz := hc.on_line (Box.mem_sites.mp hp b) (Box.mem_clip_axis.mp hj).1 hclean
  by_contra hne
  have he := same_on_clean_line (Box.mem_sites.mp hp' b) hne
    (Box.mem_sites.mp hp' (!b)) hj
  rw [line_coord] at he
  exact hz.mp (he.mp hb)

theorem local_pair (hc : Common E S False) (hu : disagreements E.sites S < 4)
    (hw : ∀ b, 5 ≤ (E.axis b).card) (hp : p ∈ E.sites) (hb : p ∈ S) :
    2 ≤ disagreements (E.clip p 4).sites S := by
  have hh (b : Bool) : 1 ≤ (mixed (E.clip p 4).sites S b).card :=
    card_pos.mpr ⟨_,local_mixed hc hu hw hp hb b⟩
  exact (Nat.add_le_add (hh true) (hh false)).trans (mixed_sum _ _ true)

theorem near_weight (L : ℕ) (E : Box) (S : Finset Point)
    (hn : ∀ q ∈ E.sites, nearEnd L q) :
    boxCost L E S = 2 * disagreements E.sites S := by
  have he : ∀ e ∈ badEdges (gridEdges E.sites) S, edgeCost L e = 2 := by
    rintro ⟨u,v⟩ h
    exact if_pos (hn u (mem_gridEdges.mp (mem_filter.mp h).1).1)
  rw [boxCost,sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]
  rfl



/-- Enlarge each side by `r` sites and clip only at physical ends. -/
def Box.enlarge (T : Box) (L r : ℕ) : Box :=
  ⟨fun b => T.lo b - r, fun b => min (L-1) (T.hi b + r)⟩

theorem Box.mem_enlarge {T : Box} (hx : x ∈ T.sites) (hp : p ∈ grid L)
    (h : Reach (fun _ => r) x p) : p ∈ (T.enlarge L r).sites := by
  apply Box.mem_sites.mpr
  intro b
  have hj := Box.mem_axis.mp (Box.mem_sites.mp hx b)
  have hi := coord_lt b hp
  have hh := h b
  simp only [Box.mem_axis,Box.enlarge,Nat.dist] at *
  omega

theorem Box.enlarge_sub (hT : T.sites ⊆ grid L) (r : ℕ) :
    T.sites ⊆ (T.enlarge L r).sites :=
  fun _ hp => Box.mem_enlarge hp (hT hp) (Reach.refl _ _)

theorem clip_near_of_no_buffer (hx : x ∈ T.sites) (hr : Reach (fun _ => r) x p)
    {b : Bool} (hn : ¬ Buffer (T.enlarge L (r+5)) b p 4) :
    ∀ q ∈ ((T.enlarge L (r+5)).clip p 4).sites, nearEnd L q := by
  intro q hq
  have h₁ := Box.mem_axis.mp (Box.mem_sites.mp hx b)
  have h₂ := hr b
  have h₃ := (Box.mem_clip.mp hq).2 b
  simp only [Buffer,Box.enlarge,Nat.dist] at hn h₂ h₃
  exact ⟨b,by omega⟩

/-- A deficient enlargement has common label one. A witness more than four
sites from both ends of both axes costs two changes on each central line.
Otherwise the two changes in the clipped square both have weight two. -/
theorem cell_local_one (hx : x ∈ T.sites) (hr : Reach (fun _ => r) x p)
    (hp : p ∈ grid L) (hb : p ∈ S)
    (hw : ∀ b, 5 ≤ ((T.enlarge L (r+5)).axis b).card)
    (hcost : boxCost L (T.enlarge L (r+5)) S < 4) :
    Common (T.enlarge L (r+5)) S True := by
  let E := T.enlarge L (r+5)
  have he : p ∈ E.sites := Box.mem_enlarge hx hp (hr.mono fun _ => Nat.le_add_right _ _)
  have hu : disagreements E.sites S < 4 := (disagreement_le_cost _ _ _).trans_lt hcost
  obtain ⟨c,hc⟩ := exists_common (B := E) (S := S) fun b => hu.trans_le
    ((by decide : 4 ≤ 5).trans (hw b))
  by_cases ht : c
  · simpa only [iff_true_intro ht] using hc
  have hz : Common E S False := by simpa only [iff_false_intro ht] using hc
  exfalso
  by_cases hbuf : ∀ b, Buffer E b p 4
  · have hline (b : Bool) : 2 ≤ (cuts E.sites S b).card :=
      (hz.two_of_buffer hu he (fun hh => hh.mp hb) b (hbuf (!b)).1 (hbuf (!b)).2).trans
        (lineCuts_le _ _ _ _)
    exact not_le.mpr hu ((Nat.add_le_add (hline true) (hline false)).trans_eq
      (cuts_sum E.sites S true))
  · push_neg at hbuf
    obtain ⟨b,hn⟩ := hbuf
    have hweight := near_weight L (E.clip p 4) S (clip_near_of_no_buffer hx hr hn)
    have hl := local_pair hz hu hw he hb
    have hm : boxCost L (E.clip p 4) S < 4 :=
      (boxCost_mono (E.clip_subset p 4)).trans_lt hcost
    omega



theorem many_ones_in_tile (hsub : T.sites ⊆ E.sites)
    (hw : ∀ b, ℓ ≤ (T.axis b).card)
    (hc : Common E S True) (hu : disagreements E.sites S < 4) :
    (ℓ-3)^2 ≤ (T.sites ∩ S).card := by
  let A := T.axis true \ mixed E.sites S true
  have hs : A ×ˢ T.axis false ⊆ T.sites ∩ S := by
    intro q hq
    obtain ⟨hu,hv⟩ := mem_product.mp hq
    obtain ⟨ht,hclean⟩ := mem_sdiff.mp hu
    have hT : q ∈ T.sites := mem_product.mpr ⟨ht,hv⟩
    exact mem_inter.mpr ⟨hT,(hc q (hsub hT) true hclean).mpr trivial⟩
  have hm := (mixed_le_total E.sites S true).trans_lt hu
  have h := hw true
  have hcard : (T.axis true).card ≤ A.card + (mixed E.sites S true).card :=
    card_le_card_sdiff_add_card
  apply le_trans _ (card_le_card hs)
  rw [card_product,pow_two]
  exact Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (hw false))

theorem cell_local_area (hx : x ∈ T.sites) (hr : Reach (fun _ => r) x p)
    (hp : p ∈ grid L) (hb : p ∈ S)
    (hsg : T.sites ⊆ grid L) (hℓ : 5 ≤ ℓ) (hw : ∀ b, ℓ ≤ (T.axis b).card)
    (hcost : boxCost L (T.enlarge L (r+5)) S < 4) :
    (ℓ-3)^2 ≤ (T.sites ∩ S).card := by
  have hsub := Box.enlarge_sub hsg (r+5)
  have hwide (b : Bool) : 5 ≤ ((T.enlarge L (r+5)).axis b).card := by
    refine (hℓ.trans (hw b)).trans (card_le_card ?_)
    intro j hj
    have hq := Box.mem_line.mpr ⟨hj,Box.mem_sites.mp hx (!b)⟩
    exact (Box.mem_line.mp (hsub hq)).1
  exact many_ones_in_tile hsub hw (cell_local_one hx hr hp hb hwide hcost)
    ((disagreement_le_cost _ _ _).trans_lt hcost)


end

end Paper.DepthGeometry
