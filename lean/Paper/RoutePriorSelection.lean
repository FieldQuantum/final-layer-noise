import Paper.RoutePriorPhysical

/-!
# S4. Concrete selection of the first s future rows and t' rightward blocks

The caps are applied to actual witness families before invoking the
ordered induction. Their sizes include zero. Only the remaining capacity
can be used by representatives of successful past rows.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.WholeCost Paper.CycleCircuit Paper.BlockIteration
open Paper.SingleSiteConcrete (chosenBlocks chosenBlocks_distinct_rows succRows)
open Paper.MaskAverage (pastLabel pastLabel_grid pastLabel_row)

noncomputable section

variable {L N d w k s t l j : ℕ} {P : Parameters}

theorem future_prefix (hN : 1 ≤ N) (hs : s ≤ N-(k+1)) :
    ∃ R : Labels, R.card = s ∧ R ⊆ grid N ∧
      (∀ p ∈ R, k < p.1) ∧ (∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 ≠ q.1) := by
  refine ⟨(range s).image (fun r => (k+1+r,0)),?_,?_,?_,?_⟩
  · rw [card_image_of_injective,card_range]
    exact fun _ _ h => Nat.add_left_cancel (Prod.mk.inj h).1
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    have := mem_range.mp hr
    exact grid_mem.mpr ⟨by dsimp; omega,hN⟩
  · intro p hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    dsimp
    omega
  · intro p hp q hq hn he
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    exact hn (Prod.ext he rfl)

theorem right_prefix (hk : k < N) (ht : t ≤ N-(l+1)) :
    ∃ Q : Labels, Q.card = t ∧ Q ⊆ grid N ∧
      ∀ p ∈ Q, p.1 = k ∧ l < p.2 := by
  refine ⟨(range t).image (fun r => (k,l+1+r)),?_,?_,?_⟩
  · rw [card_image_of_injective,card_range]
    exact fun _ _ h => Nat.add_left_cancel (Prod.mk.inj h).2
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    have := mem_range.mp hr
    exact grid_mem.mpr ⟨hk,by dsimp; omega⟩
  · intro p hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact ⟨rfl,by dsimp; omega⟩

def later (d : ℕ) (i : Site L) := N_of_Ld L d - ((blockOf L d i).1 + 1)
def rightward (d : ℕ) (i : Site L) := N_of_Ld L d - ((blockOf L d i).2 + 1)
def spare (w f t : ℕ) := w - min f w - min t (w - min f w)

/-- Apply Eq. two with the priority order of S4. Here z counts successful
past rows and a lists the selected blocks in their original order. -/
theorem capped_average (hd : 4 ≤ d) (hp : UnreadPair d)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (W : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L)
    (z : ℕ) (a : Fin j → Point)
    (hj : j = min z (spare w (later d i) (rightward d i)))
    (ha : ∀ k, a k ∈ grid (N_of_Ld L d))
    (hpast : ∀ k, (a k).1 ∈ pastRows L d w (blockOf L d i).1)
    (hdiff : ∀ k l, k ≠ l → (a k).1 ≠ (a l).1) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    let V := fun k => blockSites L d (a k)
    (∑ J : Picks V, F standard d W B Y i (selected J)) / Fintype.card (Picks V) ≤
      2*P.B * alpha P^min w (later d i + rightward d i + z) := by
  intro B Y V
  let s := min (later d i) w
  let t' := min (rightward d i) (w-s)
  have hd1 : 1 ≤ d := by omega
  have hN := grid_nonempty hd1 hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd1 hN i)).1
  obtain ⟨R,hRc,hR,hr,hdist⟩ := future_prefix hN
    (show s ≤ N_of_Ld L d - ((blockOf L d i).1+1) from min_le_left _ _)
  obtain ⟨Q,hQc,hQ,hq⟩ := right_prefix hk
    (show t' ≤ N_of_Ld L d - ((blockOf L d i).2+1) from min_le_left _ _)
  have he : j+(R.card+Q.card) = min w (later d i+rightward d i+z) := by
    rw [hRc,hQc,hj,Nat.add_comm]
    exact Methods.cap_order w (later d i) (rightward d i) z
  have hE : (∅ : Finset (Site L)) ⊆ Y := empty_subset _
  have hrows := permanent_rows hd1 hN hE hR hdist (fun p h => Or.inr (hr p h)) T
  have hcols := permanent_columns hd1 hN hQ hq T ∅ w
  have hfree (k : Fin j) : V k ⊆ Y \ ∅ := by
    rw [sdiff_empty]
    exact past_block_subset hd1 hN (hpast k) (a k).2
  have hfresh (k : Fin j) (p : Point) (h : p ∈ R) : (a k).1 ≠ p.1 :=
    ((mem_range.mp (mem_filter.mp (hpast k)).1).trans (hr p h)).ne
  obtain ⟨h₁,h₂⟩ := balanced_iteration hd hp hB hl hv hu hw hbig hwin W T ∅ i R Q a ha
    hdiff hfresh (he.le.trans (min_le_left _ _)) hE hrows hcols hfree
  simpa only [average,empty_union,he] using h₁.trans h₂

/-- The full auxiliary grid contains exactly the complete past rows. -/
abbrev Past (d w : ℕ) (i : Site L) :=
  Fin (pastRows L d w (blockOf L d i).1).card × Fin (N_of_Ld L d)

def candidates (d w : ℕ) (i : Site L) (p : Past d w i) : Finset (Site L) :=
  blockSites L d (pastLabel L d w (blockOf L d i).1 p)

theorem chosen_average (hd : 4 ≤ d) (hp : UnreadPair d)
    (hB : P.B = distanceCoefficient d + reserveCoefficient d)
    (hl : P.lam = WholeCost.rate d) (hv : P.v = discount)
    (hu : CompactRate ((side d)^2) P.r P.η)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (W : Site L → Gate Qubit) (T : Finset (Site L)) (i : Site L)
    (pat : Past d w i → Bool) :
    let B := blockWindow T d w i
    let Y := oldRegion L d w (blockOf L d i).1
    let pick := chosenBlocks (spare w (later d i) (rightward d i)) pat
    let V := fun k => candidates d w i (pick k)
    (∑ J : Picks V, F standard d W B Y i (selected J)) / Fintype.card (Picks V) ≤
      2*P.B * alpha P^min w (later d i + rightward d i + (succRows pat).card) := by
  intro B Y pick V
  have hd1 : 1 ≤ d := by omega
  have hk := (grid_mem.mp (blockOf_in_grid hd1 (grid_nonempty hd1 hbig) i)).1
  refine capped_average hd hp hB hl hv hu hw hbig hwin W T i (succRows pat).card
    (fun k => pastLabel L d w (blockOf L d i).1 (pick k)) rfl
    (fun k => pastLabel_grid hk _) (fun k => pastLabel_row _) ?_
  intro k l hkl
  exact (orderEmbOfFin (pastRows L d w (blockOf L d i).1) rfl).injective.ne
    (chosenBlocks_distinct_rows _ pat hkl)

end
end Paper.RoutePrior
