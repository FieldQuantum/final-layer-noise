import Paper.ReviewSlideGeometry

/-!
# The enlarged cell rectangles, their exact side lengths and center separation
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

namespace Enlarged

theorem center_distance {L d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ count L d K)
    {u : Point} {x : Site L} (hx_not : siteCell L d K x ≠ u) :
    10*d ≤ natDist (cellCenter L d K u).1 x.1.1 + natDist (cellCenter L d K u).2 x.2.1 := by
  set M := count L d K * K
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hK hN
  have hq : 0 < L / M := by omega
  have hspec1 := axisIndex_spec hM hq x.1.2
  have hspec2 := axisIndex_spec hM hq x.2.2
  have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
  have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
  have hor : (siteCell L d K x).1 ≠ u.1 ∨ (siteCell L d K x).2 ≠ u.2 :=
    Classical.byContradiction fun h => by
      push_neg at h; exact hx_not (Prod.ext h.1 h.2)
  unfold cellCenter natDist; dsimp only
  dsimp only [M] at hspec1 hspec2 hstep1 hstep2 hwb
  rcases hor with h1 | h2
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hm := axisStart_mono (L := L) (M := M) (show (siteCell L d K x).1 + 1 ≤ u.1 by omega)
      change axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.1.1 + 1) ≤
        axisStart L (count L d K * K) u.1 at hm
      split_ifs at hstep1 <;> omega
    · have hm := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ (siteCell L d K x).1 by omega)
      change axisStart L (count L d K * K) (u.1 + 1) ≤
        axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.1.1) at hm
      split_ifs at hstep1 <;> omega
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hm := axisStart_mono (L := L) (M := M) (show (siteCell L d K x).2 + 1 ≤ u.2 by omega)
      change axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.2.1 + 1) ≤
        axisStart L (count L d K * K) u.2 at hm
      split_ifs at hstep2 <;> omega
    · have hm := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ (siteCell L d K x).2 by omega)
      change axisStart L (count L d K * K) (u.2 + 1) ≤
        axisStart L (count L d K * K) (axisIndex L (count L d K * K) x.2.1) at hm
      split_ifs at hstep2 <;> omega

variable {L M d a b i p : ℕ}

def coreAxis (L M d a b : ℕ) : Finset ℕ :=
  Icc (innerX0 (axisStart L M a) d) (innerX1 L (axisStart L M (b+1)-1) d)

def window (L M d a b i : ℕ) : Finset ℕ :=
  Icc (max (innerX0 (axisStart L M a) d) (axisStart L M i - 2*d))
      (min (innerX1 L (axisStart L M (b+1)-1) d) (axisStart L M (i+1)-1 + 2*d))

theorem width (hw : 20*d ≤ L/M) (i : ℕ) :
    axisStart L M i + 20*d ≤ axisStart L M (i+1) := by
  rw [axisStart_step]
  split_ifs <;> omega

theorem window_iff (hd : 1 ≤ d) (hw : 20*d ≤ L/M) :
    p ∈ window L M d a b i ↔ p ∈ coreAxis L M d a b ∧
      ∃ q ∈ Ico (axisStart L M i) (axisStart L M (i+1)), natDist p q ≤ 2*d := by
  have hg := width hw i
  simp only [window, coreAxis, mem_Icc, mem_Ico, natDist]
  constructor
  · intro h
    refine ⟨⟨by omega, by omega⟩, max (axisStart L M i) (min p (axisStart L M (i+1)-1)),
      ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨_,q,_,_⟩
    omega

theorem retained (hd : 1 ≤ d) (hw : 20*d ≤ L/M) (hi : i ∈ Icc a b) :
    16*d ≤ (window L M d a b i ∩ Ico (axisStart L M i) (axisStart L M (i+1))).card := by
  have hg := width hw i
  have h₁ := axisStart_mono (L := L) (M := M) (mem_Icc.mp hi).1
  have h₂ := axisStart_mono (L := L) (M := M) (show i+1 ≤ b+1 from Nat.succ_le_succ (mem_Icc.mp hi).2)
  have hsub : Ico (axisStart L M i + 2*d) (axisStart L M (i+1)-2*d) ⊆
      window L M d a b i ∩ Ico (axisStart L M i) (axisStart L M (i+1)) := by
    intro p hp
    have h := mem_Ico.mp hp
    rw [mem_inter, window_iff hd hw]
    have hmem : p ∈ Ico (axisStart L M i) (axisStart L M (i+1)) :=
      mem_Ico.mpr ⟨by omega, by omega⟩
    refine ⟨⟨?_,p,hmem,by simp [natDist]⟩,hmem⟩
    simp only [coreAxis, mem_Icc, innerX0, innerX1]
    split_ifs <;> omega
  exact le_trans (by rw [Nat.card_Ico]; omega) (card_le_card hsub)

theorem center_mem (hd : 1 ≤ d) (hw : 20*d ≤ L/M) (hi : i ∈ Icc a b) :
    (axisStart L M i + axisStart L M (i+1))/2 ∈ window L M d a b i := by
  have hg := width hw i
  have h₁ := axisStart_mono (L := L) (M := M) (mem_Icc.mp hi).1
  have h₂ := axisStart_mono (L := L) (M := M) (show i+1 ≤ b+1 from Nat.succ_le_succ (mem_Icc.mp hi).2)
  simp only [window, mem_Icc, innerX0, innerX1]
  split_ifs <;> omega

theorem interval_overlap (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    {j : ℕ} (hp : p ∈ window L M d a b i) (hq : p ∈ window L M d a b j) :
    i+2 ≤ j → False := by
  intro hij
  have hg := width hw (i+1)
  have h₁ := axisStart_mono (L := L) (M := M) (show i+1+1 ≤ j from hij)
  simp only [window, mem_Icc] at hp hq
  omega

namespace Rectangle

variable {r₀ r₁ c₀ c₁ : ℕ} {u v x : Point}

def core (L M d r₀ r₁ c₀ c₁ : ℕ) :=
  coreAxis L M d r₀ r₁ ×ˢ coreAxis L M d c₀ c₁

def Q (L M d r₀ r₁ c₀ c₁ : ℕ) (u : Point) :=
  window L M d r₀ r₁ u.1 ×ˢ window L M d c₀ c₁ u.2

theorem mem_Q (hd : 1 ≤ d) (hw : 20*d ≤ L/M) :
    x ∈ Q L M d r₀ r₁ c₀ c₁ u ↔ x ∈ core L M d r₀ r₁ c₀ c₁ ∧
      ∃ y ∈ Ico (axisStart L M u.1) (axisStart L M (u.1+1)) ×ˢ
              Ico (axisStart L M u.2) (axisStart L M (u.2+1)),
        max (natDist x.1 y.1) (natDist x.2 y.2) ≤ 2*d := by
  simp only [Q, core, mem_product, window_iff hd hw, max_le_iff]
  constructor
  · rintro ⟨⟨h₁,y₁,hy₁,hd₁⟩,h₂,y₂,hy₂,hd₂⟩
    exact ⟨⟨h₁,h₂⟩,(y₁,y₂),⟨hy₁,hy₂⟩,hd₁,hd₂⟩
  · rintro ⟨⟨h₁,h₂⟩,y,⟨hy₁,hy₂⟩,hd₁,hd₂⟩
    exact ⟨⟨h₁,y.1,hy₁,hd₁⟩,h₂,y.2,hy₂,hd₂⟩

theorem shape (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (hu : u ∈ Icc r₀ r₁ ×ˢ Icc c₀ c₁) :
    let W := Q L M d r₀ r₁ c₀ c₁ u
    W ⊆ core L M d r₀ r₁ c₀ c₁ ∧ island strictSide W ∧
      ∀ b, 16*d ≤ (W.image (coord b)).card := by
  intro W
  have hx := center_mem hd hw (mem_product.mp hu).1
  have hy := center_mem hd hw (mem_product.mp hu).2
  have hx' := mem_Icc.mp hx
  have hy' := mem_Icc.mp hy
  refine ⟨fun _ hp => ((mem_Q hd hw).mp hp).1,
    box_island_strictSide (hx'.1.trans hx'.2) (hy'.1.trans hy'.2), ?_⟩
  intro b
  cases b
  · apply le_trans (retained hd hw (mem_product.mp hu).2)
    apply card_le_card
    exact fun q hq => mem_image.mpr ⟨(_,q),mem_product.mpr ⟨hx,(mem_inter.mp hq).1⟩,rfl⟩
  · apply le_trans (retained hd hw (mem_product.mp hu).1)
    apply card_le_card
    exact fun q hq => mem_image.mpr ⟨(q,_),mem_product.mpr ⟨(mem_inter.mp hq).1,hy⟩,rfl⟩

theorem apart (hd : 1 ≤ d) (hw : 20*d ≤ L/M) {T : Labels} (hs : separated 2 T)
    (hu : u ∈ T) (hv : v ∈ T)
    (hx : x ∈ Q L M d r₀ r₁ c₀ c₁ u) (hy : x ∈ Q L M d r₀ r₁ c₀ c₁ v) : u = v := by
  by_contra hne
  have ⟨h₁,h₂⟩ := mem_product.mp hx
  have ⟨h₃,h₄⟩ := mem_product.mp hy
  rcases hs _ hu _ hv hne with h | h | h | h
  · exact interval_overlap hd hw h₁ h₃ h
  · exact interval_overlap hd hw h₃ h₁ h
  · exact interval_overlap hd hw h₂ h₄ h
  · exact interval_overlap hd hw h₄ h₂ h

theorem four_rectangles (hd : 1 ≤ d) (hw : 20*d ≤ L/M)
    (T : Labels) (x : Point) :
    (T.filter fun u => x ∈ Q L M d r₀ r₁ c₀ c₁ u).card ≤ 4 := by
  obtain ⟨U,hu,hs,hc⟩ := choose_residue (T.filter fun u => x ∈ Q L M d r₀ r₁ c₀ c₁ u) 2
    (by decide)
  have hh : U.card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    apart hd hw hs ha hb (mem_filter.mp (hu ha)).2 (mem_filter.mp (hu hb)).2
  exact hc.trans (by norm_num; omega)

end Rectangle
end Enlarged

end
end Paper.ReviewSlide
