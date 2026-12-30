import Paper.DepthGeometryPeriod
import Paper.DepthGeometryGrid

/-!
# Choosing the wall before the slice and obtaining its partner
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


/-- A square around `p`, clipped to the box. -/
def Box.clip (B : Box) (p : Point) (r : ℕ) : Box :=
  ⟨fun b => max (B.lo b) (coord b p - r), fun b => min (B.hi b) (coord b p + r)⟩

variable {B : Box} {S : Finset Point} {p q x : Point} {m : Fin 4} {b : Bool} {r : ℕ}

theorem Box.mem_clip_axis {j : ℕ} :
    j ∈ (B.clip p r).axis b ↔ j ∈ B.axis b ∧ Nat.dist (coord b p) j ≤ r := by
  simp only [mem_axis,clip,Nat.dist]
  omega

theorem Box.mem_clip :
    q ∈ (B.clip p r).sites ↔ q ∈ B.sites ∧ Reach (fun _ => r) p q := by
  simp only [mem_sites,mem_clip_axis,Reach,forall_and]

theorem Box.clip_subset (B : Box) (p : Point) (r : ℕ) :
    (B.clip p r).sites ⊆ B.sites :=
  fun _ hp => (mem_clip.mp hp).1

theorem Box.center_clip (hp : p ∈ B.sites) (r : ℕ) : p ∈ (B.clip p r).sites :=
  mem_clip.mpr ⟨hp,Reach.refl _ _⟩

theorem Box.clip_width (hp : p ∈ B.sites) (b : Bool) (r : ℕ)
    (hw : r + 1 ≤ (B.axis b).card) :
    r + 1 ≤ ((B.clip p r).axis b).card := by
  have h := mem_axis.mp (mem_sites.mp hp b)
  rw [card_axis] at hw ⊢
  unfold clip
  dsimp
  omega

theorem Buffer.of_reach {k : ℕ} (hb : Buffer B b x (r+k))
    (h : Reach (fun _ => r) x p) : Buffer B b p k := by
  have hd := h b
  unfold Buffer at *
  simp only [Nat.dist] at hd
  omega

theorem Buffer.clip {k : ℕ} (hb : Buffer B b p k) (hk : k ≤ r) :
    Buffer (B.clip p r) b p k := by
  simp only [Buffer,Box.clip] at *
  omega

/-- The parity at a possible clipped end is chosen from the original hit
`x`. The choice works for all witnesses displaced by at most `r`. -/
def chooseWall (B : Box) (n : Bool) (r : ℕ) (x : Point) : Wall :=
  ⟨n, (if coord (!n) x ≤ B.lo (!n) + r then B.lo (!n) else B.hi (!n) - 1) % 2,
    Nat.mod_lt _ (by decide)⟩

theorem aligned_partner (ha : Aligned B.sites S m) (hp : p ∈ B.sites)
    (hone : p ∈ S)
    (hhi : coord (!(fixedAxis m)) p % 2 = m.val % 2 →
      coord (!(fixedAxis m)) p < B.hi (!(fixedAxis m)))
    (hlo : coord (!(fixedAxis m)) p % 2 ≠ m.val % 2 →
      B.lo (!(fixedAxis m)) < coord (!(fixedAxis m)) p) :
    ∃ q ∈ B.sites, q ∈ S ∧ Reach (fun _ => 1) p q ∧
      coord (!(fixedAxis m)) p ≠ coord (!(fixedAxis m)) q := by
  let b := fixedAxis m
  have hb := Box.mem_sites.mp hp b
  have hu := Box.mem_axis.mp (Box.mem_sites.mp hp (!b))
  by_cases he : coord (!b) p % 2 = m.val % 2
  · have h₁ := hhi he
    have hq : inc b p ∈ B.sites :=
      Box.mem_line.mpr ⟨hb,Box.mem_axis.mpr ⟨by omega,h₁⟩⟩
    refine ⟨inc b p,hq,(ha p hp hq he).mp hone,(fixed_reach m p).mono (step_le m),?_⟩
    rw [coord_inc_other]
    omega
  · have h₁ : B.lo (!b) < coord (!b) p := hlo he
    let q := atLine b (coord b p) (coord (!b) p - 1)
    have hq : q ∈ B.sites :=
      Box.mem_line.mpr ⟨hb,Box.mem_axis.mpr ⟨by omega,by omega⟩⟩
    have heq : inc b q = p := by
      unfold q; rw [inc_line,Nat.sub_add_cancel (by omega),line_coord]
    have hpar : coord (!b) q % 2 = m.val % 2 := by
      simp only [q,coord_other]
      omega
    have hs := ha q hq (by rw [show fixedAxis m = b from rfl,heq]; exact hp) hpar
    have hd := fixed_reach m q
    change q ∈ S ↔ inc b q ∈ S at hs
    change Reach (step m) q (inc b q) at hd
    rw [heq] at hs hd
    refine ⟨q,hq,hs.mpr hone,hd.symm.mono (step_le m),?_⟩
    change coord (!b) p ≠ coord (!b) q
    simp only [q,coord_other]
    omega



theorem chooseWall_partner (ha : Aligned B.sites S m) (hp : p ∈ B.sites)
    (hone : p ∈ S) (n : Bool) (hbuf : Buffer B n p 6)
    (hwidth : 2*r+2 ≤ (B.axis (!n)).card)
    (hreach : Reach (fun _ => r) x p)
    (hneed : 3 < (chooseWall B n r x).demand m) :
    ∃ q ∈ B.sites, q ∈ S ∧ Reach (fun _ => 1) p q ∧
      coord (!(fixedAxis m)) p ≠ coord (!(fixedAxis m)) q := by
  have hhi : coord (!(fixedAxis m)) p % 2 = m.val % 2 →
      coord (!(fixedAxis m)) p < B.hi (!(fixedAxis m)) := by
    by_cases hdir : fixedAxis m = n
    · rw [hdir]
      have hh := Box.mem_axis.mp (Box.mem_sites.mp hp (!n))
      have hd := hreach (!n)
      simp only [Nat.dist] at hd
      rw [Box.card_axis] at hwidth
      simp only [Wall.demand, chooseWall, hdir, ↓reduceIte] at hneed
      split_ifs at hneed <;> omega
    · have he : (!(fixedAxis m)) = n := (Bool.eq_not_of_ne (Ne.symm hdir)).symm
      rw [he]
      have := hbuf.2
      omega
  apply aligned_partner ha hp hone hhi
  by_cases hdir : fixedAxis m = n
  · rw [hdir]
    have hh := Box.mem_axis.mp (Box.mem_sites.mp hp (!n))
    have hd := hreach (!n)
    simp only [Nat.dist] at hd
    simp only [Wall.demand, chooseWall, hdir, ↓reduceIte] at hneed
    split_ifs at hneed <;> omega
  · have he : (!(fixedAxis m)) = n := (Bool.eq_not_of_ne (Ne.symm hdir)).symm
    rw [he]
    have := hbuf.1
    omega

theorem hitSquare_of_reach (ha : Aligned B.sites S m) (hp : p ∈ B.sites)
    (hone : p ∈ S) (n : Bool) (hbuf : Buffer B n x (r+6))
    (hwidth : ∀ b, 2*r+101 ≤ (B.axis b).card)
    (hreach : Reach (fun _ => r) x p) :
    HitSquare (B.clip p 100) S (chooseWall B n r x) m := by
  have hb := hbuf.of_reach hreach
  have hc := hb.clip (show 6 ≤ 100 by decide)
  refine ⟨fun b => ?_, p, Box.center_clip hp 100, hone, ?_, ?_⟩
  · exact (by decide : 100 ≤ 101).trans (Box.clip_width hp b 100 (by
      have := hwidth b
      omega))
  · exact ⟨by change (B.clip p 100).lo n + 5 ≤ coord n p; have := hc.1; omega,
      by change coord n p + 5 ≤ (B.clip p 100).hi n; have := hc.2; omega⟩
  · intro hneed
    obtain ⟨q,hq,hbq,hd,hne⟩ :=
      chooseWall_partner ha hp hone n hb (by have := hwidth (!n); omega) hreach hneed
    exact ⟨q,Box.mem_clip.mpr ⟨hq,hd.mono (fun _ => by decide)⟩, hbq,
      Buffer.of_reach (r := 1) (k := 5) hc hd, hne⟩


end

end Paper.DepthGeometry
