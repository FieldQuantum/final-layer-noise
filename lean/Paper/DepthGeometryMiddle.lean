import Paper.DepthGeometryDetail

/-!
# Middle lines of missed walls and exact physical clipping
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellJoint
open scoped Classical

variable {L N K ℓ d j i a r t c : ℕ} {v w x p : Point} {S : Finset Point}
  {P : Partition L (N*K) ℓ} {b : Bool} {B T : Box}

namespace MissGrid

/-- Use the upper middle site when the physical cell width is even. -/
def middle (P : Partition L (N*K) ℓ) (b : Bool) (c : ℕ) : ℕ :=
  P.cut b c + (P.cut b (c+1) - P.cut b c)/2

/-- Clearance is the distance to a site outside the wall. -/
theorem middle_clearance (hc : c < N*K) {y : ℕ} (hy : y < L)
    (h : Nat.dist (middle P b c) y < ℓ/2) : P.loc b y = c := by
  apply (P.loc_eq_iff b hy hc).mpr
  have := (P.width b c hc).1
  unfold Nat.dist middle at h
  omega

theorem middle_buffer (P : Partition L (N*K) ℓ) (b : Bool)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hv : v ∈ grid N) (ht : 0 < t) (htd : d ≤ t*ℓ)
    (hc : lowerCell K (coord b v) j + t ≤ c)
    (hc' : c + 1 + t ≤ upperCell N K (coord b v) j) :
    let V := region P v j
    Buffer (core L d V) b (atLine b (middle P b c) 0) (t*ℓ-d) := by
  intro V
  have hu := (block_bounds hK (coord_lt b hv) j).2.2.2
  have hm : c+1 ≤ N*K := by omega
  have hlo : V.lo b = P.cut b (lowerCell K (coord b v) j) := rfl
  have hhi : V.hi b + 1 = P.cut b (upperCell N K (coord b v) j) :=
    (region_limits P hℓ hK hv b j).2.1
  have ha := cut_gap P b hc ((Nat.le_succ c).trans hm)
  have hz := cut_gap P b hc' hu
  have hwidth := (P.width b c hm).1
  have hcl := (core_lo L d V b).2
  have hch := (core_hi L d V b).2
  have htd := Nat.mul_le_mul_right ℓ (show 1 ≤ t from ht)
  simp only [Buffer,coord_line,middle]
  omega

/-- The straight zero segment can use the actual middle of the normal
interval and the entire tangential span of the underlying block. -/
theorem middle_segment (P : Partition L (N*K) ℓ) (hK : 0 < K) (hℓ : d/2+1 < ℓ/2)
    (hv : v ∈ grid N) (ha : 0 < a) (b : Bool) (hw : coord b v = coord b w)
    (hc : c < N*K) (hdist : axisDist K (coord (!b) w) c = 2*a)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q)
    (hdj : d ≤ j*ℓ) (ht : 0 < t) (htd : d ≤ t*ℓ)
    (hc₁ : lowerCell K (coord (!b) v) j + t ≤ c)
    (hc₂ : c + 1 + t ≤ upperCell N K (coord (!b) v) j) :
    ZeroSegment (core L d (region P v j)) S b (firstSite P v b) (lastSite P v b)
      (middle P (!b) c) := by
  obtain ⟨hl,hu⟩ := span_buffer P hK (by omega) hv b hdj
  have hb := middle_buffer (d := d) P (!b) hK (by omega) hv ht htd hc₁ hc₂
  simp only [Buffer,coord_line] at hb
  refine ⟨Icc_subset_Icc (by omega) (by omega),Box.mem_axis.mpr (by omega),?_⟩
  intro k hk hm
  obtain ⟨q,hq,hz,hpq⟩ := hr _ hm
  have h₁ := hpq b
  have h₂ := hpq (!b)
  dsimp only at h₁ h₂
  rw [coord_line] at h₁
  rw [coord_other] at h₂
  have hspan := near_span P hK (by omega) hv b hk (coord_lt b hq) (h₁.trans (by omega))
  have hn := middle_clearance (P := P) hc (coord_lt (!b) hq) (h₂.trans_lt hℓ)
  have he : blockDist K w (P.cell q) =
      max (axisDist K (coord b w) (P.loc b (coord b q)))
        (axisDist K (coord (!b) w) (P.loc (!b) (coord (!b) q))) := by
    cases b
    · exact max_comm _ _
    · rfl
  apply hz
  refine mem_filter.mpr ⟨hq, ?_⟩
  rw [he, ← hw, hn, hdist, max_eq_right (by omega)]

end MissGrid

/-- The whole clipped radius-four neighborhood lies in the first or last
eight sites when a ray is short. The weighting rule allows ten. -/
theorem clip_eight (hx : x ∈ T.sites) (hr : Reach (fun _ => r) x p)
    (hn : ¬ Buffer (T.enlarge L (r+5)) b p 4) :
    ∀ q ∈ ((T.enlarge L (r+5)).clip p 4).sites,
      coord b q < 8 ∨ L ≤ coord b q + 8 := by
  intro q hq
  have h₁ := Box.mem_axis.mp (Box.mem_sites.mp hx b)
  have h₂ := hr b
  have h₃ := (Box.mem_clip.mp hq).2 b
  simp only [Buffer,Box.enlarge,Nat.dist] at hn h₂ h₃
  omega

/-- A long ray meets a monochromatic perpendicular line within the
prescribed number of steps. -/
theorem ray_line (hu : disagreements B.sites S < r) (b : Bool) (i : ℕ) :
    (B.lo b + r ≤ i → i ≤ B.hi b →
      ∃ k ∈ B.axis b, k ≤ i ∧ i ≤ k + r ∧ k ∉ mixed B.sites S b) ∧
    (B.lo b ≤ i → i + r ≤ B.hi b →
      ∃ k ∈ B.axis b, i ≤ k ∧ k ≤ i + r ∧ k ∉ mixed B.sites S b) := by
  have hm := (mixed_le_total B.sites S b).trans_lt hu
  constructor
  · intro hl hh
    obtain ⟨k,hk,hk'⟩ := avoid_of_card (I := Icc (i-r) i) (hm.trans_le (by
      rw [Nat.card_Icc]; omega))
    rw [mem_Icc] at hk
    exact ⟨k,Box.mem_axis.mpr (by omega),hk.2,by omega,hk'⟩
  · intro hl hh
    obtain ⟨k,hk,hk'⟩ := avoid_of_card (I := Icc i (i+r)) (hm.trans_le (by
      rw [Nat.card_Icc]; omega))
    rw [mem_Icc] at hk
    exact ⟨k,Box.mem_axis.mpr (by omega),hk.1,hk.2,hk'⟩

end

end Paper.DepthGeometry
