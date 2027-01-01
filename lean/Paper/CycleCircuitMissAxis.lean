import Paper.DepthGeometryCore
import Paper.ShellJointRecordDefs

/-!
# Straight segments of missed shells on nonuniform cells

Use the whole tangential span of the underlying block. In the normal
direction choose a site with clearance d/2+1 inside a single shell cell.
At the tangential ends an attainable output is at most one cell outside
the span, still within the shell because its radius is at least two.
-/

set_option autoImplicit false
namespace Paper.DepthGeometry.MissGrid
open FinalLayer Finset
open Paper.ShellJoint (fullShell)
noncomputable section

variable {L N K ℓ d j a c t : ℕ} {v w : Point} {S : Finset Point}

def firstSite (P : Partition L (N*K) ℓ) (v : Point) (b : Bool) :=
  P.cut b (coord b v * K)

def lastSite (P : Partition L (N*K) ℓ) (v : Point) (b : Bool) :=
  P.cut b ((coord b v + 1) * K) - 1

theorem span_length (P : Partition L (N*K) ℓ) (hK : 0 < K) (hl : 0 < ℓ)
    (hv : v ∈ grid N) (b : Bool) :
    K * ℓ ≤ (Icc (firstSite P v b) (lastSite P v b)).card := by
  have h := Nat.mul_le_mul_right K (show coord b v + 1 ≤ N from coord_lt b hv)
  have hg := (P.gap b (Nat.mul_le_mul_right K (Nat.le_succ _)) h).1
  rw [Nat.succ_mul, Nat.add_sub_cancel_left] at hg
  rw [Nat.card_Icc, firstSite, lastSite, Nat.succ_mul]
  have := Nat.mul_pos hK hl
  omega

theorem cut_gap (P : Partition L (N*K) ℓ) (b : Bool) {a z : ℕ}
    (h : a+t ≤ z) (hz : z ≤ N*K) :
    P.cut b a + t*ℓ ≤ P.cut b z := by
  have hg := (P.gap b (show a ≤ z by omega) hz).1
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right ℓ (by omega : t ≤ z-a)) _) hg

/-- The underlying physical block is in the core, with additional clearance
on both ends when all four sides are artificial. -/
theorem span_buffer (P : Partition L (N*K) ℓ) (hK : 0 < K)
    (hl : 0 < ℓ) (hv : v ∈ grid N) (b : Bool) (hdj : d ≤ j*ℓ) :
    let V := region P v j
    (core L d V).lo b + outerBuffer L d ℓ j V ≤ firstSite P v b ∧
    lastSite P v b + outerBuffer L d ℓ j V ≤ (core L d V).hi b := by
  intro V
  have hh := block_bounds hK (coord_lt b hv) j
  have hlo : V.lo b = P.cut b (lowerCell K (coord b v) j) := rfl
  have hhi : V.hi b + 1 = P.cut b (upperCell N K (coord b v) j) :=
    (region_limits P hl hK hv b j).2.1
  have hb : outerBuffer L d ℓ j V ≤ j*ℓ-d := by unfold outerBuffer; split <;> omega
  constructor
  · rw [firstSite]
    by_cases hc : 0 < V.lo b
    · have hp : 0 < lowerCell K (coord b v) j := by
        by_contra! he
        rw [hlo, Nat.eq_zero_of_le_zero he, P.start] at hc
        omega
      have hm : lowerCell K (coord b v) j + j ≤ coord b v * K := by
        unfold lowerCell at *
        omega
      have hg := cut_gap P b hm (hh.2.1.le.trans (hh.2.2.1.trans hh.2.2.2))
      have := (core_lo L d V b).2
      omega
    · have hn : ¬∀ f : Face, f.artificial L V := fun h => hc (h ⟨b,false⟩)
      simp only [outerBuffer, if_neg hn, add_zero, core, if_neg hc]
      omega
  · rw [lastSite]
    by_cases hc : V.hi b + 1 < L
    · have hp : upperCell N K (coord b v) j < N*K := by
        by_contra! he
        rw [hhi, le_antisymm hh.2.2.2 he, P.finish] at hc
        omega
      have hm : (coord b v+1)*K + j ≤ upperCell N K (coord b v) j := by
        unfold upperCell at *
        omega
      have hg := cut_gap P b hm hh.2.2.2
      have hpos := P.strict b hh.2.1 (hh.2.2.1.trans hh.2.2.2)
      have := (core_hi L d V b).2
      omega
    · have hn : ¬∀ f : Face, f.artificial L V := fun h => hc (h ⟨b,true⟩)
      have := P.monotone b hh.2.2.1 hh.2.2.2
      simp only [outerBuffer, if_neg hn, add_zero, core, if_neg hc]
      omega

def wallSite (P : Partition L (N*K) ℓ) (d : ℕ) (b : Bool) (c : ℕ) : ℕ :=
  P.cut b c + (d/2 + 1)

theorem wall_buffer (P : Partition L (N*K) ℓ) (b : Bool)
    (hK : 0 < K) (hℓ : 2*(d/2+1) < ℓ) (hv : v ∈ grid N)
    (ht : 0 < t) (hc : lowerCell K (coord b v) j + t ≤ c)
    (hc' : c + 1 + t ≤ upperCell N K (coord b v) j) :
    let V := region P v j
    let x := wallSite P d b c
    (core L d V).lo b + (t*ℓ-d) ≤ x ∧ x + (t*ℓ-d) ≤ (core L d V).hi b := by
  intro V x
  have hu := (block_bounds hK (coord_lt b hv) j).2.2.2
  have hM : c+1 ≤ N*K := by omega
  have hlo : V.lo b = P.cut b (lowerCell K (coord b v) j) := rfl
  have hhi : V.hi b + 1 = P.cut b (upperCell N K (coord b v) j) :=
    (region_limits P (by omega) hK hv b j).2.1
  have ha := cut_gap P b hc ((Nat.le_succ c).trans hM)
  have hz := cut_gap P b hc' hu
  have hwidth := (P.width b c hM).1
  have hcl := (core_lo L d V b).2
  have hch := (core_hi L d V b).2
  have htd := Nat.mul_le_mul_right ℓ (show 1 ≤ t from ht)
  dsimp only [x, wallSite]
  omega

theorem near_span (P : Partition L (N*K) ℓ) (hK : 0 < K) (hl : 0 < ℓ)
    (hv : v ∈ grid N) (b : Bool) {i x : ℕ}
    (hi : i ∈ Icc (firstSite P v b) (lastSite P v b))
    (hx : x < L) (hix : Nat.dist i x ≤ ℓ) :
    axisDist K (coord b v) (P.loc b x) ≤ 1 := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  rw [firstSite] at hlo
  rw [lastSite] at hhi
  have hm := block_bounds hK (coord_lt b hv) 0
  have hu := hm.2.2.1.trans hm.2.2.2
  have hpos := P.strict b hm.2.1 hu
  have hmax := P.cut_le b hu
  have hil : i < L := by omega
  obtain ⟨hit,hi₁,hi₂⟩ := P.locate b i hil
  have hlow : coord b v * K ≤ P.loc b i := by
    by_contra! h
    have := P.monotone b (show P.loc b i+1 ≤ coord b v * K from h) (hm.2.1.le.trans hu)
    omega
  have hhigh : P.loc b i < (coord b v+1)*K := by
    by_contra! h
    have := P.monotone b h hit.le
    omega
  have h₁ := P.loc_close b hil hx hix
  have h₂ := P.loc_close b hx hil (by rw [Nat.dist_comm]; exact hix)
  unfold axisDist
  omega

theorem near_wall (P : Partition L (N*K) ℓ) (hℓ : 2*(d/2+1) < ℓ)
    (b : Bool) (hc : c < N*K) {x : ℕ} (hx : x < L)
    (hxc : Nat.dist (wallSite P d b c) x ≤ d/2+1) :
    P.loc b x = c := by
  apply (P.loc_eq_iff b hx hc).mpr
  have h := (P.width b c hc).1
  unfold Nat.dist wallSite at hxc
  omega

theorem wall_zero (P : Partition L (N*K) ℓ) (hK : 0 < K) (hℓ : 2*(d/2+1) < ℓ)
    (hv : v ∈ grid N) (ha : 0 < a) (b : Bool) (hw : coord b v = coord b w)
    (hc : c < N*K) (hdist : axisDist K (coord (!b) w) c = 2*a)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q)
    (i : ℕ) (hi : i ∈ Icc (firstSite P v b) (lastSite P v b)) :
    atLine b i (wallSite P d (!b) c) ∉ S := by
  intro hm
  obtain ⟨q,hq,hz,hpq⟩ := hr _ hm
  have h₁ := hpq b
  have h₂ := hpq (!b)
  dsimp only at h₁ h₂
  rw [coord_line] at h₁
  rw [coord_other] at h₂
  have ht := near_span P hK (by omega) hv b hi (coord_lt b hq) (h₁.trans (by omega))
  have hn := near_wall P hℓ (!b) hc (coord_lt (!b) hq) h₂
  have he : blockDist K w (P.cell q) =
      max (axisDist K (coord b w) (P.loc b (coord b q)))
        (axisDist K (coord (!b) w) (P.loc (!b) (coord (!b) q))) := by
    cases b
    · exact max_comm _ _
    · rfl
  apply hz
  refine mem_filter.mpr ⟨hq, ?_⟩
  rw [he, ← hw, hn, hdist, max_eq_right (by omega)]

theorem wall_segment (P : Partition L (N*K) ℓ) (hK : 0 < K) (hℓ : 2*(d/2+1) < ℓ)
    (hv : v ∈ grid N) (ha : 0 < a) (b : Bool) (hw : coord b v = coord b w)
    (hc : c < N*K) (hdist : axisDist K (coord (!b) w) c = 2*a)
    (hr : ∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q)
    (hdj : d ≤ j*ℓ)
    (hfix : wallSite P d (!b) c ∈ (core L d (region P v j)).axis (!b)) :
    ZeroSegment (core L d (region P v j)) S b (firstSite P v b) (lastSite P v b)
      (wallSite P d (!b) c) := by
  obtain ⟨hl,hu⟩ := span_buffer P hK (by omega) hv b hdj
  exact ⟨Icc_subset_Icc (by omega) (by omega), hfix,
    wall_zero P hK hℓ hv ha b hw hc hdist hr⟩

end
end Paper.DepthGeometry.MissGrid
