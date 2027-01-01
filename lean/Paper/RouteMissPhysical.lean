import Paper.RouteMiss
import Paper.DepthGeometryMiddle

/-!
# A neighboring missed shell on the physical grid (SM 2998–3001)

The two possible axes and the two signs along each axis are handled in
the original coordinates, including nonuniform cell widths and clipping.
-/

set_option autoImplicit false

namespace Paper.DepthGeometry.MissGrid

open FinalLayer Finset
open Paper.ShellJoint Paper.DepthProof
open scoped Classical

noncomputable section

variable {L N K ℓ d j a c : ℕ} {v w : Point} {S : Finset Point}

/-- The facing wall lies inside the center block. Even if the core ends at
the opposite physical face of that block, there are at least `(K-2s)ℓ`
sites on that side of the middle line. -/
theorem facing_clearance (P : Partition L (N*K) ℓ) (b : Bool)
    (hl : 0 < ℓ) (hv : v ∈ grid N) (ha : a ≤ 6000)
    (hadj : coord b v+1 = coord b w ∨ coord b w+1 = coord b v)
    (hc : c < N*K) (hlo : lowerCell K (coord b v) j + j ≤ c)
    (hhi : c+1+j ≤ upperCell N K (coord b v) j)
    (hdist : axisDist K (coord b w) c = 2*a) :
    let x := middle P b c
    x ∈ Icc (firstSite P v b) (lastSite P v b) ∧
    ((coord b v+1 = coord b w ∧ firstSite P v b + (K-2*6000)*ℓ ≤ x) ∨
     (coord b w+1 = coord b v ∧ x + (K-2*6000)*ℓ ≤ lastSite P v b)) := by
  have hb : coord b v * K ≤ c ∧ c+1 ≤ (coord b v+1)*K := by
    unfold lowerCell at hlo
    unfold upperCell at hhi
    omega
  have hu := Nat.mul_le_mul_right K (show coord b v+1 ≤ N from coord_lt b hv)
  have hm : P.cut b c ≤ middle P b c ∧ middle P b c < P.cut b (c+1) := by
    have := (P.width b c hc).1
    unfold middle
    omega
  dsimp only [firstSite,lastSite]
  refine ⟨mem_Icc.mpr ⟨(P.monotone b hb.1 hc.le).trans hm.1,?_⟩,?_⟩
  · have := P.monotone b hb.2 hu
    omega
  unfold axisDist at hdist
  rcases hadj with h | h
  · refine Or.inl ⟨h,?_⟩
    rw [← h] at hdist
    simp only [Nat.succ_mul] at hdist
    have hgap : coord b v*K + (K-2*6000) ≤ c := by omega
    exact (cut_gap P b hgap hc.le).trans hm.1
  · refine Or.inr ⟨h,?_⟩
    rw [h] at hdist
    have hgap : c+1+(K-2*6000) ≤ (coord b v+1)*K := by
      rw [Nat.succ_mul (coord b v) K] at hb ⊢
      omega
    have := cut_gap P b hgap hu
    omega

/-- Fix the middle line before choosing the slice. Its normal clearances
in the core and at the far block face are independent of the labels. -/
theorem facing_middle (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hv : v ∈ grid N) (hw : w ∈ grid N) (hs : side v w) (hne : w ≠ v)
    (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) (ha : a ∈ Icc 1 6000) :
    let B := core L d (region P v j)
    ∃ (b : Bool) (c : ℕ), coord b v = coord b w ∧
      let x := middle P (!b) c
      x ∈ Icc (firstSite P v (!b)) (lastSite P v (!b)) ∧
      ((coord (!b) v+1 = coord (!b) w ∧ firstSite P v (!b) + (K-2*6000)*ℓ ≤ x) ∨
       (coord (!b) w+1 = coord (!b) v ∧ x + (K-2*6000)*ℓ ≤ lastSite P v (!b))) ∧
      (49*K/100)*ℓ < (K-2*6000)*ℓ ∧
      B.lo (!b) + (j*ℓ-d) ≤ x ∧ x + (j*ℓ-d) ≤ B.hi (!b) ∧
      ∀ S : Finset Point,
        (∀ p ∈ S, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q) →
        ZeroSegment B S b (firstSite P v b) (lastSite P v b) x := by
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  obtain ⟨hhalf,_,_,_,hgap⟩ := clearances hd hℓ hK
  have hdj : d ≤ j*ℓ := le_trans (by omega) (Nat.le_mul_of_pos_left ℓ (by omega : 0 < j))
  obtain ⟨b,he,hadj⟩ := neighbor_orientation hs hne
  obtain ⟨c,hc,hlo,hhi,hdist⟩ := neighbor_cell (coord_lt (!b) hv) (coord_lt (!b) hw)
    ha₁ (by omega : j+2*a ≤ K) hadj
  obtain ⟨hin,hfar⟩ := facing_clearance P (!b) (by omega) hv ha₂ hadj hc hlo hhi hdist
  have hbuf := middle_buffer P (!b) (by omega) (by omega) hv (by omega) hdj hlo hhi
  simp only [Buffer,coord_line] at hbuf
  exact ⟨b,c,he,hin,hfar,hgap,hbuf.1,hbuf.2,fun _ hr =>
    middle_segment P (by omega) hhalf hv ha₁ b he hc hdist hr hdj (by omega) hdj hlo hhi⟩

private theorem outer_eq (L d ℓ j : ℕ) (V : Box) :
    outerBuffer L d ℓ j V = if physicalSides L V = 0 then j*ℓ-d else 0 := by
  have h (b : Bool) : faceCount L V b ≤ 2 := by
    unfold faceCount
    split_ifs <;> omega
  have he : (∀ f : Face, f.artificial L V) ↔ physicalSides L V = 0 := by
    rw [all_artificial]
    unfold physicalSides
    have := h true
    have := h false
    omega
  simp only [outerBuffer,he]

/-- A common label one forces the printed strict threshold in each
physical-side case. The count uses the two successive one-change tests. -/
theorem neighbor_lower {b : Bool} {x : ℕ} (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100)
    (hl : (core L d (region P v j)).lo (!b) + (j*ℓ-d) ≤ x)
    (hr : x + (j*ℓ-d) ≤ (core L d (region P v j)).hi (!b))
    (hz : ZeroSegment (core L d (region P v j)) S b (firstSite P v b) (lastSite P v b) x)
    (hc : Common (core L d (region P v j)) S True) :
    let V := region P v j
    let T := if physicalSides L V = 0 then (K:ℝ)*ℓ + 2*((j:ℝ)*ℓ) - 2*d
             else (K:ℝ)*ℓ + (j:ℝ)*ℓ - d
    cap L V < T ∧ T ≤ (disagreements (core L d V).sites S : ℝ) := by
  have hdj : d ≤ j*ℓ := le_trans (by omega) (Nat.le_mul_of_pos_left ℓ (by omega : 0 < j))
  obtain ⟨htl,htr⟩ := span_buffer P (by omega) (by omega) hv b hdj
  have hcost := neighbor_changes hz hc hl hr htl htr
  have hlen := span_length P (by omega) (by omega) hv b
  have hsum := cuts_sum (core L d (region P v j)).sites S b
  have hsize := Nat.mul_le_mul_right ℓ (by omega : 2*j ≤ K)
  rw [Nat.mul_assoc] at hsize
  have ht : outerBuffer L d ℓ j (region P v j) ≤ j*ℓ-d := by
    unfold outerBuffer
    split <;> omega
  have hcount : K*ℓ + (j*ℓ-d) + outerBuffer L d ℓ j (region P v j) ≤
      disagreements (core L d (region P v j)).sites S := by
    dsimp only at hcost
    omega
  have hreal : ((K*ℓ + (j*ℓ-d) + outerBuffer L d ℓ j (region P v j) : ℕ) : ℝ) ≤
      disagreements (core L d (region P v j)).sites S := by exact_mod_cast hcount
  rw [outer_eq] at hreal
  refine ⟨(core_minimum P hd hℓ hK hN hv hj hu).1,?_⟩
  split_ifs at hreal ⊢ <;>
    simp only [Nat.cast_add,Nat.cast_sub hdj,Nat.cast_mul,Nat.cast_zero] at hreal <;>
    linarith only [hreal]

/-- On every slice of a physical backward history, starting on the eligible
outputs of a neighboring-miss record, the common label below the cap is zero.
Strict slack in the geometric threshold also covers equality at the cap. -/
theorem record_neighbor_zero {A : Finset ℕ} {ξ : Record} {σ : ℕ → Fin 4}
    {H : ℕ → Finset Point} (P : Partition L (N*K) ℓ)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hσ : Cyclic σ) (hv : v ∈ grid N) (hw : w ∈ grid N) (hs : side v w)
    (hne : w ≠ v) (ha : a ∈ Icc 1 6000)
    (hξ : ξ ∈ records P d v A (fullShell P w a))
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d H)
    (h₀ : H 0 ⊆ eligible P v (fullShell P w a) ξ) :
    let V := region P v ξ.j
    ∀ t ≤ d, (disagreements (core L d V).sites (H t) : ℝ) ≤ cap L V →
      Common (core L d V) (H t) False := by
  obtain ⟨hj,hmax,_⟩ := record_facts (by omega) (by omega) hv hξ
  obtain ⟨_,_,_,_,_,_,hl,hr',hz⟩ := facing_middle P hd hℓ hK hv hw hs hne hj hmax ha
  have hmin := core_minimum P hd hℓ hK hN hv hj hmax
  intro V t ht hu
  obtain ⟨c,hc⟩ := exists_common (B := core L d V) (S := H t) fun b => by
    exact_mod_cast (hu.trans_lt hmin.1).trans_le (hmin.2 b)
  by_cases hone : c
  · have hc₁ : Common (core L d V) (H t) True := by simpa only [iff_true_intro hone] using hc
    have hV := region_sub_grid P (by omega) (by omega) hv ξ.j
    have hr : ∀ p ∈ H t, ∃ q ∈ grid L, q ∉ fullShell P w a ∧ Reach (fun _ => d/2+1) p q := by
      intro p hp
      obtain ⟨q,hq,hr⟩ := history_displacement hh hσ hV (Nat.zero_le t) ht hp
      exact ⟨q,hV (eligible_sub _ _ _ _ (h₀ hq)),(mem_filter.mp (h₀ hq)).2.1,hr⟩
    have h := neighbor_lower P hd hℓ hK hN hv hj hmax hl hr' (hz _ hr) hc₁
    exact (not_lt.mpr hu (h.1.trans_le h.2)).elim
  · simpa only [iff_false_intro hone] using hc

end

end Paper.DepthGeometry.MissGrid
