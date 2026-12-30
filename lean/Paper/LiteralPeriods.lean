import Paper.RouteMissPhysical
import Paper.DepthGeometryNearest

/-!
# From missed middle lines to the four-layer demand (SM 2998–3034)

Both charges on a slice use the same common-zero statement below the real
cap. A neighboring miss uses the two one-change tests. For a miss at the
center itself, use the two perpendicular middle lines.
-/

set_option autoImplicit false

namespace Paper.LiteralPeriods

open FinalLayer Finset Paper.DepthGeometry Paper.ShellJoint Paper.ShellCut Paper.DepthProof
open scoped Classical

noncomputable section

variable {L N K ℓ d n q : ℕ} {P : Partition L (N*K) ℓ}
  {v : Point} {X Z S : Finset Point} {A : Finset ℕ} {ξ : Record}
  {σ : ℕ → Fin 4}

/-- The actual output restriction suffices, including on the initial slice.
The two alternatives cover the center and every distinct side neighbor. -/
theorem record_common_zero {H : ℕ → Finset Point} (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N) (hσ : Cyclic σ)
    (hv : v ∈ grid N) (hZ : prescribed P v Z) (hξ : ξ ∈ records P d v A Z)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d H)
    (h₀ : H 0 ⊆ eligible P v Z ξ) :
    let V := region P v ξ.j
    ∀ t ≤ d, (disagreements (core L d V).sites (H t) : ℝ) < cap L V →
      Common (core L d V) (H t) False := by
  obtain ⟨w,hw,hs,a,ha,rfl⟩ := hZ
  by_cases he : w = v
  · subst w
    have hl : 0 < ℓ := by omega
    have hk : 0 < K := by omega
    obtain ⟨hj,hu,_⟩ := record_facts hl hk hv hξ
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    have hdj := (show d ≤ ℓ by omega).trans
      (Nat.le_mul_of_pos_left ℓ (by omega : 0 < ξ.j))
    obtain ⟨hsize,hcap,_⟩ := cap_core P hd hℓ hK hN hv hj hu
    intro V t ht hsmall
    let B := core L d V
    have hu' : disagreements B.sites (H t) < ceilingCap L V := Nat.lt_ceil.mpr hsmall
    obtain ⟨c,hc⟩ := exists_common (B := B) (S := H t) fun b => hu'.trans_le (hsize b)
    by_cases hone : c
    · have hc₁ : Common B (H t) True := by simpa only [iff_true_intro hone] using hc
      have hV := region_sub_grid P hl hk hv ξ.j
      have hr : ∀ p ∈ H t, ∃ y ∈ grid L, y ∉ fullShell P v a ∧ Reach (fun _ => d/2+1) p y := by
        intro p hp
        obtain ⟨y,hy,hr⟩ := history_displacement hh hσ hV (Nat.zero_le t) ht hp
        exact ⟨y,hV (eligible_sub _ _ _ _ (h₀ hy)),(mem_filter.mp (h₀ hy)).2.1,hr⟩
      have hz (b : Bool) : ∃ x, ZeroSegment B (H t) b
          (MissGrid.firstSite P v b) (MissGrid.lastSite P v b) x := by
        obtain ⟨i,hi,hlo,hhi,he⟩ := MissGrid.own_cell (by omega) (coord_lt (!b) hv)
          ha₁ (by omega : 2*a < ξ.j) (by omega : 2*a < K)
        exact ⟨_,MissGrid.middle_segment P hk (by omega) hv ha₁ b rfl hi he hr hdj
          (by decide : 0 < 1) (by omega) hlo hhi⟩
      obtain ⟨_,hx⟩ := hz true
      obtain ⟨_,hy⟩ := hz false
      exfalso
      apply two_directions_zero hx hy _ hc₁
      have := MissGrid.span_length P hk hl hv true
      have := MissGrid.span_length P hk hl hv false
      apply lt_of_lt_of_le (hu'.trans_le hcap)
      omega
    · simpa only [iff_false_intro hone] using hc
  · have hz := MissGrid.record_neighbor_zero P hd hℓ hK hN hσ hv hw (hs.resolve_left he)
      he ha hξ hh h₀
    exact fun t ht hu => hz t ht hu.le

/-- The same split at the real cap pays for the occupied cells and for all
assigned hit squares. Only the first charge requires a nonempty boundary. -/
theorem slice_cost {W : ℕ → Wall} {R : ℕ → Box} {m : Fin 4}
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000)
    (hX : allowed P d v A Z ξ X) (hw : Witnesses P v d ξ.j X S)
    (hs : SquareFamily (core L d (region P v ξ.j)) S m A W R)
    (hz : (disagreements (core L d (region P v ξ.j)).sites S : ℝ) < cap L (region P v ξ.j) →
      Common (core L d (region P v ξ.j)) S False) :
    let u := disagreements (core L d (region P v ξ.j)).sites S
    ((ξ.I.card:ℝ) ≠ 0 → 996/1000 * score P v ξ ≤ (u:ℝ)) ∧
      96 * (∑ i ∈ A, (W i).demand m) ≤ 101 * u := by
  intro u
  obtain ⟨_,_,_,hj,he⟩ := hX
  by_cases hu : (u:ℝ) < cap L (region P v ξ.j)
  · have hc := hz hu
    constructor
    · intro hB
      have hI : (record P v X ξ.j).I ≠ ∅ := by
        rw [he]
        intro hn
        exact hB (by rw [hn,card_empty,Nat.cast_zero])
      have hquad := hw.quadratic hd hℓ hK hv hc
      rw [inner_card] at hquad
      have hb := pass_boundary_ratio hd hℓ (by omega) hv hj.2.2.1 hI
      obtain ⟨h₁,h₂⟩ := inverse_cell_chain (by omega : 3 < ℓ) hb hquad
      have hk : ξ.k = (occupied P v X ξ.j).card :=
        (congrArg Record.k he).symm.trans (if_neg hI)
      unfold DepthGeometry.score
      rw [hk]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by norm_num : (0:ℝ) ≤ 996/1000)).trans (h₁.trans h₂)
    · have hdef := hs.few_deficient hc
      have hlocal := hs.local_cost
      have hsplit (i : ℕ) (_ : i ∈ A) :
          (W i).demand m ≤ disagreements (R i).sites S +
            if disagreements (R i).sites S < (W i).demand m then 5 else 0 := by
        have := (W i).demand_le m
        split <;> omega
      have hsum := sum_le_sum hsplit
      rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hsum
      omega
  · have hcap := le_of_not_gt hu
    constructor
    · intro _
      have hscore : score P v ξ ≤ (u:ℝ) := (min_le_right _ _).trans hcap
      linarith only [hscore,Nat.cast_nonneg (α := ℝ) u]
    · have hbig := (cap_strict_hits P hd hℓ hK hN hv hj.1 hj.2.1).trans_le hcap
      have hu' : 5*6000 < u := by exact_mod_cast hbig
      have hh := card_le_card hA
      rw [Nat.card_Icc] at hh
      have hsum := sum_le_sum (s := A) (fun i _ => (W i).demand_le m)
      rw [sum_const,smul_eq_mul] at hsum
      omega

/-- At the input end, a single support supplies the same wall choices for
all four slices. Their exact aggregate demand is sixteen per hit. -/
theorem record_periods (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N) (hσ : Cyclic σ)
    (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z)
    (hξ : ξ ∈ records P d v A Z) (hnq : n+q = d) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    Periods V.sites (core L d V).sites U J (reverseLayers σ L d V ξ.I) d n q
      (allowed P d v A Z ξ) (demand ξ.I.card (score P v ξ) A.card) := by
  dsimp only
  intro H hh h₀ hg
  obtain ⟨X,hX,hw⟩ := record_witnesses hd hℓ hK hσ hv hξ hh hg
  obtain ⟨loc,hl,huse⟩ := record_hits hd hℓ hK hv hA hX
  have hz := record_common_zero hd hℓ hK hN hσ hv hZ hξ hh (h₀.trans sdiff_subset)
  let B := core L d (region P v ξ.j)
  let W := fun i => wallOf P B K (d+2) v (loc i)
  let u := fun i => disagreements B.sites (H (n+i))
  intro t ht hq
  obtain ⟨π,hπ⟩ := preceding_cyclic hσ d n t
  have hslice (i : Fin 4) :
      ((ξ.I.card:ℝ) ≠ 0 → 996/1000 * score P v ξ ≤ (u (t+i.val):ℝ)) ∧
      96 * (∑ k ∈ A, (W k).demand (π i)) ≤ 101 * u (t+i.val) := by
    have hi : n+(t+i.val) ≤ d := by omega
    have hal := record_aligned hd hℓ hK hσ hv hξ hh (n := n) (t := t+i.val) (by omega) hi
    rw [hπ i] at hal
    obtain ⟨_,hs⟩ := hl.squares (by omega) (core_width P hd hℓ hK hv ξ.j)
      hal (huse _ (hw _ hi))
    exact slice_cost hd hℓ hK hN hv hA hX (hw _ hi) hs (hz _ hi)
  apply demand_period (u := u) (t := t)
  · exact fun hB i hi => (hslice ⟨i,hi⟩).1 hB
  · have hsum := sum_le_sum (s := univ) fun i _ => (hslice i).2
    rw [← mul_sum,← mul_sum,sum_comm,
      Fin.sum_univ_eq_sum_range (fun i => u (t+i)) 4] at hsum
    simp only [Wall.demand_cycle,sum_const,smul_eq_mul] at hsum
    have hexact : 1536 * A.card ≤ 101 * ∑ i ∈ range 4, u (t+i) := by omega
    have hreal : 1536 * (A.card:ℝ) ≤ 101 * ∑ i ∈ range 4, (u (t+i):ℝ) := by
      exact_mod_cast hexact
    linarith only [hreal,Nat.cast_nonneg (α := ℝ) A.card]

end

end Paper.LiteralPeriods
