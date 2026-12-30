import Paper.DepthGeometryZero
import Paper.DepthGeometryCycle

/-!
# Disagreements forced by one shell on an aligned slice
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


/-- The wall normal and the tangential matching that pairs the chosen end
are fixed before selecting a slice. -/
structure Wall where
  normal : Bool
  parity : ℕ
  small : parity < 2

/-- A pair along the normal, a pair in the transverse direction, or a
single witness requires respectively four, five or three changes. -/
def Wall.demand (w : Wall) (m : Fin 4) : ℕ :=
  if fixedAxis m = w.normal then if m.val % 2 = w.parity then 5 else 3 else 4

theorem Wall.demand_le (w : Wall) (m : Fin 4) : w.demand m ≤ 5 := by
  unfold demand
  split_ifs <;> omega

theorem Wall.demand_cycle (w : Wall) (π : Equiv.Perm (Fin 4)) :
    (∑ i : Fin 4, w.demand (π i)) = 16 := by
  rw [Equiv.sum_comp π w.demand]
  obtain ⟨b,g,hg⟩ := w
  have hh : g = 0 ∨ g = 1 := by omega
  rcases hh with rfl | rfl <;> cases b <;> rw [Fin.sum_univ_four] <;> rfl

/-- Room on both sides of the witness along the normal. -/
def Buffer (R : Box) (b : Bool) (p : Point) (k : ℕ) : Prop :=
  R.lo b + k ≤ coord b p ∧ coord b p + k ≤ R.hi b

/-- Slice data in a clipped square. The partner condition covers exactly
the two normal matchings and one tangential matching. -/
structure HitSquare (R : Box) (S : Finset Point) (w : Wall) (m : Fin 4) : Prop where
  wide : ∀ b, 100 ≤ (R.axis b).card
  hit : ∃ p ∈ R.sites, p ∈ S ∧ Buffer R w.normal p 5 ∧
    (3 < w.demand m → ∃ q ∈ R.sites, q ∈ S ∧ Buffer R w.normal q 5 ∧
      coord (!(fixedAxis m)) p ≠ coord (!(fixedAxis m)) q)

variable {R B : Box} {S : Finset Point} {w : Wall} {m : Fin 4} {n : Bool}

theorem Common.normal_cost (hc : Common R S False)
    (hu : disagreements R.sites S < 5) {p : Point} (hp : p ∈ R.sites)
    (hb : p ∈ S) (hbuf : Buffer R n p 5) :
    2 ≤ (lineCuts R.sites S (!n) (coord (!n) p)).card := by
  exact hc.two_of_buffer hu hp (fun he => he.mp hb) (!n)
    (by simpa using hbuf.1) (by simpa using hbuf.2)

theorem Common.tangent_cost (hc : Common R S False)
    {p : Point} (hp : p ∈ R.sites) (hb : p ∈ S) (n : Bool) :
    1 ≤ (lineCuts R.sites S n (coord n p)).card :=
  card_pos.mpr (lineCuts_nonempty.mpr (hc.mixed_of_opposite hp (fun he => he.mp hb) n))


/-- A deficient square must have common label one. The paired witnesses
need not be at the same position on different slices. -/
theorem HitSquare.local_one (h : HitSquare R S w m)
    (hdef : disagreements R.sites S < w.demand m) : Common R S True := by
  have hu := hdef.trans_le (w.demand_le m)
  obtain ⟨c,hc⟩ := exists_common (B := R) (S := S) fun b => by
    have := h.wide b
    omega
  by_cases htrue : c
  · simpa only [iff_true_intro htrue] using hc
  have hz : Common R S False := by simpa only [iff_false_intro htrue] using hc
  obtain ⟨p,hp,hb,bp,hpair⟩ := h.hit
  have hn := hz.normal_cost hu hp hb bp
  have hn' := hn.trans (lineCuts_le _ _ _ _)
  have ht := hz.tangent_cost hp hb w.normal
  have ht' := ht.trans (lineCuts_le _ _ _ _)
  have hsum := cuts_sum R.sites S w.normal
  obtain ⟨q,hq,hbq,bq,hne⟩ := hpair (by omega)
  exfalso
  by_cases hdir : fixedAxis m = w.normal
  · rw [hdir] at hne
    have := (Nat.add_le_add hn (hz.normal_cost hu hq hbq bq)).trans (two_lines_le hne)
    omega
  · have hnot : (!(fixedAxis m)) = w.normal := (Bool.eq_not_of_ne (Ne.symm hdir)).symm
    rw [hnot] at hne
    have := (Nat.add_le_add ht (hz.tangent_cost hq hbq w.normal)).trans (two_lines_le hne)
    rw [Wall.demand, if_neg hdir] at hdef
    omega


end

end Paper.DepthGeometry
