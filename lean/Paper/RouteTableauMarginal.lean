import Paper.RouteTableauSigns
import Mathlib.FieldTheory.Finiteness

/-!
# Measured Z support after deleting arbitrary sites

For a fixed trajectory, a retained record is possible exactly when it
satisfies every signed dependency among the retained X rows. Its mass
is then the reciprocal of two to the row rank. The projection keeps all
generators, including those coming from discarded wires and resets.
-/

set_option autoImplicit false

namespace Paper.RouteTableau

open Finset FinalLayer Paper.Sampler Paper.Empirical.Binary Paper.Empirical.Suffix
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {p : (V → Bool) → ℝ}

theorem record_lift (hp : ∀ y, 0 ≤ p y) {A : Finset V} {x : V → Bool}
    (h : 0 < marginalOn p A x) : ∃ y, agreeOn A x y ∧ 0 < p y := by
  obtain ⟨y,hy,hn⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ y ∈ univ.filter (agreeOn A x), p y) ≠ 0 from h.ne')
  exact ⟨y,(mem_filter.mp hy).2,lt_of_le_of_ne (hp _) hn.symm⟩

private theorem full_iff (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) (x : V → Bool) :
    0 < p x ↔ ∀ S, walsh p S ≠ 0 → character x S = walsh p S := by
  refine ⟨fun hx S hs => parity_fixed hp sp hx (hd S hs),fun h => ?_⟩
  obtain ⟨y,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (sp.trans_ne one_ne_zero)
  have hy := lt_of_le_of_ne (hp y) hn.symm
  apply (affine_support hp sp hd hy x).1.mpr
  intro S hs
  rw [difference_sign,parity_fixed hp sp hy (hd S hs),h S hs,← sq,hd S hs]

private theorem full_mass (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) {x : V → Bool} (hx : 0 < p x) :
    p x = (1 / 2 : ℝ) ^ Module.finrank F (directions p) := by
  classical
  have inv (s : directions p) : difference x (toggle s.val x) = s.val := by
    funext i
    rcases binary (s.val i) with h | h <;> cases h' : x i <;>
      simp [Paper.Empirical.Binary.toggle,difference,h,h']
  have he : (∑ _ : directions p, p x) = ∑ y ∈ univ.filter (fun y => 0 < p y), p y := by
    refine sum_bij (fun s _ => toggle s.val x) ?_ ?_ ?_ ?_
    · intro s _
      exact mem_filter.mpr ⟨mem_univ _,by rwa [toggle_invariant s.property]⟩
    · intro s _ t _ h
      exact Subtype.ext ((inv s).symm.trans ((congrArg (difference x) h).trans (inv t)))
    · intro y hy
      have hy' := (mem_filter.mp hy).2
      exact ⟨⟨_,difference_mem hp sp hd hx hy'⟩,mem_univ _,toggle_difference x y⟩
    · intro s _
      exact (toggle_invariant s.property x).symm
  rw [sum_filter_of_ne (fun y _ hn => lt_of_le_of_ne (hp _) hn.symm),sp,sum_const,
    card_univ,Module.card_eq_pow_finrank (K := F),nsmul_eq_mul] at he
  rw [show Fintype.card F = 2 from ZMod.card 2,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at he
  rw [div_pow,one_pow,eq_div_iff (by positivity)]
  exact he

private def inclusion (A : Finset V) : ↥A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

private theorem lift_record (p : (V → Bool) → ℝ) (A : Finset V) (x : V → Bool) :
    observed (inclusion A) p (Sampler.restrict A x) = marginalOn p A x := by
  unfold observed marginalOn
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter,mem_univ,true_and,funext_iff,Function.comp_apply,Sampler.restrict,
    inclusion,Function.Embedding.coeFn_mk,agreeOn]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩

/-- The test includes precisely the fixed parities supported inside the
record. No values outside the record are inspected. -/
theorem positive_iff (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) (A : Finset V) (x : V → Bool) :
    0 < marginalOn p A x ↔
      ∀ S ⊆ A, walsh p S ≠ 0 → character x S = walsh p S := by
  constructor
  · intro hx S hS hs
    obtain ⟨y,hy,hp'⟩ := record_lift hp hx
    rw [← parity_fixed hp sp hp' (hd S hs)]
    exact prod_congr rfl fun i hi => congrArg signBit (hy i (hS hi)).symm
  · intro h
    rw [← lift_record,full_iff (observed_nonneg _ hp) (observed_sum _ sp)
      (observed_spectrum _ hd)]
    intro S hs
    rw [observed_walsh] at hs ⊢
    have hS : S.map (inclusion A) ⊆ A := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    rw [← h _ hS hs,character,character,prod_map]
    rfl

theorem projection_mass (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) {A : Finset V} {x : V → Bool} (hx : 0 < marginalOn p A x) :
    marginalOn p A x = (1 / 2 : ℝ) ^ observedRank (directions p) A := by
  have he : directions (observed (inclusion A) p) =
      LinearMap.range (project (directions p) A) := by
    ext s
    rw [observed_direction _ hp sp hd]
    exact ⟨fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩,fun ⟨t,h⟩ => ⟨t.val,t.property,h⟩⟩
  rw [← lift_record] at hx ⊢
  rw [full_mass (observed_nonneg _ hp) (observed_sum _ sp) (observed_spectrum _ hd) hx, he]
  rfl

/-- The X rows sum to zero exactly for deterministic Z parities. -/
theorem row_test (gs : List (Pulse V)) (S : Finset V) :
    walsh (run gs).law S ≠ 0 ↔ (∑ i ∈ S, coordRow (table gs) i) = 0 := by
  rw [run_walsh]
  simp only [direction_parity,funext_iff,Finset.sum_apply,coordRow,Pi.zero_apply]

/-- The complete affine checks for a partial record. -/
def accepts (gs : List (Pulse V)) (A : Finset V) (x : V → Bool) : Prop :=
  ∀ S ⊆ A, (∑ i ∈ S, coordRow (table gs) i) = 0 →
    character x S = value (query (gs.map encode) S)

theorem accepts_iff (gs : List (Pulse V)) (A : Finset V) (x : V → Bool) :
    accepts gs A x ↔ 0 < marginalOn (run gs).law A x := by
  rw [positive_iff (run gs).law_nonneg (run gs).law_sum (run_spectrum gs)]
  simp only [accepts,row_test,query_walsh]

open Classical in
/-- This is the probability of the retained record itself, with all other
sites summed out. A violation forces exactly zero mass. -/
theorem marginal (gs : List (Pulse V)) (T : Finset V) (z : ↥T → Bool) :
    marginalDist (run gs).law T z =
      if accepts gs T (pad T z) then
        (1 / 2 : ℝ) ^ Module.finrank F (rowSpan (table gs) T)
      else 0 := by
  rw [marginalDist]
  split
  · rename_i h
    rw [projection_mass (run gs).law_nonneg (run gs).law_sum (run_spectrum gs)
      ((accepts_iff gs T _).mp h),run_directions,observed_rows]
  · rename_i h
    rw [accepts_iff] at h
    exact le_antisymm (le_of_not_gt h) (marginalOn_nonneg (run gs).law_nonneg _ _)

end
end Paper.RouteTableau
