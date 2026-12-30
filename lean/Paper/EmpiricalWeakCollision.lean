import Paper.EmpiricalPatchKernel

/-!
# SM S9. Collision bounds for retained strings and window proposals

Marginalization does not increase the squared two-norm multiplied by
the binary alphabet size. For each middle string the one-row truncation
has the correct prefix marginal, including at zero middle mass. Its
collision probability costs at most the number of possible last rows.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration.Collision

open Finset Paper.Sampler Paper.ObservableMean
open Paper.Empirical.Patch Paper.Empirical.Patch.Split
open Paper.Circuit (Site)
noncomputable section

theorem sq_sum {I : Type} [Fintype I] (f : I → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f

variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}

omit [Fintype X] in
theorem bits_count (T : Finset X) : (Fintype.card (Bits T) : ℝ) = 2^T.card := by
  simp [Bits,Fintype.card_fun]

theorem retained (P : (X → Bool) → ℝ) (T : Finset X) :
    (2:ℝ)^T.card * (∑ z, marginalDist P T z ^ 2) ≤
      2^Fintype.card X * ∑ x, P x ^ 2 := by
  have hb : (Fintype.card (Bits Tᶜ) : ℝ) = 2^(Tᶜ.card) := bits_count _
  have ht : T.card + Tᶜ.card = Fintype.card X := card_add_card_compl _
  calc
    _ ≤ (2:ℝ)^T.card * ∑ z : Bits T,
          (2:ℝ)^(Tᶜ.card) * ∑ u : Bits Tᶜ, P (join T z u)^2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        rw [marginal_completions,← hb]
        exact sq_sum _
    _ = _ := by
        rw [← mul_sum,← mul_assoc,← pow_add,ht,← Equiv.sum_comp (joinEquiv T),
          Fintype.sum_prod_type]
        rfl

section Matrix
variable {A C : Type} [Fintype A] [Fintype C] {m : C → A → ℝ}

theorem cell_bounds (hm : ∀ j i, 0 ≤ m j i) (j : C) (i : A) :
    0 ≤ cell m j i ∧ cell m j i ≤ col m i := by
  have hc : 0 ≤ col m i := sum_nonneg fun k _ => hm k i
  have hr (k : C) : 0 ≤ row m k := sum_nonneg fun a _ => hm k a
  have hle : row m j ≤ mass m :=
    single_le_sum (f := row m) (fun k _ => hr k) (mem_univ j)
  unfold cell
  split_ifs with h
  · exact ⟨mul_nonneg hc (div_nonneg (hr j) h.le),
      mul_le_of_le_one_right hc ((div_le_one h).mpr hle)⟩
  · have hz : row m j = 0 := le_antisymm (hle.trans (le_of_not_gt h)) (hr j)
    simp [hz,hc]

theorem cell_sum (hm : ∀ j i, 0 ≤ m j i) (i : A) :
    ∑ j, cell m j i = col m i := by
  simp only [cell,← mul_sum,← sum_div]
  change col m i * (mass m / _) = _
  split_ifs with h
  · rw [div_self h.ne',mul_one]
  · have hc (a : A) : 0 ≤ col m a := sum_nonneg fun k _ => hm k a
    have he : (∑ a, col m a) = mass m := by unfold col mass row; rw [sum_comm]
    have hle : col m i ≤ mass m := (single_le_sum (f := col m)
      (fun a _ => hc a) (mem_univ i)).trans_eq he
    rw [le_antisymm (hle.trans (le_of_not_gt h)) (hc i),zero_mul]

theorem cell_sq (hm : ∀ j i, 0 ≤ m j i) (i : A) :
    ∑ j, cell m j i ^ 2 ≤ col m i ^ 2 := by
  calc
    _ ≤ ∑ j, cell m j i * col m i :=
      sum_le_sum fun j _ => by rw [sq]; exact
        mul_le_mul_of_nonneg_left (cell_bounds hm j i).2 (cell_bounds hm j i).1
    _ = _ := by rw [← sum_mul,cell_sum hm,sq]

theorem matrix_bound (hm : ∀ j i, 0 ≤ m j i) :
    (∑ j, ∑ i, cell m j i ^ 2) ≤
      (Fintype.card C : ℝ) * ∑ j, ∑ i, m j i ^ 2 := by
  rw [sum_comm,sum_comm (f := fun j i => m j i ^ 2),mul_sum]
  exact sum_le_sum fun i _ => (cell_sq hm i).trans (sq_sum fun j => m j i)
end Matrix

theorem block_sq {F G T : Finset X} {P : (X → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ P x) (h : F ∪ G = T) :
    (∑ z : Bits T, blockLaw P F G (pad T z)^2) ≤
      (2:ℝ)^(G \ F).card * ∑ z, marginalDist P T z ^ 2 := by
  have hb : (Fintype.card (Bits (G \ F)) : ℝ) = 2^(G \ F).card := bits_count _
  rw [← Equiv.sum_comp (layout h),← Equiv.sum_comp (layout h)
    (fun z => marginalDist P T z ^ 2)]
  simp only [Fintype.sum_prod_type,block_cell]
  rw [← hb,mul_sum]
  exact sum_le_sum fun b _ => matrix_bound (m := table P h b)
    (fun _ _ => marginalOn_nonneg hp _ _)

end
end Paper.Empirical.Calibration.Collision
