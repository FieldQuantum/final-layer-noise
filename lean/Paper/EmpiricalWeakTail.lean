import Paper.EmpiricalWeak

/-!
# SM S9. Exact mask masses and the weak-readout tail

The fixed-mask weights reduce to the binomial counts for a spatially
constant discard probability. At a discard rate of two in ten thousand
and at most twenty-five qubits, the total mass of masks deleting two or
more sites is below twelve parts per million.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration

open Finset FinalLayer Paper.Sampler Paper.ObservableMean Paper.Empirical.Patch
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X]

theorem constant_weight (δ : ℝ) (S : Finset X) :
    weight (fun _ => δ) S = δ^S.card * (1-δ)^(Fintype.card X-S.card) := by
  rw [weight,prod_const,prod_const,card_sdiff (subset_univ _),card_univ]

theorem mask_mass (δ : ℝ) (k : ℕ) :
    (∑ S ∈ (univ : Finset X).powersetCard k, weight (fun _ => δ) S) =
      (Fintype.card X).choose k * (δ^k * (1-δ)^(Fintype.card X-k)) := by
  simp_rw [constant_weight]
  rw [sum_powersetCard k _ (fun j => δ^j*(1-δ)^(Fintype.card X-j)),
    card_univ,nsmul_eq_mul]

def small (X : Type) [DecidableEq X] [Fintype X] (K : ℕ) : Finset (Finset X) :=
  univ.filter fun S => S.card ≤ K

theorem small_mass (δ : ℝ) (K : ℕ) :
    (∑ S ∈ small X K, weight (fun _ => δ) S) =
      ∑ k ∈ range (K+1), (Fintype.card X).choose k *
        (δ^k * (1-δ)^(Fintype.card X-k)) := by
  have hm : ∀ S ∈ small X K, S.card ∈ range (K+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  refine sum_congr rfl fun k hk => ?_
  have h : (small X K).filter (fun S => S.card = k) = univ.powersetCard k := by
    ext S
    simp only [small,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact and_iff_right_of_imp fun he => he.symm ▸ Nat.le_of_lt_succ (mem_range.mp hk)
  rw [h, mask_mass]

def many (δ : ℝ) (n : ℕ) : ℝ :=
  1 - ((1-δ)^n + n*(δ * (1-δ)^(n-1)))

theorem two_mass (δ : ℝ) :
    1 - (∑ S ∈ small X 1, weight (fun _ => δ) S) = many δ (Fintype.card X) := by
  rw [small_mass]
  simp [many,sum_range_succ]

theorem many_mono {δ : ℝ} (hδ : δ ≤ 1) : Monotone (many δ) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp [many]
  | succ n =>
    have h := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ n+1) (sq_nonneg δ))
      (pow_nonneg (sub_nonneg.mpr hδ) n)
    simp only [many,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith

theorem weak_mass (h : Fintype.card X ≤ 25) :
    1 - (∑ S ∈ small X 1, weight (fun _ => 2/10000) S) < 12/1000000 := by
  rw [two_mass]
  refine lt_of_le_of_lt (many_mono (δ := 2/10000) (by norm_num) h) ?_
  norm_num [many]

end
end Paper.Empirical.Calibration
