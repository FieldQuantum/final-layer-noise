import Paper.ReviewBandchainAffine
import Paper.ReviewBandchainKernel

/-!
# Ordered reveals and the two normalization conventions (SM S3)

A list fixes the reveal order independently of the input law and outcome.
The bounds allow repetitions, with the order of a finite set obtained
by choosing any list with that underlying set.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Sampler Paper.CycleCircuit.Reveal
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}

def before (B : Finset V) (s : List V) (k : ℕ) := B ∪ (s.take k).toFinset

omit [Fintype V] in
theorem before_succ (B : Finset V) (s : List V) (k : Fin s.length) :
    before B s (k.val+1) = insert (s.get k) (before B s k.val) := by
  unfold before
  rw [List.take_succ_eq_append_getElem k.isLt,List.toFinset_append]
  ext i
  simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_singleton]
  tauto

theorem signed_reveals (p : (V → Bool) → ℝ) (B : Finset V) (s : List V)
    (i : V) (x : V → Bool) :
    condSpinOn p (B ∪ s.toFinset) i x - condSpinOn p B i x =
      ∑ k : Fin s.length, (condSpinOn p (insert (s.get k) (before B s k)) i x -
        condSpinOn p (before B s k) i x) := by
  let μ := fun k => condSpinOn p (before B s k) i x
  have ht := sum_range_sub μ s.length
  rw [← Fin.sum_univ_eq_sum_range] at ht
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · simp [μ,before]
  · exact sum_congr rfl fun k _ => by dsimp only [μ]; rw [before_succ]

theorem sequence_spin (hp : ∀ y, 0 ≤ p y) (B : Finset V) (s : List V) (i : V) :
    (∑ x, p x * |condSpinOn p (B ∪ s.toFinset) i x - condSpinOn p B i x|) / 2 ≤
      (∑ k : Fin s.length, averageCov p (before B s k) i (s.get k)) / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := reveal_sequence (revelation_history hp B i s)
  dsimp only at h
  rw [List.take_length,List.take_zero,List.toFinset_nil,union_empty,
    ← Fin.sum_univ_eq_sum_range] at h
  refine h.trans_eq (sum_congr rfl fun k _ => ?_)
  simp only [dif_pos k.isLt,averageCov,before]

theorem average_bit (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) :
    averageCov p F i j / 2 = 2 * ∑ x, p x * |bitCovariance p F i j x| := by
  rw [averageCov,sum_div,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [covariance_bit,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  ring

theorem sequence_bit (hp : ∀ y, 0 ≤ p y) (B : Finset V) (s : List V) (i : V) :
    (∑ x, p x * |condBitOn p (B ∪ s.toFinset) i x true - condBitOn p B i x true|) ≤
      2 * ∑ k : Fin s.length, ∑ x, p x * |bitCovariance p (before B s k) i (s.get k) x| := by
  rw [← spin_shift]
  refine (sequence_spin hp B s i).trans_eq ?_
  rw [sum_div,mul_sum]
  exact sum_congr rfl fun k _ => average_bit _ _ _ _

end
end Paper.ReviewBandchain
