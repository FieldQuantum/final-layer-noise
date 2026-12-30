import Paper.ReviewBandchainHybrid
import Paper.GroupChainSweep
import Paper.CycleCircuitDeterminant

/-!
# Prefix laws and conversion of the two errors to bits (SM S2)

The sequence theorem permits a different finite prefix space at each time.
The new record contains the old prefix, so conditioning on the old prefix
makes the transition cost exactly the distance on the new outcomes.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Circuit Paper.Sampler
open Paper.GroupOrder Paper.GroupChain
noncomputable section

/-- Keeping the old prefix as part of the new state preserves the cost of
changing a transition at that prefix. -/
theorem tv_prefix {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (x : X) (p q : Y → ℝ) :
    tv (fun z : X × Y => if z.1 = x then p z.2 else 0)
       (fun z : X × Y => if z.1 = x then q z.2 else 0) = tv p q := by
  rw [tv,tv,Fintype.sum_prod_type]
  congr 1
  exact (sum_eq_single x (fun u _ h => by simp [h]) (by simp)).trans (by simp)

/-- The sequence comparison. Kernels return the whole extended prefix,
which also allows prefix-dependent outcome spaces encoded in a fixed
finite space at each time. -/
theorem sequence_tv {X : ℕ → Type*} [∀ k, Fintype (X k)]
    (P Q : ∀ k, X k → ℝ) (K K' : ∀ k, X k → X (k+1) → ℝ)
    (he : P 0 = Q 0) (hp : ∀ k x, 0 ≤ P k x)
    (hs : ∀ k, Stochastic (K' k))
    (hP : ∀ k, P (k+1) = push (P k) (K k))
    (hQ : ∀ k, Q (k+1) = push (Q k) (K' k)) (n : ℕ) :
    tv (P n) (Q n) ≤ ∑ k ∈ range n, ∑ z, P k z * tv (K k z) (K' k z) := by
  induction n with
  | zero => simp [he,tv]
  | succ n ih =>
    rw [sum_range_succ,hP,hQ]
    exact (tv_step (hp n) _ (K n) (hs n)).trans (add_le_add_right ih _)

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}

/-- Forgetting coordinates cannot decrease a record's probability. -/
theorem marginal_antitone (hp : ∀ x, 0 ≤ p x) {A B : Finset V} (h : A ⊆ B)
    (x : V → Bool) : marginalOn p B x ≤ marginalOn p A x := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => hp y)
  exact fun y hy => mem_filter.mpr ⟨mem_univ _,fun z hz => (mem_filter.mp hy).2 z (h hz)⟩

theorem spin_one (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (x : V → Bool) :
    condSpinOn p A i x = 1 - 2 * condBitOn p A i x true := by
  simp only [condSpinOn,condBitOn,bit,ite_true]
  ring

theorem spin_shift (p : (V → Bool) → ℝ) (A B : Finset V) (i : V) :
    (∑ x, p x * |condSpinOn p A i x - condSpinOn p B i x|) / 2 =
    ∑ x, p x * |condBitOn p A i x true - condBitOn p B i x true| := by
  rw [sum_div]
  exact sum_congr rfl fun x _ => by rw [CycleCircuit.Reveal.spin_bit]; ring

variable {L N D : ℕ} {pL : (Site L → Bool) → ℝ}

theorem deltaSite_bit (pL : (Site L → Bool) → ℝ) (T : Finset (Site L))
    (w : ℕ) (i : Site L) :
    deltaSite pL T w i / 2 = if i ∈ T then
    ∑ x, pL x * |condBitOn pL (T ∩ pastOf i) i x true -
      condBitOn pL (retainedWindow T w i) i x true| else 0 := by
  unfold deltaSite
  split
  · exact spin_shift _ _ _ _
  · exact zero_div _

theorem oldRegion_eq (P : Partition L N D) (S : Finset (Site L)) (w k : ℕ) :
    history (univ \ S) P k \ fixedWindow (univ \ S) P w k = oldRegion P w k \ S := by
  ext x
  simp only [history,fixedWindow,oldRegion,mem_sdiff,mem_filter,
    mem_univ,true_and,← row_lt_start_iff P]
  by_cases hx : x ∈ S <;> simp [hx]
  omega

/-- A single block is an admissible grouping even below the first full
coarse width. -/
def single (hL : 0 < L) : Partition L 1 L where
  cut _ i := if i = 0 then 0 else L
  loc _ _ := 0
  positive := hL
  start _ := rfl
  finish _ := rfl
  width _ i hi := by
    have : i = 0 := by omega
    subst i
    simpa using hL
  locate _ _ hi := ⟨Nat.zero_lt_one,Nat.zero_le _,hi⟩

theorem single_block (hL : 0 < L) (x : Site L) :
    blockOf (single hL) x = (0,0) := rfl

theorem blockShift_bit (P : Partition L N D) (hp : ∀ x, 0 ≤ pL x)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    blockShift pL T P w i / 2 = ∑ x, pL x *
      |condBitOn pL (blockWindow T P w i ∪ (T ∩ oldRegion P w (blockOf P i).1)) i x true -
       condBitOn pL (blockWindow T P w i) i x true| := by
  rw [blockShift, residualNorm_eq_prediction_diff hp
    ((blockWindow_disjoint_old P T w i).mono_right inter_subset_right)]
  exact spin_shift _ _ _ _

theorem rowShift_bit (P : Partition L N D) (hp : ∀ x, 0 ≤ pL x)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    rowShift pL T P w i / 2 = ∑ x, pL x *
      |condBitOn pL (extendedWindow T P w i) i x true -
       condBitOn pL (retainedWindow T w i) i x true| := by
  rw [rowShift_eq P hp]
  exact spin_shift pL (extendedWindow T P w i) (retainedWindow T w i) i

/-- The S6c comparison with a zero summand at every lost site. -/
theorem site_sum (P : Partition L N D) (hp : ∀ x, 0 ≤ pL x) (hs : ∑ x, pL x = 1)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist pL T) (rowSampler pL T w) ≤ (∑ i, if i ∈ T then
      blockShift pL T P w i + rowShift pL T P w i else 0) / 2 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,add_comm,
    le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact rowSampler_tv P hp hs T w

open Paper.BandChain

/-- Pointwise S6b, before summing over the retained window and current
prefix. The indicator fixes both to the specific record of z. -/
theorem prefix_at {n : ℕ} (hp : ∀ x, 0 ≤ p x) {H W D : Finset V}
    (hW : W ⊆ H) (hD : Disjoint H D) (e : Fin n ≃ V) (z : V → Bool) (g : ℝ) :
    records (H ∪ D) (fun x => marginalOn p H x * conditional p e W D x *
      (if agreeOn (W ∪ D) z x then g else 0)) = marginalOn p (W ∪ D) z * g := by
  have h : Reads (W ∪ D) (fun x => if agreeOn (W ∪ D) z x then g else 0) := by
    intro x y ha
    have he : agreeOn (W ∪ D) z x ↔ agreeOn (W ∪ D) z y :=
      ⟨fun h i hi => (ha i hi).trans (h i hi),fun h i hi => (ha i hi).symm.trans (h i hi)⟩
    simp only [he]
  rw [prefix_weight hp hW hD e h,marginalOn,Finset.sum_mul,sum_filter]
  exact sum_congr rfl fun i _ => by simp [mul_ite]

end
end Paper.ReviewBandchain
