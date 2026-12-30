import Paper.TensorChainWork
import Paper.TensorCostPath

/-! Bit lengths of all vector entries, intermediate products, and partial sums
in the materialized column sweep. The dimension can be exponentially large in
the strip height. Only its base-two logarithm enters the width bound. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.TensorChain Paper.Contraction

variable {D L q W : ℕ}

theorem mag_sum_bound {ι : Type} (I : Finset ι) (f : ι → GaussianInt) (B : ℕ)
    (h : ∀ x, mag (f x) ≤ B) : mag (∑ x ∈ I, f x) ≤ I.card * B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_not_mem ha, Nat.succ_mul, Nat.add_comm]
    exact (mag_add _ _).trans (Nat.add_le_add (h a) ih)

/-- Any subset covers a partial sum even if the iteration order changes. -/
structure DotFits (a b : Fin D → GaussianInt) (W : ℕ) : Prop where
  left : ∀ i, mag (a i) ≤ 2^W
  right : ∀ i, mag (b i) ≤ 2^W
  products : ∀ i, mag (a i * b i) ≤ 2^W
  partials : ∀ I : Finset (Fin D), mag (∑ i ∈ I, a i * b i) ≤ 2^W

theorem dot_sizes {X Y : ℕ} {a b : Fin D → GaussianInt} (hd : D ≤ 2^q)
    (ha : ∀ i, mag (a i) ≤ 2^X) (hb : ∀ i, mag (b i) ≤ 2^Y)
    (hw : X+1+Y+q ≤ W) : DotFits a b W := by
  have hp (i) : mag (a i * b i) ≤ 2^(X+1+Y) := by
    apply (mag_mul _ _).trans
    rw [pow_add, pow_succ']
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (ha _)) (hb _)
  refine ⟨fun i => (ha i).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun i => (hb i).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun i => (hp i).trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro I
  have hi : I.card ≤ 2^q := by
    apply le_trans (card_le_univ I)
    rwa [Fintype.card_fin]
  apply (mag_sum_bound I (fun i => a i * b i) _ hp).trans
  apply (Nat.mul_le_mul_right _ hi).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

abbrev CostMatrix (D : ℕ) := ℕ → Fin D → Fin D → GaussianInt × ℕ

def entryAt (M : CostMatrix D) (j : ℕ) (a : Fin D) : GaussianInt :=
  (chargedForward M j).1[a.val]

def rightBoundary (k : Fin D) : GaussianInt := if k.val = 0 then 1 else 0

theorem entryAt_succ (M : CostMatrix D) (j : ℕ) (b : Fin D) :
    entryAt M (j+1) b = ∑ a, entryAt M j a * plain M j a b := by
  simp only [entryAt, chargedForward, Vector.getElem_ofFn, chargedDot_spec, dot_spec, plain]

theorem transfer_end (M : CostMatrix D) (n : ℕ) :
    (chargedTransfer M n).1 = ∑ a, entryAt M n a * rightBoundary a := by
  simp only [chargedTransfer, dot_spec, entryAt, rightBoundary]

def prefixBits (q : ℕ) (K : ℕ → ℕ) (n : ℕ) : ℕ :=
  n*(q+1) + ∑ j ∈ range n, K j

theorem prefixBits_succ (q : ℕ) (K : ℕ → ℕ) (n : ℕ) :
    prefixBits q K (n+1) = prefixBits q K n + 1 + K n + q := by
  rw [prefixBits, prefixBits, sum_range_succ, Nat.succ_mul]
  omega

theorem prefixBits_mono (q : ℕ) (K : ℕ → ℕ) : Monotone (prefixBits q K) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixBits_succ]
  omega

theorem forward_mag {K : ℕ → ℕ} {M : CostMatrix D} (hd : D ≤ 2^q)
    (hm : ∀ j < L, ∀ a b, mag (plain M j a b) ≤ 2^K j) (n : ℕ) (hn : n ≤ L) (b : Fin D) :
    mag (entryAt M n b) ≤ 2^prefixBits q K n := by
  induction n generalizing b with
  | zero => simp [entryAt, chargedForward, prefixBits]
  | succ n ih =>
    rw [entryAt_succ, prefixBits_succ]
    exact (dot_sizes hd (ih (by omega)) (fun a => hm n hn a b) le_rfl).partials univ

structure TransferFits (M : CostMatrix D) (L W : ℕ) : Prop where
  vectors : ∀ j ≤ L, ∀ a, mag (entryAt M j a) ≤ 2^W
  rows : ∀ j < L, ∀ b, DotFits (entryAt M j) (fun a => plain M j a b) W
  terminal : DotFits (entryAt M L) rightBoundary W
  result : mag (chargedTransfer M L).1 ≤ 2^W

theorem transfer_sizes {K : ℕ → ℕ} {M : CostMatrix D} (hd : D ≤ 2^q)
    (hm : ∀ j < L, ∀ a b, mag (plain M j a b) ≤ 2^K j)
    (hw : prefixBits q K L + q + 1 ≤ W) : TransferFits M L W := by
  have hbound (a : Fin D) : mag (rightBoundary a) ≤ 2^0 := by
    unfold rightBoundary
    split <;> simp
  have hterm : DotFits (entryAt M L) rightBoundary W :=
    dot_sizes hd (forward_mag hd hm L le_rfl) hbound (by omega)
  refine ⟨?_, ?_, hterm, ?_⟩
  · intro j hj a
    have h := prefixBits_mono q K hj
    exact (forward_mag hd hm j hj a).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro j hj b
    have h := prefixBits_mono q K (show j+1 ≤ L from hj)
    rw [prefixBits_succ] at h
    exact dot_sizes hd (forward_mag hd hm j hj.le) (fun a => hm j hj a b) (by omega)
  · rw [transfer_end]
    exact hterm.partials univ

end Paper.TensorCost
