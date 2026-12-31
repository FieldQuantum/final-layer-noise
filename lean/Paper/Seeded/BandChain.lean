import Paper.Seeded.BandGeometry
import Paper.Seeded.FinitePrecision

/-!
# Two comparisons inside each band (arXiv SM, sm:bands)

All weights below come from the input distribution, including when the two
factorizations use different orders. We work with joint probabilities on
sets of bits to avoid conditionalizing a band on a null event. The proof
uses the same padded configurations and bit kernels as Paper.Seeded.Sampler.

* 'chain' removes sites in descending order. The next error is integrated
  against the exact prefix, including for a rounded window rule.
* 'forget' sums over old records on which neither remaining kernel depends.
* 'one_band' applies the first comparison in block order and the second
  in row order. The suffix contraction is an equality on joint laws.
* 'rowSampler_bound' concerns the concrete sequential sampler.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandChain
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.Sampler
noncomputable section

variable {V : Type} [DecidableEq V]

/-- A table reads only the coordinates in A. -/
private def Reads (A : Finset V) (f : (V → Bool) → ℝ) : Prop :=
  ∀ ⦃x y⦄, agreeOn A x y → f x = f y

omit [DecidableEq V] in
private theorem Reads.mono {A B : Finset V} {f : (V → Bool) → ℝ}
    (h : Reads A f) (hs : A ⊆ B) : Reads B f :=
  fun _ _ e => h (fun j hj => e j (hs hj))

/-- Sum over exactly the coordinates in A. Bits outside A are padded by zero. -/
private def total (A : Finset V) (f : (V → Bool) → ℝ) :=
  ∑ z : ↥A → Bool, f (pad A z)

private theorem total_congr {f g : (V → Bool) → ℝ}
    (A : Finset V) (h : ∀ x, f x = g x) : total A f = total A g :=
  sum_congr rfl fun z _ => h (pad A z)

private theorem total_insert {i : V} {A : Finset V} (hi : i ∉ A)
    (f : (V → Bool) → ℝ) :
    total (insert i A) f = total A (fun x => ∑ b, f (Function.update x i b)) := by
  let e : ((↥A → Bool) × Bool) ≃ (↥(insert i A) → Bool) :=
    { toFun := fun z j => Function.update (pad A z.1) i z.2 j.1
      invFun := fun y =>
        (fun j => y ⟨j.1, mem_insert_of_mem j.2⟩, y ⟨i, mem_insert_self i A⟩)
      left_inv := by
        intro z
        refine Prod.ext (funext fun j => ?_) ?_
        · have hji : j.1 ≠ i := fun he => hi (he ▸ j.2)
          simp [Function.update_of_ne hji, pad, j.2]
        · simp
      right_inv := by
        intro y
        funext j
        obtain ⟨j, hj⟩ := j
        by_cases hji : j = i
        · subst j
          simp
        · have ha : j ∈ A := (mem_insert.mp hj).resolve_left hji
          simp [Function.update_of_ne hji, pad, ha] }
  unfold total
  rw [← Equiv.sum_comp e (fun y => f (pad (insert i A) y)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  apply congrArg f
  funext j
  by_cases hj : j ∈ insert i A
  · simp [pad, hj, e]
  · have hj' : j ≠ i := fun h => hj (h ▸ mem_insert_self i A)
    have hA : j ∉ A := fun h => hj (mem_insert_of_mem h)
    simp [pad, hj, Function.update_of_ne hj', hA]

private theorem Reads.update {i : V} {A : Finset V} {f : (V → Bool) → ℝ}
    (hf : Reads A f) (hi : i ∉ A) (x : V → Bool) (b : Bool) :
    f (Function.update x i b) = f x := by
  symm
  exact hf (fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _)

variable [Fintype V]

/-- Reweight an arbitrary prefix statistic by the original full law. -/
private theorem reweight (p : (V → Bool) → ℝ) {A : Finset V}
    {f : (V → Bool) → ℝ} (hf : Reads A f) :
    total A (fun x => marginalOn p A x * f x) = ∑ x, p x * f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Paper.Seeded.Sampler.restrict A) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  have he : ∀ x, Paper.Seeded.Sampler.restrict A x = z ↔ agreeOn A (pad A z) x := by
    intro x
    simp only [agreeOn_pad_iff Subset.rfl, funext_iff, Paper.Seeded.Sampler.restrict]
  dsimp only [marginalOn]
  rw [sum_mul]
  simp_rw [he]
  exact sum_congr rfl fun x hx => congrArg (p x * ·) (hf (mem_filter.mp hx).2)

/-- Summing an old bit out of the history marginal leaves the joint
weight of the smaller history, even if future bits have been appended. -/
private theorem forget_one {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {W A : Finset V} {i : V} (hi : i ∉ W ∪ A)
    {f : (V → Bool) → ℝ} (hf : Reads (W ∪ A) f) :
    total (insert i W ∪ A) (fun x => marginalOn p (insert i W) x * f x) =
    total (W ∪ A) (fun x => marginalOn p W x * f x) := by
  rw [insert_union, total_insert hi]
  apply total_congr
  intro x
  have hn : i ∉ W := fun h => hi (mem_union_left _ h)
  have hm : Reads W (marginalOn p W) := fun _ _ h => marginalOn_congr h
  have hc : ∀ b, marginalOn p (insert i W) (Function.update x i b) =
      marginalOn p W x * condBitOn p W i x b := by
    intro b
    rw [← marginalOn_mul_condBitOn hp, hm.update hn, Function.update_self]
    congr 1
    exact condBitOn_congr (fun j hj => Function.update_of_ne (show j ≠ i from fun h => hn (h ▸ hj)) _ _) b |>.symm
  simp_rw [hc, hf.update hi, ← sum_mul, ← mul_sum, condBitOn_sum, mul_one]

/-- The reweighting P(o,z) ↦ P(z) used in the second comparison. -/
private theorem forget {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {O W A : Finset V} (hd : Disjoint O A) (hs : W ⊆ O)
    {f : (V → Bool) → ℝ} (hf : Reads (W ∪ A) f) :
    total (O ∪ A) (fun x => marginalOn p O x * f x) =
    total (W ∪ A) (fun x => marginalOn p W x * f x) := by
  induction O using Finset.strongInductionOn with
  | _ O ih =>
    by_cases h : O ⊆ W
    · rw [Subset.antisymm h hs]
    obtain ⟨i, hi, hw⟩ := not_subset.mp h
    have hs' : W ⊆ O.erase i := fun j hj =>
      mem_erase.mpr ⟨fun h => hw (h ▸ hj), hs hj⟩
    have hn : i ∉ O.erase i ∪ A := by
      simp [disjoint_left.mp hd hi]
    refine Eq.trans ?_ (ih (O.erase i) (erase_ssubset hi) (hd.mono_left (erase_subset _ _)) hs')
    have h' := forget_one hp hn (hf.mono (union_subset_union hs' Subset.rfl))
    rwa [insert_erase hi] at h'

/-- Twice the total variation of two joint tables on A. -/
private def dist (A : Finset V) (f g : (V → Bool) → ℝ) :=
  total A fun x => |f x - g x|

omit [Fintype V] in
private theorem dist_tri (A : Finset V) (f g h : (V → Bool) → ℝ) :
    dist A f h ≤ dist A f g + dist A g h := by
  unfold dist total
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _


/-- Exact spin discrepancy integrated under the original full law. -/
def gap (p : (V → Bool) → ℝ) (i : V) (A B : Finset V) :=
  ∑ x, p x * |condSpinOn p A i x - condSpinOn p B i x|

/-- The right kernel is allowed to use a rounded prediction. -/
private def change (p : (V → Bool) → ℝ) (i : V) (A : Finset V)
    (q : (V → Bool) → ℝ) :=
  ∑ x, p x * |condSpinOn p A i x - (2 * q x - 1)|

private theorem bit_norm {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (b : Bool) :
    0 ≤ bit u b := by
  cases b <;> simp [bit, hu.1, hu.2]

private theorem bit_step {m q : ℝ} (hm : 0 ≤ m) (hq : 0 ≤ q ∧ q ≤ 1) (r a : ℝ) :
    (∑ b, |m * bit a b - r * bit q b|) ≤
      |m - r| + m * |(2 * a - 1) - (2 * q - 1)| := by
  calc
    _ ≤ ∑ b, (m * |bit a b - bit q b| + |m - r| * bit q b) := by
      apply sum_le_sum
      intro b _
      refine (abs_sub_le _ (m * bit q b) _).trans ?_
      rw [← mul_sub, ← sub_mul, abs_mul, abs_of_nonneg hm,
        abs_mul, abs_of_nonneg (bit_norm hq b)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, show ∑ b, bit q b = 1 by simp [bit]]
      have ht := tv_bit a q
      unfold tv at ht
      rw [show (∑ b, |bit a b - bit q b|) = |(2 * a - 1) - (2 * q - 1)| by linarith]
      ring

private theorem dist_step {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {A : Finset V} {i : V} (hi : i ∉ A)
    {r q : (V → Bool) → ℝ} (hr : Reads A r) (hq : Reads A q)
    (hb : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    dist (insert i A) (marginalOn p (insert i A)) (fun x => r x * bit (q x) (x i)) ≤
    dist A (marginalOn p A) r + change p i A q := by
  have ht : Reads A (fun x => |condSpinOn p A i x - (2 * q x - 1)|) := by
    intro x y e
    dsimp only
    rw [condSpinOn_congr e, hq e]
  have hm : Reads A (marginalOn p A) := fun _ _ h => marginalOn_congr h
  have hc : Reads A (condFalseOn p A i) := fun _ _ h => condFalseOn_congr h
  unfold change dist
  rw [total_insert hi, ← reweight p ht]
  unfold total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  let x := pad A z
  refine le_trans ?_ (bit_step (marginalOn_nonneg hp A x) (hb x) (r x) (condFalseOn p A i x))
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  dsimp only
  rw [← marginalOn_mul_condBitOn hp, hm.update hi, hr.update hi, hq.update hi,
    condBitOn, hc.update hi, Function.update_self]

omit [Fintype V] in
/-- Insert sites in increasing rank. No enumeration of the lattice is required. -/
private theorem ordered {rank : V → ℕ} (hr : Function.Injective rank)
    {P : Finset V → Prop} (h0 : P ∅)
    (hs : ∀ A i, i ∉ A → (∀ j ∈ A, rank j < rank i) → P A → P (insert i A)) (A : Finset V) :
    P A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact h0
    obtain ⟨i, hi, hmax⟩ := exists_max_image A rank hA
    have hlt : ∀ j ∈ A.erase i, rank j < rank i := by
      intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (hmax j hj') (fun e => hne (hr e))
    have := hs (A.erase i) i (not_mem_erase _ _) hlt (ih (A.erase i) (erase_ssubset hi))
    rwa [insert_erase hi] at this

private def hist (O A : Finset V) (rank : V → ℕ) (i : V) :=
  O ∪ A.filter fun j => rank j < rank i

private def factors (q : V → (V → Bool) → ℝ) (A : Finset V) (x : V → Bool) :=
  ∏ i ∈ A, bit (q i x) (x i)

private def Causal (O A : Finset V) (rank : V → ℕ) (q : V → (V → Bool) → ℝ) : Prop :=
  ∀ i ∈ A, Reads (hist O A rank i) (q i)

private def Bounded (q : V → (V → Bool) → ℝ) : Prop :=
  ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1

omit [Fintype V] in
private theorem hist_last {A : Finset V} {i : V} {rank : V → ℕ}
    (hl : ∀ j ∈ A, rank j < rank i) (O : Finset V) :
    hist O (insert i A) rank i = O ∪ A := by
  unfold hist
  rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem hl]

omit [Fintype V] in
private theorem hist_prev {A : Finset V} {i j : V} {rank : V → ℕ}
    (hl : rank j < rank i) (O : Finset V) :
    hist O (insert i A) rank j = hist O A rank j := by
  unfold hist
  rw [filter_insert, if_neg (not_lt.mpr hl.le)]

omit [Fintype V] in
private theorem Causal.prev {O A : Finset V} {i : V} {rank : V → ℕ}
    {q : V → (V → Bool) → ℝ} (hc : Causal O (insert i A) rank q)
    (hl : ∀ j ∈ A, rank j < rank i) : Causal O A rank q := by
  intro j hj
  rw [← hist_prev (hl j hj)]
  exact hc j (mem_insert_of_mem hj)

omit [Fintype V] in
private theorem Causal.last {O A : Finset V} {i : V} {rank : V → ℕ}
    {q : V → (V → Bool) → ℝ} (hc : Causal O (insert i A) rank q)
    (hl : ∀ j ∈ A, rank j < rank i) : Reads (O ∪ A) (q i) := by
  rw [← hist_last hl O]
  exact hc i (mem_insert_self i A)

omit [Fintype V] in
private theorem Causal.reads {O A : Finset V} {rank : V → ℕ}
    {q : V → (V → Bool) → ℝ} (hc : Causal O A rank q) : Reads (O ∪ A) (factors q A) := by
  intro x y e
  apply prod_congr rfl
  intro i hi
  have hq := (hc i hi).mono (union_subset_union (Subset.refl O) (filter_subset _ _)) e
  rw [hq, e i (mem_union_right O hi)]

/-- Exact conditional probabilities for a common history O plus an ordered
prefix of A reconstruct the joint mass after multiplying by the mass of O. -/
private theorem exact_factors {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {rank : V → ℕ} (hr : Function.Injective rank) (O A : Finset V) (x : V → Bool) :
    marginalOn p O x * factors (fun i => condFalseOn p (hist O A rank i) i) A x =
    marginalOn p (O ∪ A) x := by
  induction A using ordered hr with
  | h0 => simp [factors]
  | hs A i hi hl ih =>
    dsimp only [factors] at ih ⊢
    rw [prod_insert hi, hist_last hl O, mul_left_comm, union_insert]
    have he : (∏ j ∈ A, bit (condFalseOn p (hist O (insert i A) rank j) j x) (x j)) =
        ∏ j ∈ A, bit (condFalseOn p (hist O A rank j) j x) (x j) :=
      prod_congr rfl fun j hj => by rw [hist_prev (hl j hj)]
    rw [he, ih, mul_comm]
    exact marginalOn_mul_condBitOn hp _ _ _

/-- Comparison in an arbitrary site order. The prefix weights on the RHS
are the exact p-marginals, with no assumptions on positive support. -/
private theorem chain {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {rank : V → ℕ} (hr : Function.Injective rank) {O A : Finset V} (hd : Disjoint O A)
    {q : V → (V → Bool) → ℝ} (hb : Bounded q) (hc : Causal O A rank q) :
    dist (O ∪ A) (marginalOn p (O ∪ A)) (fun x => marginalOn p O x * factors q A x) ≤
    ∑ i ∈ A, change p i (hist O A rank i) (q i) := by
  induction A using ordered hr with
  | h0 => simp [dist, total, factors]
  | hs A i hi hl ih =>
    obtain ⟨hio,hd'⟩ := disjoint_insert_right.mp hd
    have hn : i ∉ O ∪ A := by simp [hio, hi]
    have hca := hc.prev hl
    have hf : Reads (O ∪ A) (fun x => marginalOn p O x * factors q A x) := by
      intro x y e
      dsimp only
      rw [marginalOn_congr (show agreeOn O x y from fun j hj => e j (mem_union_left _ hj)),
        hca.reads e]
    have he : (∑ j ∈ A, change p j (hist O (insert i A) rank j) (q j)) =
        ∑ j ∈ A, change p j (hist O A rank j) (q j) :=
      sum_congr rfl fun j hj => by rw [hist_prev (hl j hj)]
    have hprod (x : V → Bool) :
        marginalOn p O x * factors q (insert i A) x =
          marginalOn p O x * factors q A x * bit (q i x) (x i) := by
      unfold factors
      rw [prod_insert hi, mul_comm (bit _ _), mul_assoc]
    simp_rw [union_insert, hprod, sum_insert hi, hist_last hl O, he]
    rw [add_comm]
    exact (dist_step hp hn hf (hc.last hl) (hb i)).trans (add_le_add (ih hd' hca) le_rfl)


omit [Fintype V] in
/-- Appending a common transition preserves the discrepancy exactly,
as the new coordinate is still available in the joint view. -/
private theorem extend_dist {A : Finset V} {i : V} (hi : i ∉ A)
    {f g r : (V → Bool) → ℝ} (hf : Reads A f) (hg : Reads A g)
    (hr : Reads A r) (hb : ∀ x, 0 ≤ r x ∧ r x ≤ 1) :
    dist (insert i A) (fun x => f x * bit (r x) (x i)) (fun x => g x * bit (r x) (x i)) =
    dist A f g := by
  unfold dist
  rw [total_insert hi]
  apply total_congr
  intro x
  simp_rw [hf.update hi, hg.update hi, hr.update hi, Function.update_self,
    ← sub_mul, abs_mul, fun b => abs_of_nonneg (bit_norm (hb x) b), ← mul_sum]
  simp [bit]

omit [Fintype V] in
private theorem suffix {rank : V → ℕ} (hr : Function.Injective rank)
    {O A : Finset V} (hd : Disjoint O A)
    {q : V → (V → Bool) → ℝ} (hb : Bounded q) (hc : Causal O A rank q)
    {f g : (V → Bool) → ℝ} (hf : Reads O f) (hg : Reads O g) :
    dist (O ∪ A) (fun x => f x * factors q A x) (fun x => g x * factors q A x) =
    dist O f g := by
  induction A using ordered hr with
  | h0 => simp [factors]
  | hs A i hi hl ih =>
    obtain ⟨hio,hd'⟩ := disjoint_insert_right.mp hd
    have hn : i ∉ O ∪ A := by simp [hio, hi]
    have hca := hc.prev hl
    have hread (t : (V → Bool) → ℝ) (ht : Reads O t) :
        Reads (O ∪ A) (fun x => t x * factors q A x) := by
      intro x y e
      dsimp only
      rw [ht.mono subset_union_left e, hca.reads e]
    have he (t : (V → Bool) → ℝ) (x : V → Bool) :
        t x * factors q (insert i A) x = t x * factors q A x * bit (q i x) (x i) := by
      unfold factors
      rw [prod_insert hi, mul_comm (bit _ _), mul_assoc]
    simp_rw [union_insert, he f, he g]
    exact (extend_dist hn (hread f hf) (hread g hg) (hc.last hl) (hb i)).trans (ih hd' hca)

/-- R versus Q. The short-context marginal on W ∪ A is the joint law of
the second comparison, so errors at the physical-order prefixes carry
their original weights. -/
private theorem short_history {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {O W A : Finset V} (hd : Disjoint O A) (hs : W ⊆ O)
    {blk row : V → ℕ} (hblk : Function.Injective blk) (hrow : Function.Injective row)
    {q : V → (V → Bool) → ℝ} (hb : Bounded q) (hc : Causal W A row q) :
    let r := fun i => condFalseOn p (hist W A blk i) i
    dist (O ∪ A) (fun x => marginalOn p O x * factors r A x)
      (fun x => marginalOn p O x * factors q A x) ≤
    ∑ i ∈ A, change p i (hist W A row i) (q i) := by
  intro r
  have hr : Causal W A blk r := fun _ _ _ _ e => condFalseOn_congr e
  have hf : Reads (W ∪ A) (fun x => |factors r A x - factors q A x|) := by
    intro x y e
    dsimp only
    rw [hr.reads e, hc.reads e]
  have hid (B : Finset V) :
      dist (B ∪ A) (fun x => marginalOn p B x * factors r A x)
        (fun x => marginalOn p B x * factors q A x) =
      total (B ∪ A) (fun x => marginalOn p B x * |factors r A x - factors q A x|) := by
    apply total_congr
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (marginalOn_nonneg hp B x)]
  rw [hid O, forget hp hd hs hf, ← hid W,
    show (fun x => marginalOn p W x * factors r A x) = marginalOn p (W ∪ A) from
      funext (exact_factors hp hblk W A)]
  exact chain hp hrow (hd.mono_left hs) hb hc

/-- P to R in block order, R to Q in row order, and a common Q suffix.
O is the whole past here. The paper denotes the discarded part by O. -/
private theorem one_band {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {O W A : Finset V} (hd : Disjoint O A) (hs : W ⊆ O)
    {blk row : V → ℕ} (hblk : Function.Injective blk) (hrow : Function.Injective row)
    {q : V → (V → Bool) → ℝ} (hb : Bounded q) (hc : Causal W A row q)
    (hq : Reads O (factors q O)) :
    dist (O ∪ A) (marginalOn p (O ∪ A)) (factors q (O ∪ A)) ≤
    dist O (marginalOn p O) (factors q O) +
      ∑ i ∈ A, (gap p i (hist O A blk i) (hist W A blk i) +
                   change p i (hist W A row i) (q i)) := by
  let r := fun i => condFalseOn p (hist W A blk i) i
  have hr : Causal O A blk r := by
    intro i _
    apply Reads.mono (A := hist W A blk i) _ (union_subset_union hs Subset.rfl)
    exact fun _ _ e => condFalseOn_congr e
  have hb' : Bounded r := fun i x => condFalseOn_bounds hp _ i x
  have hc' : Causal O A row q :=
    fun i hi => (hc i hi).mono (union_subset_union hs Subset.rfl)
  have hm : Reads O (marginalOn p O) := fun _ _ e => marginalOn_congr e
  let P := marginalOn p (O ∪ A)
  let R := fun x => marginalOn p O x * factors r A x
  let Q := fun x => marginalOn p O x * factors q A x
  have hsplit : factors q (O ∪ A) = fun x => factors q O x * factors q A x :=
    funext fun _ => prod_union hd
  rw [hsplit, sum_add_distrib, add_comm (dist O _ _)]
  refine (dist_tri _ _ Q _).trans (add_le_add ?_ (suffix hrow hd hb hc' hm hq).le)
  exact (dist_tri _ P R Q).trans (add_le_add (chain hp hblk hd hb' hr)
    (short_history hp hd hs hblk hrow hb hc))


/-! ## Physical lattice instantiation

At a fixed band k, order sites by their block column, breaking ties by the
actual row-major index. This key is used only to factorize P and R.
No site of the actual row sampler is visited in a different order. -/

open Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry

variable {L d : ℕ}

private def indexOf (i : Site L) : ℕ := ((rowMajor L).symm i).1

private def blockKey (d : ℕ) (i : Site L) : ℕ :=
  bandCol d i * (L * L) + indexOf i

private theorem index_injective : Function.Injective (indexOf (L := L)) :=
  fun _ _ h => (rowMajor L).symm.injective (Fin.ext h)

private theorem index_past (i j : Site L) :
    indexOf j < indexOf i ↔ j ∈ pastOf i := by
  simp only [indexOf, pastOf, mem_filter, mem_univ, true_and, Fin.lt_def]

private theorem col_before {i j : Site L} (h : bandCol d j < bandCol d i) :
    blockKey d j < blockKey d i := by
  have h1 : indexOf j < L * L := ((rowMajor L).symm j).2
  calc
    _ < bandCol d j * (L * L) + L * L := Nat.add_lt_add_left h1 _
    _ = (bandCol d j + 1) * (L * L) := by rw [Nat.add_mul, one_mul]
    _ ≤ bandCol d i * (L * L) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

private theorem key_before (d : ℕ) (i j : Site L) :
    blockKey d j < blockKey d i ↔
      bandCol d j < bandCol d i ∨ bandCol d j = bandCol d i ∧ j ∈ pastOf i := by
  rcases lt_trichotomy (bandCol d j) (bandCol d i) with h | h | h
  · exact iff_of_true (col_before h) (.inl h)
  · simp [blockKey, h, index_past]
  · exact iff_of_false (not_lt.mpr (col_before h).le)
      (fun e => e.elim (not_lt.mpr h.le) (fun t => h.ne t.1.symm))

private theorem key_injective (d : ℕ) : Function.Injective (blockKey (L := L) d) := by
  intro i j h
  rcases lt_trichotomy (bandCol d i) (bandCol d j) with h' | h' | h'
  · exact False.elim ((col_before h').ne h)
  · apply index_injective
    unfold blockKey at h
    rw [h'] at h
    exact Nat.add_left_cancel h
  · exact False.elim ((col_before h').ne h.symm)

private def pastBands (T : Finset (Site L)) (d k : ℕ) :=
  T.filter fun j => bandRow d j < k

private def currentBand (T : Finset (Site L)) (d k : ℕ) :=
  T.filter fun j => bandRow d j = k

private theorem band_union (T : Finset (Site L)) (d k : ℕ) :
    pastBands T d (k+1) = pastBands T d k ∪ currentBand T d k := by
  ext i
  simp only [pastBands, currentBand, mem_filter, mem_union, Nat.lt_succ_iff_lt_or_eq, and_or_left]

private theorem band_disjoint (T : Finset (Site L)) (d k : ℕ) :
    Disjoint (pastBands T d k) (currentBand T d k) :=
  disjoint_left.mpr fun _ h j => (mem_filter.mp h).2.ne (mem_filter.mp j).2

private theorem above_subset (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w k : ℕ) :
    T ∩ above d w k ⊆ pastBands T d k := by
  intro _ hj
  obtain ⟨ht,ha⟩ := mem_inter.mp hj
  exact mem_filter.mpr ⟨ht, above_before hd hN ha⟩

private theorem hist_row (T : Finset (Site L)) (w : ℕ) {k : ℕ} {i : Site L}
    (hi : i ∈ currentBand T d k) :
    hist (T ∩ above d w k) (currentBand T d k) indexOf i = T ∩ rowPrefix d w i := by
  rw [rowPrefix_inter, (mem_filter.mp hi).2]
  simp_rw [hist, currentBand, index_past]

private theorem hist_block (T : Finset (Site L)) (w : ℕ) {k : ℕ} {i : Site L}
    (hi : i ∈ currentBand T d k) :
    hist (T ∩ above d w k) (currentBand T d k) (blockKey d) i = T ∩ blockPrefix d w i := by
  rw [blockPrefix_inter, (mem_filter.mp hi).2]
  simp_rw [hist, currentBand, key_before]

private theorem hist_full (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) {k : ℕ} {i : Site L} (hi : i ∈ currentBand T d k) :
    hist (pastBands T d k) (currentBand T d k) (blockKey d) i =
      (T ∩ blockPrefix d w i) ∪ (T ∩ earlier d w (bandRow d i)) := by
  rw [← hist_block T w hi, earlier_inter hd hN, (mem_filter.mp hi).2]
  ext j
  simp only [hist, pastBands, mem_union, mem_inter, mem_filter, mem_sdiff]
  by_cases hj : j ∈ above d w k
  · have hh := above_before hd hN hj
    simp [hj, hh]
  · simp only [hj]
    tauto

private def query (r : WindowRule L) (T : Finset (Site L)) (w : ℕ) (i : Site L) :=
  r.prob (retainedWindow T w i) i

/-- The actual row-order transition reads only the current row-order
prefix, and the narrow strip just before the current band. -/
private theorem physical_causal (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (r : WindowRule L) (T : Finset (Site L)) (w k : ℕ) :
    Causal (T ∩ above d w k) (currentBand T d k) indexOf (query r T w) := by
  intro i hi
  rw [hist_row T w hi]
  have h : Reads (retainedWindow T w i) (query r T w i) := fun _ _ e => r.congr e
  exact h.mono (retainedWindow_subset_rowPrefix hd hN T w i)

private theorem physical_reads (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (r : WindowRule L) (T : Finset (Site L)) (w k : ℕ) :
    Reads (pastBands T d k) (factors (query r T w) (pastBands T d k)) := by
  intro x y he
  apply prod_congr rfl
  intro i hi
  have hsub : retainedWindow T w i ⊆ pastBands T d k := by
    intro j hj
    obtain ⟨ht, hw⟩ := mem_inter.mp hj
    have hrow := past_row_le (windowOf_subset_pastOf w i hw)
    exact mem_filter.mpr ⟨ht, (bandRow_mono hd hN hrow).trans_lt (mem_filter.mp hi).2⟩
  have hq : query r T w i x = query r T w i y := r.congr fun _ hj => he _ (hsub hj)
  rw [hq, he _ hi]

/-- Block-order discrepancy from discarding the remote history. -/
def blockGap (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (d w : ℕ) (i : Site L) :=
  gap p i ((T ∩ blockPrefix d w i) ∪ (T ∩ earlier d w (bandRow d i))) (T ∩ blockPrefix d w i)

/-- Physical-order discrepancy within a band, before rounding. -/
def rowGap (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (d w : ℕ) (i : Site L) :=
  gap p i (T ∩ rowPrefix d w i) (retainedWindow T w i)

/-- Both errors use the same fixed mask and the true full distribution p. -/
private theorem past_bound {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (r : WindowRule L) (T : Finset (Site L)) (w k : ℕ) :
    dist (pastBands T d k) (marginalOn p (pastBands T d k))
        (factors (query r T w) (pastBands T d k)) ≤
      ∑ i ∈ pastBands T d k,
        (blockGap p T d w i + change p i (T ∩ rowPrefix d w i) (query r T w i)) := by
  induction k with
  | zero =>
    have he : pastBands T d 0 = ∅ := by ext i; simp [pastBands]
    rw [he]
    have hmass (x : Site L → Bool) : marginalOn p ∅ x = 1 := by
      have hv : univ.filter (agreeOn (∅ : Finset (Site L)) x) = univ := by
        ext y
        simp [agreeOn]
      rw [marginalOn, hv, hs]
    simp [dist, total, factors, hmass]
  | succ k ih =>
    have hb : Bounded (query r T w) := fun i x => r.bounds _ i x
    have h := one_band hp (band_disjoint T d k) (above_subset hd hN T w k)
      (key_injective d) index_injective hb (physical_causal hd hN r T w k)
      (physical_reads hd hN r T w k)
    rw [band_union, sum_union (band_disjoint T d k)]
    refine h.trans (add_le_add ih (le_of_eq (sum_congr rfl ?_)))
    intro i hi
    rw [hist_full hd hN T w hi, hist_block T w hi, hist_row T w hi]
    rfl

/-- The two-order bound at full length, allowing a rounded right-hand kernel. -/
private theorem rule_bound {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (r : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (r.law T w) ≤
      (∑ i ∈ T, (blockGap p T d w i +
        change p i (T ∩ rowPrefix d w i) (query r T w i))) / 2 := by
  have h := past_bound hp hs hd hN r T w (N_of_Ld L d)
  have hfull : pastBands T d (N_of_Ld L d) = T :=
    filter_true_of_mem fun i _ => bandRow_lt hd hN i
  rw [hfull] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- SM sm:bands, the two-order TV comparison for the *actual* row sampler.
The factor 1/2 converts the spin errors to binary TV. Lost sites do not
appear in either sum. This includes any Born law and any retained mask. -/
theorem rowSampler_bound {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (rowSampler p T w) ≤
      (∑ i ∈ T, (gap p i ((T ∩ blockPrefix d w i) ∪ (T ∩ earlier d w (bandRow d i)))
        (T ∩ blockPrefix d w i) + gap p i (T ∩ rowPrefix d w i) (retainedWindow T w i))) / 2 :=
  rule_bound hp hs hd hN (WindowRule.exactRule hp) T w


/-- Identify the first gap as a signed residual on the actual retained set. -/
theorem blockGap_residual {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    blockGap p T d w i =
    residualNorm (residualTable p (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i) :=
  (residualNorm_eq_prediction_diff hp
    ((disjoint_earlier_blockPrefix hd hN w i).symm.mono inter_subset_right inter_subset_right) i).symm

/-- Identify the second gap by revealing exactly the excess of the band
prefix over the true sampler window (arXiv SM, sm:bands). -/
theorem rowGap_residual {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    rowGap p T d w i =
    residualNorm (residualTable p (retainedWindow T w i)
      ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i) := by
  have hd' : Disjoint (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  rw [residualNorm_eq_prediction_diff hp hd', union_sdiff_of_subset
    (retainedWindow_subset_rowPrefix hd hN T w i)]
  rfl

/-- The earlier region Y is fixed before the mask is sampled. The mask
intersects Y only through marginalization in the signed table. -/
theorem blockGap_sumOut {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (S : Finset (Site L)) (w : ℕ) (i : Site L) :
    let Y := earlier d w (bandRow d i)
    let B := (univ \ S) ∩ blockPrefix d w i
    blockGap p (univ \ S) d w i = residualNorm (sumOut (S ∩ Y) (residualTable p B Y i)) := by
  intro Y B
  have he : sumOut (S ∩ Y) (residualTable p B Y i) = residualTable p B (Y \ (S ∩ Y)) i :=
    funext fun b => funext fun y => sumOut_residualTable p _ _ _ _ b y
  have hY : Y \ (S ∩ Y) = (univ \ S) ∩ Y := by
    ext j
    simp only [mem_sdiff, mem_inter, mem_univ]
    tauto
  rw [he, hY]
  exact blockGap_residual hp hd hN _ w i

/-- Direct input to the two reveal estimates. Each summand involves
disjoint coordinate sets in a concrete residual table. -/
theorem rowSampler_residual_bound {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (rowSampler p T w) ≤
      (∑ i ∈ T, (residualNorm (residualTable p (T ∩ blockPrefix d w i)
                      (T ∩ earlier d w (bandRow d i)) i) +
                residualNorm (residualTable p (retainedWindow T w i)
                      ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i))) / 2 := by
  simp_rw [← blockGap_residual hp hd hN, ← rowGap_residual hp hd hN]
  exact rowSampler_bound hp hs hd hN T w

open Paper.Seeded.FinitePrecision

private theorem change_rounding {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) {q : WindowRule L} {m b : ℕ} (hq : LocalAccuracy p q m b)
    (A B : Finset (Site L)) (i : Site L) :
    change p i A (q.prob B i) ≤
      gap p i A B + 2 * ((2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b) := by
  have hcard : B.card ≤ L * L := by simpa [Site] using card_le_univ B
  have hle : (2 : ℝ) ^ B.card ≤ 2 ^ (L * L) := pow_le_pow_right₀ (by norm_num) hcard
  calc
    _ ≤ gap p i A B + 2 * ∑ x, p x * |condFalseOn p B i x - q.prob B i x| := by
      unfold change gap
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (condSpinOn p B i x) _) (hp x)).trans ?_
      rw [mul_add, show condSpinOn p B i x - (2 * q.prob B i x - 1) =
        2 * (condFalseOn p B i x - q.prob B i x) by unfold condSpinOn; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact le_of_eq (by ring)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ((window_average hs hq B i).trans
      (add_le_add (mul_le_mul_of_nonneg_right hle (by positivity)) le_rfl)) (by norm_num))

/-- SM sm:bands, implemented transitions. The rounding penalty uses the true
window weights, hence only n local terms, including zero-mass histories. -/
theorem rounded_bound {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {q : WindowRule L} {m b : ℕ} (hq : LocalAccuracy p q m b)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      (∑ i ∈ T, (blockGap p T d w i + rowGap p T d w i)) / 2 +
        ↑(L * L) * ((2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b) := by
  let e := (2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b
  refine (rule_bound hp hs hd hN q T w).trans ?_
  calc
    _ ≤ (∑ i ∈ T, (blockGap p T d w i + rowGap p T d w i + 2 * e)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_le_sum
      intro i _
      rw [add_assoc]
      exact add_le_add le_rfl (change_rounding hp hs hq _ _ i)
    _ = (∑ i ∈ T, (blockGap p T d w i + rowGap p T d w i)) / 2 + T.card * e := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hcard : T.card ≤ L * L := by simpa [Site] using card_le_univ T
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (show 0 ≤ e by unfold e; positivity))

end
end Paper.Seeded.BandChain
