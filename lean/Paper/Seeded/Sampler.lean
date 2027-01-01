import Paper.Seeded.Circuit
import FinalLayer.Hybrid
import FinalLayer.Revelation
import FinalLayer.LocalPair

/-!
# Concrete Row Sampler, Hybrid `PrefixChange`, Signed Residual Table, and Revelation History

This module formalizes Section 3 (`eq:kernel`), Section 4 (`eq:delta`, `eq:residual`),
and Supplemental Material Sections I.A (`sm:hybrid`–`sm:reveal`) and V.A (`sm:residual`)
directly for any finite probability distribution `p : (Site L → Bool) → ℝ` (in particular
the concrete Born distribution `circuitBorn L d U`):

1. Concrete row-major ordering `rowMajor L : Fin (L * L) ≃ Site L`, window `windowOf w i`,
   retained window `B_i = T ∩ windowOf w i`, and old retained history `C_i = T ∩ oldOf w i`.
2. Non-dependent conditional marginals `marginalOn`, `condBitOn`, `condSpinOn`, `condCovOn`
   (zero dependent-type casts), concrete sequential row sampler `rowSampler p T w`, and
   exact hybrid sequence `hybridDist p T w t`.
3. Concrete instantiation of `FinalLayer.PrefixChange` (`hybridDist_prefixChange`) and
   proof of SM Eq. (S1): `tv (marginalDist p T) (rowSampler p T w) ≤ (∑ i, deltaSite p T w i) / 2`.
4. Concrete signed residual table `residualTable` (Eq. 10 / S38) and marginalization
   `sumOut` (`T_E h`), proving `deltaSite_eq_residual_norm` (Eq. S39) and monotonicity
   `residual_monotone` (`E ⊆ E' → ‖T_{E'} h‖₁ ≤ ‖T_E h‖₁`).
5. Concrete instantiation of `FinalLayer.History` (`revelation_history`) proving SM Eq. (S2)–(S3).
-/

set_option autoImplicit false
namespace Paper.Seeded.Sampler
open Finset FinalLayer Paper.Seeded.Circuit
noncomputable section

/-! ## 1. Row-Major Ordering, Window `B_i`, and Old History `C_i` -/

/-- Row-major bijection `Fin (L * L) ≃ Site L` (`idx ↦ (idx / L, idx % L)`). -/
def rowMajor (L : ℕ) : Fin (L * L) ≃ Site L where
  toFun k :=
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h0 | hpos
      · exfalso; have hk := k.2; simp [h0] at hk
      · exact hpos
    (⟨k.1 / L, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % L, Nat.mod_lt k.1 hL⟩)
  invFun s := ⟨s.1.1 * L + s.2.1, by
    calc s.1.1 * L + s.2.1 < s.1.1 * L + L := Nat.add_lt_add_left s.2.2 _
      _ = (s.1.1 + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L s.1.2⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    have := Nat.div_add_mod k.1 L
    linarith
  right_inv s := by
    have hL : 0 < L := Nat.pos_of_ne_zero fun h => by have := s.1.2; omega
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt s.2.2, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2.2]

/-- Strictly earlier sites in row-major order. -/
def pastOf {L : ℕ} (i : Site L) : Finset (Site L) :=
  univ.filter fun j => (rowMajor L).symm j < (rowMajor L).symm i

/-- The sampler's conditioning window: current row prefix and preceding `w` rows. -/
def windowOf {L : ℕ} (w : ℕ) (i : Site L) : Finset (Site L) :=
  (pastOf i).filter fun j => i.1.1 ≤ j.1.1 + w

/-- Strictly older sites before the window (rows `< i.row - w`). -/
def oldOf {L : ℕ} (w : ℕ) (i : Site L) : Finset (Site L) :=
  pastOf i \ windowOf w i

/-- Retained window `B_i` and retained old history `C_i` for a retained site set `T`. -/
def retainedWindow {L : ℕ} (T : Finset (Site L)) (w : ℕ) (i : Site L) : Finset (Site L) :=
  T ∩ windowOf w i

def retainedOld {L : ℕ} (T : Finset (Site L)) (w : ℕ) (i : Site L) : Finset (Site L) :=
  T ∩ oldOf w i

theorem not_mem_pastOf {L : ℕ} (i : Site L) : i ∉ pastOf i := by simp [pastOf]

theorem windowOf_subset_pastOf {L : ℕ} (w : ℕ) (i : Site L) : windowOf w i ⊆ pastOf i :=
  filter_subset _ _

theorem oldOf_row_gap {L : ℕ} {w : ℕ} {i j : Site L} (hj : j ∈ oldOf w i) :
    j.1.1 + w < i.1.1 := by
  simp only [oldOf, mem_sdiff, windowOf, mem_filter] at hj
  have : ¬ (i.1.1 ≤ j.1.1 + w) := fun h => hj.2 ⟨hj.1, h⟩
  omega

/-- Sites with row-major index `< t`. -/
def prefixSites (L t : ℕ) : Finset (Site L) :=
  univ.filter fun s => ((rowMajor L).symm s).1 < t

theorem prefixSites_zero (L : ℕ) : prefixSites L 0 = ∅ := by ext s; simp [prefixSites]

theorem prefixSites_full (L : ℕ) : prefixSites L (L * L) = univ := by
  ext s; simp [prefixSites, ((rowMajor L).symm s).2]

theorem prefixSites_succ {L t : ℕ} (ht : t < L * L) :
    prefixSites L (t + 1) = insert (rowMajor L ⟨t, ht⟩) (prefixSites L t) := by
  ext s
  simp only [prefixSites, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
    · exact Or.inr h
    · left; exact (Equiv.symm_apply_eq (rowMajor L)).mp (Fin.ext heq)
  · rintro (rfl | h)
    · simp
    · omega

theorem pastOf_eq_prefixSites {L t : ℕ} (ht : t < L * L) :
    pastOf (rowMajor L ⟨t, ht⟩) = prefixSites L t := by
  ext s; simp [pastOf, prefixSites, Fin.lt_def]

/-! ## 2. Non-Dependent Marginals and Conditionals on `V → Bool` -/

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Two full bitstrings agree on a subset `A ⊆ V`. -/
def agreeOn (A : Finset V) (x y : V → Bool) : Prop := ∀ v ∈ A, y v = x v

instance instDecidableAgreeOn (A : Finset V) (x y : V → Bool) : Decidable (agreeOn A x y) := by
  unfold agreeOn; infer_instance

/-- Canonical masked view `V → Option Bool` keeping only coordinates in `A`. -/
def maskView (A : Finset V) (x : V → Bool) : V → Option Bool :=
  fun v => if v ∈ A then some (x v) else none

omit [Fintype V] in
theorem maskView_eq_iff (A : Finset V) (x y : V → Bool) :
    maskView A y = maskView A x ↔ agreeOn A x y := by
  constructor
  · intro h v hv
    have := congrFun h v
    simpa [maskView, hv] using this
  · intro h
    funext v
    unfold maskView
    split_ifs with hv
    · exact congrArg some (h v hv)
    · rfl

/-- Marginal probability of the event `{y | agreeOn A x y}` under `p`. -/
def marginalOn (p : (V → Bool) → ℝ) (A : Finset V) (x : V → Bool) : ℝ :=
  ∑ y ∈ univ.filter (agreeOn A x), p y

theorem marginalOn_congr {p : (V → Bool) → ℝ} {A : Finset V} {x₁ x₂ : V → Bool}
    (h : agreeOn A x₁ x₂) : marginalOn p A x₁ = marginalOn p A x₂ := by
  unfold marginalOn
  apply sum_congr _ (fun _ _ => rfl)
  ext y; simp only [mem_filter, mem_univ, true_and, agreeOn]
  exact ⟨fun hy v hv => (hy v hv).trans (h v hv).symm, fun hy v hv => (hy v hv).trans (h v hv)⟩

theorem marginalOn_nonneg {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A : Finset V) (x : V → Bool) : 0 ≤ marginalOn p A x :=
  sum_nonneg fun y _ => hp y

/-- Conditional probability `p(X_i = false | X_A = x_A)` with safe `1/2` fallback. -/
def condFalseOn (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (x : V → Bool) : ℝ :=
  let m := marginalOn p A x
  if m = 0 then (1 / 2 : ℝ)
  else (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = false), p y) / m

/-- Conditional bit transition `p(X_i = b | X_A = x_A)` using `FinalLayer.bit`. -/
def condBitOn (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (x : V → Bool) (b : Bool) : ℝ :=
  bit (condFalseOn p A i x) b

/-- Conditional spin expectation `E[X_i | X_A = x_A]`. -/
def condSpinOn (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (x : V → Bool) : ℝ :=
  2 * condFalseOn p A i x - 1

/-- Conditional covariance `Cov(X_i, X_j | X_A = x_A)`. -/
def condCovOn (p : (V → Bool) → ℝ) (A : Finset V) (i j : V) (x : V → Bool) : ℝ :=
  let m := marginalOn p A x
  if m = 0 then 0
  else (∑ y ∈ univ.filter (agreeOn A x),
          p y * ((signBit (y i) - condSpinOn p A i x) * signBit (y j))) / m

theorem condFalseOn_congr {p : (V → Bool) → ℝ} {A : Finset V} {i : V} {x₁ x₂ : V → Bool}
    (h : agreeOn A x₁ x₂) : condFalseOn p A i x₁ = condFalseOn p A i x₂ := by
  unfold condFalseOn
  rw [marginalOn_congr h]
  have hfilt : univ.filter (fun y => agreeOn A x₁ y ∧ y i = false) =
      univ.filter (fun y => agreeOn A x₂ y ∧ y i = false) := by
    ext y; simp only [mem_filter, mem_univ, true_and, agreeOn]
    constructor
    · rintro ⟨hy, hi⟩; exact ⟨fun v hv => (hy v hv).trans (h v hv).symm, hi⟩
    · rintro ⟨hy, hi⟩; exact ⟨fun v hv => (hy v hv).trans (h v hv), hi⟩
  rw [hfilt]

theorem condBitOn_congr {p : (V → Bool) → ℝ} {A : Finset V} {i : V} {x₁ x₂ : V → Bool}
    (h : agreeOn A x₁ x₂) (b : Bool) : condBitOn p A i x₁ b = condBitOn p A i x₂ b := by
  unfold condBitOn; rw [condFalseOn_congr h]

theorem condSpinOn_congr {p : (V → Bool) → ℝ} {A : Finset V} {i : V} {x₁ x₂ : V → Bool}
    (h : agreeOn A x₁ x₂) : condSpinOn p A i x₁ = condSpinOn p A i x₂ := by
  unfold condSpinOn; rw [condFalseOn_congr h]

theorem condCovOn_congr {p : (V → Bool) → ℝ} {A : Finset V} {i j : V} {x₁ x₂ : V → Bool}
    (h : agreeOn A x₁ x₂) : condCovOn p A i j x₁ = condCovOn p A i j x₂ := by
  unfold condCovOn
  rw [marginalOn_congr h, condSpinOn_congr h]
  have hfilt : univ.filter (agreeOn A x₁) = univ.filter (agreeOn A x₂) := by
    ext y; simp only [mem_filter, mem_univ, true_and, agreeOn]
    exact ⟨fun hy v hv => (hy v hv).trans (h v hv).symm, fun hy v hv => (hy v hv).trans (h v hv)⟩
  rw [hfilt]

theorem condFalseOn_bounds {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A : Finset V) (i : V) (x : V → Bool) :
    0 ≤ condFalseOn p A i x ∧ condFalseOn p A i x ≤ 1 := by
  unfold condFalseOn
  dsimp only
  split_ifs with hm
  · norm_num
  · have hpos : 0 < marginalOn p A x := lt_of_le_of_ne (marginalOn_nonneg hp A x) (Ne.symm hm)
    have hnn : 0 ≤ ∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = false), p y :=
      sum_nonneg fun y _ => hp y
    have hle : (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = false), p y) ≤ marginalOn p A x :=
      sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩)
        (fun y _ _ => hp y)
    exact ⟨div_nonneg hnn hpos.le, (div_le_one hpos).mpr hle⟩

theorem condBitOn_nonneg {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A : Finset V) (i : V) (x : V → Bool) (b : Bool) : 0 ≤ condBitOn p A i x b := by
  have ⟨h0, h1⟩ := condFalseOn_bounds hp A i x
  cases b <;> simp [condBitOn, bit] <;> linarith

theorem condBitOn_sum (p : (V → Bool) → ℝ) (A : Finset V) (i : V) (x : V → Bool) :
    ∑ b : Bool, condBitOn p A i x b = 1 := by
  simp [condBitOn, bit]

/-- Fundamental chain-rule identity: `marginalOn p A x * condBitOn p A i x (x i) = marginalOn p (insert i A) x`. -/
theorem marginalOn_mul_condBitOn {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A : Finset V) (i : V) (x : V → Bool) :
    marginalOn p A x * condBitOn p A i x (x i) = marginalOn p (insert i A) x := by
  have hfilt : ∀ b : Bool,
      (x i = b) →
      univ.filter (fun y => agreeOn A x y ∧ y i = b) = univ.filter (agreeOn (insert i A) x) := by
    intro b hxb
    ext y; simp only [mem_filter, mem_univ, true_and, agreeOn, mem_insert]
    constructor
    · rintro ⟨hy, hyi⟩ v (rfl | hv)
      · rw [hyi, hxb]
      · exact hy v hv
    · intro hy
      exact ⟨fun v hv => hy v (Or.inr hv), by rw [← hxb]; exact hy i (Or.inl rfl)⟩
  have hsplit : marginalOn p A x =
      (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = false), p y) +
      (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = true), p y) := by
    unfold marginalOn
    rw [← Finset.sum_union]
    · apply sum_congr _ (fun _ _ => rfl)
      ext y; simp only [mem_filter, mem_univ, true_and, mem_union]; cases y i <;> tauto
    · rw [Finset.disjoint_left]; intro y h1 h2
      exact Bool.false_ne_true ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
  by_cases hm : marginalOn p A x = 0
  · rw [hm, zero_mul]
    have hnf : 0 ≤ ∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = false), p y :=
      sum_nonneg fun y _ => hp y
    have hnt : 0 ≤ ∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = true), p y :=
      sum_nonneg fun y _ => hp y
    cases hb : x i
    · unfold marginalOn; rw [← hfilt false hb]; linarith
    · unfold marginalOn; rw [← hfilt true hb]; linarith
  · unfold condBitOn condFalseOn
    dsimp only
    rw [if_neg hm]
    cases hb : x i
    · simp only [bit, Bool.false_eq_true, ↓reduceIte]
      rw [mul_div_cancel₀ _ hm]
      unfold marginalOn; rw [← hfilt false hb]
    · simp only [bit, ↓reduceIte]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hm]
      unfold marginalOn at hsplit ⊢; rw [← hfilt true hb]; linarith

/-- Exact chain-rule product over `T ∩ prefixSites L t`. -/
theorem exact_prefix_prod {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) :
    ∀ t ≤ L * L, ∀ x : Site L → Bool,
      (∏ s ∈ T ∩ prefixSites L t, condBitOn p (T ∩ pastOf s) s x (x s)) =
      marginalOn p (T ∩ prefixSites L t) x := by
  intro t
  induction t with
  | zero =>
    intro _ x
    have hemp : T ∩ prefixSites L 0 = ∅ := by simp [prefixSites_zero]
    rw [hemp, prod_empty]
    unfold marginalOn
    have hfilt : univ.filter (agreeOn (∅ : Finset (Site L)) x) = univ := by
      ext y; simp [agreeOn]
    rw [hfilt, hsum]
  | succ t ih =>
    intro ht x
    have ht_lt : t < L * L := Nat.lt_of_succ_le ht
    let s₀ : Site L := rowMajor L ⟨t, ht_lt⟩
    by_cases hs₀ : s₀ ∈ T
    · have hins : T ∩ prefixSites L (t + 1) = insert s₀ (T ∩ prefixSites L t) := by
        rw [prefixSites_succ ht_lt, inter_insert_of_mem hs₀]
      have hnot : s₀ ∉ T ∩ prefixSites L t := by simp [prefixSites, s₀]
      have hpast : T ∩ pastOf s₀ = T ∩ prefixSites L t := by rw [pastOf_eq_prefixSites ht_lt]
      rw [hins, prod_insert hnot, hpast, ih (Nat.le_of_succ_le ht) x, mul_comm]
      exact marginalOn_mul_condBitOn hp (T ∩ prefixSites L t) s₀ x
    · have hsame : T ∩ prefixSites L (t + 1) = T ∩ prefixSites L t := by
        rw [prefixSites_succ ht_lt, inter_insert_of_not_mem hs₀]
      rw [hsame]
      exact ih (Nat.le_of_succ_le ht) x

/-! ## 3. Concrete Sequential Row Sampler `q_{U,T,w}`, `PrefixChange`, and Eq. (S1) -/

/-- Pad a partial assignment `z : ↥T → Bool` to a full bitstring `V → Bool` (default `false` off `T`). -/
def pad (T : Finset V) (z : ↥T → Bool) : V → Bool :=
  fun v => if h : v ∈ T then z ⟨v, h⟩ else false

/-- Restriction of a full bitstring `x : V → Bool` to `↥T → Bool`. -/
def restrict (T : Finset V) (x : V → Bool) : ↥T → Bool := fun v => x v.1

omit [Fintype V] in
theorem agreeOn_pad_iff {T A : Finset V} (hAT : A ⊆ T) (z : ↥T → Bool) (x : V → Bool) :
    agreeOn A (pad T z) x ↔ ∀ v : ↥A, x v.1 = z ⟨v.1, hAT v.2⟩ := by
  simp only [agreeOn, pad]
  constructor
  · intro h v; simpa [hAT v.2] using h v.1 v.2
  · intro h v hv; simpa [hAT hv] using h ⟨v, hv⟩

/-- Ideal marginal distribution `p_{U, T}(x_T)` on `↥T → Bool`. -/
def marginalDist (p : (V → Bool) → ℝ) (T : Finset V) (z : ↥T → Bool) : ℝ :=
  marginalOn p T (pad T z)

/-- Concrete sequential row sampler `q_{U, T, w}(x_T)` (Eq. 5 / `eq:kernel`). -/
def rowSampler {L : ℕ} (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ)
    (z : ↥T → Bool) : ℝ :=
  ∏ s ∈ T, condBitOn p (retainedWindow T w s) s (pad T z) (pad T z s)

/-- Hybrid distribution `hybridDist p T w t` (`0 ≤ t ≤ L * L`): exact transitions on `< t`,
window transitions on `≥ t`. -/
def hybridDist {L : ℕ} (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w t : ℕ)
    (z : ↥T → Bool) : ℝ :=
  ∏ s ∈ T,
    if ((rowMajor L).symm s).1 < t then
      condBitOn p (T ∩ pastOf s) s (pad T z) (pad T z s)
    else
      condBitOn p (retainedWindow T w s) s (pad T z) (pad T z s)

theorem hybridDist_zero {L : ℕ} (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) :
    hybridDist p T w 0 = rowSampler p T w := by
  funext z; simp [hybridDist, rowSampler]

theorem hybridDist_full {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    hybridDist p T w (L * L) = marginalDist p T := by
  funext z
  have hfull : T ∩ prefixSites L (L * L) = T := by simp [prefixSites_full]
  have h := exact_prefix_prod hp hsum T (L * L) le_rfl (pad T z)
  rw [hfull] at h
  rw [marginalDist, ← h]
  unfold hybridDist
  apply prod_congr rfl
  intro s _
  rw [if_pos ((rowMajor L).symm s).2]

/-- Local prediction error `Δ_i` (Eq. 7 / `eq:delta`). -/
def deltaSite {L : ℕ} (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) (i : Site L) : ℝ :=
  if i ∈ T then
    ∑ x : Site L → Bool, p x *
      |condSpinOn p (T ∩ pastOf i) i x - condSpinOn p (retainedWindow T w i) i x|
  else 0

/-! ### Arbitrary normalized window transitions

The true prefix in the hybrid must still come from p. The suffix may use rounded
tables, provided it only reads the window. The exact sampler is a specialization. -/
structure WindowRule (L : ℕ) where
  prob : Finset (Site L) → Site L → (Site L → Bool) → ℝ
  bounds : ∀ A i x, 0 ≤ prob A i x ∧ prob A i x ≤ 1
  congr : ∀ {A i x y}, agreeOn A x y → prob A i x = prob A i y

namespace WindowRule
variable {L : ℕ} (q : WindowRule L)

def exactRule {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) : WindowRule L where
  prob := condFalseOn p
  bounds := condFalseOn_bounds hp
  congr := condFalseOn_congr

def kernel (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) := bit (q.prob A i x)

theorem kernel_nonneg (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (b : Bool) :
    0 ≤ q.kernel A i x b := by
  obtain ⟨h₀, h₁⟩ := q.bounds A i x
  cases b <;> simp [kernel, bit] <;> linarith

theorem kernel_sum (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :
    ∑ b, q.kernel A i x b = 1 := by simp [kernel, bit]

theorem kernel_congr {A : Finset (Site L)} {i : Site L} {x y : Site L → Bool}
    (h : agreeOn A x y) : q.kernel A i x = q.kernel A i y := by
  unfold kernel
  rw [q.congr h]

def law (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) : ℝ :=
  ∏ s ∈ T, q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)

theorem law_nonneg (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) : 0 ≤ q.law T w z :=
  prod_nonneg fun _ _ => q.kernel_nonneg _ _ _ _

def hybrid (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w t : ℕ) (z : ↥T → Bool) : ℝ :=
  ∏ s ∈ T, if ((rowMajor L).symm s).1 < t then
    condBitOn p (T ∩ pastOf s) s (pad T z) (pad T z s)
  else q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)

def delta (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) (i : Site L) : ℝ :=
  if i ∈ T then
    ∑ x : Site L → Bool, p x *
      |condSpinOn p (T ∩ pastOf i) i x - (2 * q.prob (retainedWindow T w i) i x - 1)|
  else 0

theorem hybrid_zero (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) :
    q.hybrid p T w 0 = q.law T w := by funext z; simp [hybrid, law]

theorem hybrid_full {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    q.hybrid p T w (L * L) = marginalDist p T := by
  rw [← hybridDist_full hp hsum T w]
  funext z
  apply prod_congr rfl
  intro s _
  rw [if_pos ((rowMajor L).symm s).2, if_pos ((rowMajor L).symm s).2]

/-- The suffix transitions of a window rule from step `t` onwards sum to `1` over all extensions
agreeing with a fixed prefix `x0` on `T ∩ prefixSites L t`. -/
private lemma suffix_sum_one
    (T : Finset (Site L)) (w : ℕ) :
    ∀ (t : ℕ) (_ht : t ≤ L * L) (x0 : Site L → Bool),
      ∑ z ∈ univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L t) x0 (pad T z)),
        (∏ s ∈ T.filter (fun u => t ≤ ((rowMajor L).symm u).1),
          q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)) = 1 := by
  intro t ht
  generalize hk : L * L - t = k
  induction k generalizing t with
  | zero =>
    have hteq : t = L * L := by omega
    subst hteq
    intro x0
    have hemp : T.filter (fun u => L * L ≤ ((rowMajor L).symm u).1) = ∅ := by
      ext u; simp only [mem_filter, not_mem_empty, iff_false, not_and, not_le]
      intro _; exact ((rowMajor L).symm u).2
    have hfull : T ∩ prefixSites L (L * L) = T := by simp [prefixSites_full]
    rw [hemp, hfull]
    let z0 : ↥T → Bool := restrict T x0
    rw [Finset.sum_eq_single z0]
    · simp
    · intro z hz hne
      exfalso; apply hne
      funext v
      have h := (mem_filter.mp hz).2 v.1 v.2
      simpa [pad, z0, restrict, v.2] using h
    · intro hnot
      exfalso; apply hnot
      rw [mem_filter]
      exact ⟨mem_univ _, fun v hv => by simp [pad, z0, restrict, hv]⟩
  | succ k ih =>
    have ht_lt : t < L * L := by omega
    have ht1 : t + 1 ≤ L * L := by omega
    let s₀ : Site L := rowMajor L ⟨t, ht_lt⟩
    intro x0
    by_cases hs₀ : s₀ ∈ T
    · have hins : T ∩ prefixSites L (t + 1) = insert s₀ (T ∩ prefixSites L t) := by
        rw [prefixSites_succ ht_lt, inter_insert_of_mem hs₀]
      have hnot : s₀ ∉ T ∩ prefixSites L t := by simp [prefixSites, s₀]
      have hfilt_split :
          T.filter (fun u => t ≤ ((rowMajor L).symm u).1) =
          insert s₀ (T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1)) := by
        ext u; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨huT, hle⟩
          rcases eq_or_lt_of_le hle with heq | hlt
          · left; exact (Equiv.symm_apply_eq (rowMajor L)).mp (Fin.ext heq.symm)
          · exact Or.inr ⟨huT, hlt⟩
        · rintro (rfl | ⟨huT, hge⟩)
          · exact ⟨hs₀, by simp [s₀]⟩
          · exact ⟨huT, by omega⟩
      have hs₀_not_tail : s₀ ∉ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1) := by
        simp [s₀]
      have hpart :
          univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L t) x0 (pad T z)) =
          univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L (t + 1)) (Function.update x0 s₀ false) (pad T z)) ∪
          univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L (t + 1)) (Function.update x0 s₀ true) (pad T z)) := by
        ext z; simp only [mem_filter, mem_univ, true_and, mem_union, hins, agreeOn, mem_insert]
        constructor
        · intro hz
          cases hb : pad T z s₀
          · left; rintro v (rfl | hv)
            · simp [hb]
            · have hvne : v ≠ s₀ := fun h => hnot (h ▸ hv)
              rw [Function.update_of_ne hvne]; exact hz v hv
          · right; rintro v (rfl | hv)
            · simp [hb]
            · have hvne : v ≠ s₀ := fun h => hnot (h ▸ hv)
              rw [Function.update_of_ne hvne]; exact hz v hv
        · rintro (hz | hz) v hv <;> (
            have hvne : v ≠ s₀ := fun h => hnot (h ▸ hv)
            have := hz v (Or.inr hv)
            rwa [Function.update_of_ne hvne] at this)
      have hdj : Disjoint
          (univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L (t + 1)) (Function.update x0 s₀ false) (pad T z)))
          (univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L (t + 1)) (Function.update x0 s₀ true) (pad T z))) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have e1 := (mem_filter.mp h1).2 s₀ (by rw [hins]; exact mem_insert_self _ _)
        have e2 := (mem_filter.mp h2).2 s₀ (by rw [hins]; exact mem_insert_self _ _)
        simp only [Function.update_self] at e1 e2
        exact Bool.false_ne_true (e1.symm.trans e2)
      have hwin_sub : retainedWindow T w s₀ ⊆ T ∩ prefixSites L t := by
        rw [← pastOf_eq_prefixSites ht_lt]
        intro v hv; exact mem_inter.mpr ⟨(mem_inter.mp hv).1, windowOf_subset_pastOf w s₀ (mem_inter.mp hv).2⟩
      have hbranch : ∀ b : Bool,
          ∑ z ∈ univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L (t + 1)) (Function.update x0 s₀ b) (pad T z)),
            (∏ s ∈ T.filter (fun u => t ≤ ((rowMajor L).symm u).1),
              q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)) =
          q.kernel (retainedWindow T w s₀) s₀ x0 b := by
        intro b
        have hterm : ∀ z ∈ univ.filter (fun z : ↥T → Bool => agreeOn (T ∩ prefixSites L (t + 1)) (Function.update x0 s₀ b) (pad T z)),
            (∏ s ∈ T.filter (fun u => t ≤ ((rowMajor L).symm u).1),
              q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)) =
            q.kernel (retainedWindow T w s₀) s₀ x0 b *
            (∏ s ∈ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1),
              q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)) := by
          intro z hz
          rw [hfilt_split, prod_insert hs₀_not_tail]
          congr 1
          have hza := (mem_filter.mp hz).2
          have hzb : pad T z s₀ = b := by
            have := hza s₀ (by rw [hins]; exact mem_insert_self _ _)
            simpa using this
          have hzw : agreeOn (retainedWindow T w s₀) x0 (pad T z) := by
            intro v hv
            have hvt : v ∈ T ∩ prefixSites L t := hwin_sub hv
            have hvne : v ≠ s₀ := fun h => hnot (h ▸ hvt)
            have := hza v (by rw [hins]; exact mem_insert_of_mem hvt)
            rwa [Function.update_of_ne hvne] at this
          rw [hzb, q.kernel_congr hzw]
        rw [sum_congr rfl hterm, ← Finset.mul_sum, ih (t + 1) ht1 (by omega), mul_one]
      rw [hpart, sum_union hdj, hbranch false, hbranch true]
      have hcs := q.kernel_sum (retainedWindow T w s₀) s₀ x0
      simpa [Fintype.sum_bool, add_comm] using hcs
    · have hsame : T ∩ prefixSites L (t + 1) = T ∩ prefixSites L t := by
        rw [prefixSites_succ ht_lt, inter_insert_of_not_mem hs₀]
      have hfilt_eq :
          T.filter (fun u => t ≤ ((rowMajor L).symm u).1) =
          T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1) := by
        ext u; simp only [mem_filter]
        constructor
        · rintro ⟨huT, hle⟩
          refine ⟨huT, ?_⟩
          rcases eq_or_lt_of_le hle with heq | hlt
          · exfalso
            have : u = s₀ := (Equiv.symm_apply_eq (rowMajor L)).mp (Fin.ext heq.symm)
            exact hs₀ (this ▸ huT)
          · exact hlt
        · rintro ⟨huT, hge⟩; exact ⟨huT, by omega⟩
      rw [← hsame, hfilt_eq]
      exact ih (t + 1) ht1 (by omega) x0


theorem law_sum_one (T : Finset (Site L)) (w : ℕ) : ∑ z, q.law T w z = 1 := by
  simpa [prefixSites_zero, agreeOn, law] using
    q.suffix_sum_one T w 0 (Nat.zero_le _) (fun _ => false)

/-- **Concrete instantiation of `FinalLayer.PrefixChange`** for every step `t < L * L`
of a normalized window rule. -/
theorem hybrid_prefixChange {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w t : ℕ) (ht : t < L * L) :
    PrefixChange (q.hybrid p T w t) (q.hybrid p T w (t + 1))
      (q.delta p T w (rowMajor L ⟨t, ht⟩)) := by
  let s₀ : Site L := rowMajor L ⟨t, ht⟩
  by_cases hs₀ : s₀ ∈ T
  · right
    have hins : T ∩ prefixSites L (t + 1) = insert s₀ (T ∩ prefixSites L t) := by
      rw [prefixSites_succ ht, inter_insert_of_mem hs₀]
    have hnot : s₀ ∉ T ∩ prefixSites L t := by simp [prefixSites, s₀]
    have hpast : T ∩ pastOf s₀ = T ∩ prefixSites L t := by rw [pastOf_eq_prefixSites ht]
    have hwin_sub : retainedWindow T w s₀ ⊆ T ∩ prefixSites L t := by
      rw [← hpast]
      intro v hv; exact mem_inter.mpr ⟨(mem_inter.mp hv).1, windowOf_subset_pastOf w s₀ (mem_inter.mp hv).2⟩
    -- Index prefix configurations `y : ↥(T ∩ prefixSites L t) → Bool` via `Fintype.equivFin`
    let Pset := T ∩ prefixSites L t
    let Z := ↥Pset → Bool
    let eZ : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
    let rep (idx : Fin (Fintype.card Z)) : Site L → Bool := pad Pset (eZ idx)
    let μ (idx : Fin (Fintype.card Z)) : ℝ := marginalOn p Pset (rep idx)
    let a (idx : Fin (Fintype.card Z)) : ℝ := q.prob (retainedWindow T w s₀) s₀ (rep idx)
    let b (idx : Fin (Fintype.card Z)) : ℝ := condFalseOn p Pset s₀ (rep idx)
    let K (idx : Fin (Fintype.card Z)) (bitv : Bool) (z : ↥T → Bool) : ℝ :=
      if agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx) s₀ bitv) (pad T z) then
        ∏ s ∈ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1),
          q.kernel (retainedWindow T w s) s (pad T z) (pad T z s)
      else 0
    refine ⟨Fintype.card Z, μ, a, b, K, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx; exact marginalOn_nonneg hp _ _
    · intro idx
      refine ⟨fun bitv z => ?_, fun bitv => ?_⟩
      · unfold K; split_ifs
        · exact prod_nonneg fun s _ => q.kernel_nonneg _ _ _ _
        · exact le_rfl
      · unfold K; rw [← Finset.sum_filter]
        exact q.suffix_sum_one T w (t + 1) (Nat.succ_le_of_lt ht) (Function.update (rep idx) s₀ bitv)
    · -- Helper: characterize the unique `(idx, bitv)` matching a given `z : ↥T → Bool`
      funext z
      let x := pad T z
      let idx0 : Fin (Fintype.card Z) := eZ.symm (restrict Pset x)
      have huniq : ∀ idx bitv,
          agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx) s₀ bitv) x ↔
            idx = idx0 ∧ bitv = x s₀ := by
        intro idx bitv
        constructor
        · intro hag
          have hbit : bitv = x s₀ := by
            have := hag s₀ (by rw [hins]; exact mem_insert_self _ _)
            simpa using this.symm
          have hidx : eZ idx = restrict Pset x := by
            funext v
            have hvne : v.1 ≠ s₀ := fun h => hnot (h ▸ v.2)
            have := hag v.1 (by rw [hins]; exact mem_insert_of_mem v.2)
            rw [Function.update_of_ne hvne] at this
            simpa [rep, pad, restrict, v.2] using this.symm
          exact ⟨(Equiv.apply_eq_iff_eq_symm_apply eZ).mp hidx, hbit⟩
        · rintro ⟨rfl, rfl⟩ v hv
          rw [hins, mem_insert] at hv
          rcases hv with rfl | hv'
          · simp
          · have hvne : v ≠ s₀ := fun h => hnot (h ▸ hv')
            rw [Function.update_of_ne hvne]
            have hvp : v ∈ Pset := hv'
            simp [rep, idx0, pad, restrict, hvp]
      have hag0 : agreeOn Pset (rep idx0) x := by
        intro v hv; simp [rep, idx0, pad, restrict, hv]
      have hwin0 : agreeOn (retainedWindow T w s₀) (rep idx0) x :=
        fun v hv => hag0 v (hwin_sub hv)
      -- Split `q.hybrid p T w t z` into `< t`, `= t`, `≥ t + 1`
      have hT_split : T = insert s₀ (Pset ∪ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1)) := by
        ext u; simp only [mem_insert, mem_union, mem_inter, mem_filter, Pset, prefixSites, mem_univ, true_and]
        constructor
        · intro huT
          rcases lt_trichotomy ((rowMajor L).symm u).1 t with h1 | h2 | h3
          · exact Or.inr (Or.inl ⟨huT, h1⟩)
          · left; exact (Equiv.symm_apply_eq (rowMajor L)).mp (Fin.ext h2)
          · exact Or.inr (Or.inr ⟨huT, h3⟩)
        · rintro (rfl | ⟨huT, _⟩ | ⟨huT, _⟩) <;> assumption
      have hs₀_notU : s₀ ∉ Pset ∪ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1) := by
        simp [Pset, prefixSites, s₀]
      have hdj_PU : Disjoint Pset (T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Pset, prefixSites, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
      simp only [push]
      rw [Finset.sum_eq_single idx0]
      · rw [Finset.sum_eq_single (x s₀)]
        · have hm0 : agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx0) s₀ (x s₀)) x :=
            (huniq idx0 (x s₀)).mpr ⟨rfl, rfl⟩
          simp only [K, μ, a]
          rw [if_pos (show agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx0) s₀ (x s₀)) (pad T z) from hm0)]
          rw [marginalOn_congr hag0, ← exact_prefix_prod hp hsum T t (Nat.le_of_lt ht) x,
              q.congr hwin0]
          unfold hybrid
          rw [Finset.prod_congr hT_split (fun _ _ => rfl), prod_insert hs₀_notU, prod_union hdj_PU]
          rw [if_neg (by simp [s₀])]
          have hlt_eq :
              (∏ s ∈ Pset, if ((rowMajor L).symm s).1 < t then
                condBitOn p (T ∩ pastOf s) s x (x s)
              else q.kernel (retainedWindow T w s) s x (x s)) =
              ∏ s ∈ Pset, condBitOn p (T ∩ pastOf s) s x (x s) := by
            apply prod_congr rfl; intro s hs
            have h1 : ((rowMajor L).symm s).1 < t := by simpa [Pset, prefixSites] using (mem_inter.mp hs).2
            rw [if_pos h1]
          have hge_eq :
              (∏ s ∈ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1),
                if ((rowMajor L).symm s).1 < t then
                  condBitOn p (T ∩ pastOf s) s x (x s)
                else q.kernel (retainedWindow T w s) s x (x s)) =
              ∏ s ∈ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1),
                q.kernel (retainedWindow T w s) s x (x s) := by
            apply prod_congr rfl; intro s hs
            have h1 := (mem_filter.mp hs).2
            rw [if_neg (by omega)]
          rw [hlt_eq, hge_eq]
          simp only [condBitOn, kernel, x, Pset]
          ring
        · intro bitv _ hne
          have hneg : ¬ agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx0) s₀ bitv) x :=
            fun h => hne ((huniq idx0 bitv).mp h).2
          simp [K, x, if_neg hneg]
        · intro h; exact absurd (mem_univ _) h
      · intro idx _ hne
        have hz0 : ∑ bitv : Bool, bit (a idx) bitv * K idx bitv z = 0 :=
          sum_eq_zero fun bitv _ => by
            have hneg : ¬ agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx) s₀ bitv) x :=
              fun h => hne ((huniq idx bitv).mp h).1
            simp [K, x, if_neg hneg]
        rw [hz0, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · -- Same calculation for `q.hybrid p T w (t + 1)` with `b idx`
      funext z
      let x := pad T z
      let idx0 : Fin (Fintype.card Z) := eZ.symm (restrict Pset x)
      have huniq : ∀ idx bitv,
          agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx) s₀ bitv) x ↔
            idx = idx0 ∧ bitv = x s₀ := by
        intro idx bitv
        constructor
        · intro hag
          have hbit : bitv = x s₀ := by
            have := hag s₀ (by rw [hins]; exact mem_insert_self _ _)
            simpa using this.symm
          have hidx : eZ idx = restrict Pset x := by
            funext v
            have hvne : v.1 ≠ s₀ := fun h => hnot (h ▸ v.2)
            have := hag v.1 (by rw [hins]; exact mem_insert_of_mem v.2)
            rw [Function.update_of_ne hvne] at this
            simpa [rep, pad, restrict, v.2] using this.symm
          exact ⟨(Equiv.apply_eq_iff_eq_symm_apply eZ).mp hidx, hbit⟩
        · rintro ⟨rfl, rfl⟩ v hv
          rw [hins, mem_insert] at hv
          rcases hv with rfl | hv'
          · simp
          · have hvne : v ≠ s₀ := fun h => hnot (h ▸ hv')
            rw [Function.update_of_ne hvne]
            have hvp : v ∈ Pset := hv'
            simp [rep, idx0, pad, restrict, hvp]
      have hag0 : agreeOn Pset (rep idx0) x := by
        intro v hv; simp [rep, idx0, pad, restrict, hv]
      have hT_split : T = insert s₀ (Pset ∪ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1)) := by
        ext u; simp only [mem_insert, mem_union, mem_inter, mem_filter, Pset, prefixSites, mem_univ, true_and]
        constructor
        · intro huT
          rcases lt_trichotomy ((rowMajor L).symm u).1 t with h1 | h2 | h3
          · exact Or.inr (Or.inl ⟨huT, h1⟩)
          · left; exact (Equiv.symm_apply_eq (rowMajor L)).mp (Fin.ext h2)
          · exact Or.inr (Or.inr ⟨huT, h3⟩)
        · rintro (rfl | ⟨huT, _⟩ | ⟨huT, _⟩) <;> assumption
      have hs₀_notU : s₀ ∉ Pset ∪ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1) := by
        simp [Pset, prefixSites, s₀]
      have hdj_PU : Disjoint Pset (T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Pset, prefixSites, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
      simp only [push]
      rw [Finset.sum_eq_single idx0]
      · rw [Finset.sum_eq_single (x s₀)]
        · have hm0 : agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx0) s₀ (x s₀)) x :=
            (huniq idx0 (x s₀)).mpr ⟨rfl, rfl⟩
          simp only [K, μ, b]
          rw [if_pos (show agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx0) s₀ (x s₀)) (pad T z) from hm0)]
          rw [marginalOn_congr hag0, ← exact_prefix_prod hp hsum T t (Nat.le_of_lt ht) x,
              condFalseOn_congr hag0]
          unfold hybrid
          rw [Finset.prod_congr hT_split (fun _ _ => rfl), prod_insert hs₀_notU, prod_union hdj_PU]
          rw [if_pos (by simp [s₀]), hpast]
          have hlt_eq :
              (∏ s ∈ Pset, if ((rowMajor L).symm s).1 < t + 1 then
                condBitOn p (T ∩ pastOf s) s x (x s)
              else q.kernel (retainedWindow T w s) s x (x s)) =
              ∏ s ∈ Pset, condBitOn p (T ∩ pastOf s) s x (x s) := by
            apply prod_congr rfl; intro s hs
            have h1 : ((rowMajor L).symm s).1 < t := by simpa [Pset, prefixSites] using (mem_inter.mp hs).2
            rw [if_pos (by omega)]
          have hge_eq :
              (∏ s ∈ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1),
                if ((rowMajor L).symm s).1 < t + 1 then
                  condBitOn p (T ∩ pastOf s) s x (x s)
                else q.kernel (retainedWindow T w s) s x (x s)) =
              ∏ s ∈ T.filter (fun u => t + 1 ≤ ((rowMajor L).symm u).1),
                q.kernel (retainedWindow T w s) s x (x s) := by
            apply prod_congr rfl; intro s hs
            have h1 := (mem_filter.mp hs).2
            rw [if_neg (by omega)]
          rw [hlt_eq, hge_eq]
          simp only [condBitOn, kernel, x, Pset]
          ring
        · intro bitv _ hne
          have hneg : ¬ agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx0) s₀ bitv) x :=
            fun h => hne ((huniq idx0 bitv).mp h).2
          simp [K, x, if_neg hneg]
        · intro h; exact absurd (mem_univ _) h
      · intro idx _ hne
        have hz0 : ∑ bitv : Bool, bit (b idx) bitv * K idx bitv z = 0 :=
          sum_eq_zero fun bitv _ => by
            have hneg : ¬ agreeOn (T ∩ prefixSites L (t + 1)) (Function.update (rep idx) s₀ bitv) x :=
              fun h => hne ((huniq idx bitv).mp h).1
            simp [K, x, if_neg hneg]
        rw [hz0, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · -- `q.delta p T w s₀ = ∑ idx, μ idx * |(2 * a idx - 1) - (2 * b idx - 1)|`
      unfold delta
      rw [if_pos hs₀, hpast]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Site L → Bool => eZ.symm (restrict Pset x))
        (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro idx _
      have hfilt_eq :
          univ.filter (fun x : Site L → Bool => eZ.symm (restrict Pset x) = idx) =
          univ.filter (agreeOn Pset (rep idx)) := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        rw [Equiv.symm_apply_eq]
        constructor
        · intro h v hv; have := congrFun h ⟨v, hv⟩; simpa [rep, pad, restrict, hv] using this
        · intro h; funext v; have := h v.1 v.2; simpa [rep, pad, restrict, v.2] using this
      rw [hfilt_eq]
      have hconst : ∀ x ∈ univ.filter (agreeOn Pset (rep idx)),
          p x * |condSpinOn p Pset s₀ x - (2 * q.prob (retainedWindow T w s₀) s₀ x - 1)| =
          p x * |(2 * a idx - 1) - (2 * b idx - 1)| := by
        intro x hx
        have hxa : agreeOn Pset (rep idx) x := (mem_filter.mp hx).2
        have hxw : agreeOn (retainedWindow T w s₀) (rep idx) x := fun v hv => hxa v (hwin_sub hv)
        rw [← condSpinOn_congr hxa, ← q.congr hxw, abs_sub_comm]
        rfl
      rw [sum_congr rfl hconst, ← Finset.sum_mul]
      rfl
  · left
    constructor
    · funext z
      unfold hybrid
      apply prod_congr rfl
      intro s hs
      have hne : ((rowMajor L).symm s).1 ≠ t := by
        intro heq
        have : s = s₀ := (Equiv.symm_apply_eq (rowMajor L)).mp (Fin.ext heq)
        exact hs₀ (this ▸ hs)
      have hiff : ((rowMajor L).symm s).1 < t ↔ ((rowMajor L).symm s).1 < t + 1 := by omega
      simp [hiff]
    · unfold delta; rw [if_neg hs₀]

/-- **Concrete Hybrid TV Bound (SM Eq. S1)** for any window rule
`q.law T w` on any probability distribution `p` (in particular `circuitBorn L d U`). -/
theorem law_tv_bound {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤ (∑ i : Site L, q.delta p T w i) / 2 := by
  have hhyb := tv_hybrid (q.hybrid p T w)
    (fun t => if h : t < L * L then q.delta p T w (rowMajor L ⟨t, h⟩) else 0) (L * L)
    (fun t ht => by
      dsimp only
      rw [dif_pos ht]
      exact prefix_change (q.hybrid_prefixChange hp hsum T w t ht))
  rw [hybrid_zero, hybrid_full q hp hsum] at hhyb
  have hsymm : tv (marginalDist p T) (q.law T w) = tv (q.law T w) (marginalDist p T) := by
    unfold tv; congr 1; apply sum_congr rfl; intro x _; exact abs_sub_comm _ _
  rw [hsymm]
  apply hhyb.trans
  apply le_of_eq
  congr 1
  rw [← Equiv.sum_comp (rowMajor L), ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [dif_pos k.2]

end WindowRule

/-- **Concrete instantiation of `FinalLayer.PrefixChange`** for every step `t < L * L`
of the concrete sequential row sampler! -/
theorem hybridDist_prefixChange {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w t : ℕ) (ht : t < L * L) :
    PrefixChange (hybridDist p T w t) (hybridDist p T w (t + 1))
      (deltaSite p T w (rowMajor L ⟨t, ht⟩)) :=
  (WindowRule.exactRule hp).hybrid_prefixChange hp hsum T w t ht

/-- **Concrete Hybrid TV Bound (SM Eq. S1)** for the actual sequential row sampler
`rowSampler p T w` on any probability distribution `p` (in particular `circuitBorn L d U`). -/
theorem rowSampler_tv_bound {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (rowSampler p T w) ≤ (∑ i : Site L, deltaSite p T w i) / 2 :=
  (WindowRule.exactRule hp).law_tv_bound hp hsum T w

/-! ## 4. Signed Residual Table `h(b, y)` (Eq. 10 / S38–S39) and Monotonicity -/

/-- Combine a `B`-string and a disjoint `C`-string into a full bitstring `V → Bool`. -/
def padPair (B C : Finset V) (b : ↥B → Bool) (c : ↥C → Bool) : V → Bool :=
  fun v =>
    if hB : v ∈ B then b ⟨v, hB⟩
    else if hC : v ∈ C then c ⟨v, hC⟩
    else false

/-- Concrete signed residual table `h(b, y) = ∑_{s = ±1} (s - a(b)) p(s, b, y)` (Eq. 10). -/
def residualTable (p : (V → Bool) → ℝ) (B Y : Finset V) (i : V)
    (b : ↥B → Bool) (y : ↥Y → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun z : V → Bool => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
    (signBit (x i) - condSpinOn p B i (pad B b)) * p x

/-- Marginalization operator `T_E h` summing out `E ⊆ Y` (Eq. S38). -/
def sumOut {B Y : Finset V} (E : Finset V)
    (h : (↥B → Bool) → (↥Y → Bool) → ℝ)
    (b : ↥B → Bool) (y' : ↥(Y \ E) → Bool) : ℝ :=
  ∑ y ∈ univ.filter (fun w : ↥Y → Bool => ∀ v : ↥(Y \ E), w ⟨v.1, sdiff_subset v.2⟩ = y' v),
    h b y

/-- Counting-measure `ℓ¹` norm `‖g‖₁ = ∑ b, ∑ y, |g b y|`. -/
def residualNorm {α β : Type} [Fintype α] [Fintype β] (g : α → β → ℝ) : ℝ :=
  ∑ a, ∑ b, |g a b|

/-- Exact identity `(T_E h)(b, y') = residualTable p B (Y \ E) i b y'` (Eq. S38). -/
theorem sumOut_residualTable (p : (V → Bool) → ℝ) (B Y E : Finset V) (i : V)
    (b : ↥B → Bool) (y' : ↥(Y \ E) → Bool) :
    sumOut E (residualTable p B Y i) b y' = residualTable p B (Y \ E) i b y' := by
  unfold sumOut residualTable
  rw [← Finset.sum_biUnion]
  · apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨y, hy, hxb, hxy⟩
      refine ⟨hxb, fun v hv => ?_⟩
      have h1 := hxy v (sdiff_subset hv)
      have h2 := hy ⟨v, hv⟩
      simpa [pad, hv, sdiff_subset hv, h2] using h1
    · rintro ⟨hxb, hxy'⟩
      refine ⟨restrict Y x, ?_, hxb, fun v hv => by simp [pad, restrict, hv]⟩
      intro v
      have := hxy' v.1 v.2
      simpa [pad, restrict, v.2] using this
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    apply hne
    funext v
    have e1 := (mem_filter.mp h1).2.2 v.1 v.2
    have e2 := (mem_filter.mp h2).2.2 v.1 v.2
    simp only [pad, v.2, ↓reduceDIte] at e1 e2
    exact e1.symm.trans e2

omit [Fintype V] in
/-- Exact monotonicity `E ⊆ E' → ‖T_{E'} h‖₁ ≤ ‖T_E h‖₁` (SM Eq. S39). -/
theorem residual_monotone {B Y E E' : Finset V} (hEE' : E ⊆ E')
    (h : (↥B → Bool) → (↥Y → Bool) → ℝ) :
    residualNorm (sumOut E' h) ≤ residualNorm (sumOut E h) := by
  unfold residualNorm
  apply sum_le_sum
  intro b _
  have hsub : Y \ E' ⊆ Y \ E := sdiff_subset_sdiff Subset.rfl hEE'
  let proj : (↥(Y \ E) → Bool) → (↥(Y \ E') → Bool) := fun w v => w ⟨v.1, hsub v.2⟩
  have hcollapse : ∀ y'' : ↥(Y \ E') → Bool,
      sumOut E' h b y'' =
      ∑ y' ∈ univ.filter (fun w => proj w = y''), sumOut E h b y' := by
    intro y''
    unfold sumOut
    rw [← Finset.sum_biUnion]
    · apply sum_congr _ (fun _ _ => rfl)
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hw
        refine ⟨fun v => w ⟨v.1, sdiff_subset v.2⟩, ?_, fun _ => rfl⟩
        funext v; exact hw v
      · rintro ⟨y', hy', hw⟩ v
        rw [← hy']; exact hw ⟨v.1, hsub v.2⟩
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h1 h2
      apply hne; funext v
      exact ((mem_filter.mp h1).2 v).symm.trans ((mem_filter.mp h2).2 v)
  calc ∑ y'' : ↥(Y \ E') → Bool, |sumOut E' h b y''|
      = ∑ y'' : ↥(Y \ E') → Bool, |∑ y' ∈ univ.filter (fun w => proj w = y''), sumOut E h b y'| :=
          sum_congr rfl fun y'' _ => by rw [hcollapse y'']
    _ ≤ ∑ y'' : ↥(Y \ E') → Bool, ∑ y' ∈ univ.filter (fun w => proj w = y''), |sumOut E h b y'| :=
          sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ y' : ↥(Y \ E) → Bool, |sumOut E h b y'| :=
          Finset.sum_fiberwise univ proj (fun y' => |sumOut E h b y'|)

/-- Exact identity `‖residualTable p B C i‖₁ = ∑ x, p x * |E[X_i | X_{B ∪ C}] - E[X_i | X_B]|`
(SM Eq. S39) for disjoint `B` and `C`. -/
theorem residualNorm_eq_prediction_diff {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {B C : Finset V} (hBC : Disjoint B C) (i : V) :
    residualNorm (residualTable p B C i) =
    ∑ x : V → Bool, p x * |condSpinOn p (B ∪ C) i x - condSpinOn p B i x| := by
  -- Group RHS by `(restrict B x, restrict C x)`
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : V → Bool => (restrict B x, restrict C x)) (fun _ _ => mem_univ _),
    Fintype.sum_prod_type]
  unfold residualNorm
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  let x0 := padPair B C b c
  have hfilt :
      univ.filter (fun x : V → Bool => (restrict B x, restrict C x) = (b, c)) =
      univ.filter (agreeOn (B ∪ C) x0) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, agreeOn, mem_union]
    constructor
    · rintro ⟨hb, hc⟩ v (hvB | hvC)
      · have := congrFun hb ⟨v, hvB⟩; simpa [x0, padPair, restrict, hvB] using this
      · have hvnot : v ∉ B := Finset.disjoint_right.mp hBC hvC
        have := congrFun hc ⟨v, hvC⟩; simpa [x0, padPair, restrict, hvnot, hvC] using this
    · intro h
      refine ⟨funext fun v => ?_, funext fun v => ?_⟩
      · have := h v.1 (Or.inl v.2); simpa [x0, padPair, restrict, v.2] using this
      · have hvnot : v.1 ∉ B := Finset.disjoint_right.mp hBC v.2
        have := h v.1 (Or.inr v.2); simpa [x0, padPair, restrict, hvnot, v.2] using this
  have hfilt_tab :
      univ.filter (fun z : V → Bool => agreeOn B (pad B b) z ∧ agreeOn C (pad C c) z) =
      univ.filter (agreeOn (B ∪ C) x0) := by
    ext x; simp only [mem_filter, mem_univ, true_and, agreeOn, mem_union]
    constructor
    · rintro ⟨hb, hc⟩ v (hvB | hvC)
      · simpa [x0, padPair, pad, hvB] using hb v hvB
      · have hvnot : v ∉ B := Finset.disjoint_right.mp hBC hvC
        simpa [x0, padPair, pad, hvnot, hvC] using hc v hvC
    · intro h
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simpa [x0, padPair, pad, hv] using h v (Or.inl hv)
      · have hvnot : v ∉ B := Finset.disjoint_right.mp hBC hv
        simpa [x0, padPair, pad, hvnot, hv] using h v (Or.inr hv)
  have hBx0 : agreeOn B (pad B b) x0 := fun v hv => by simp [x0, padPair, pad, hv]
  have htab : residualTable p B C i b c =
      marginalOn p (B ∪ C) x0 * (condSpinOn p (B ∪ C) i x0 - condSpinOn p B i x0) := by
    unfold residualTable
    rw [hfilt_tab, condSpinOn_congr hBx0]
    have hsum_sign :
        (∑ x ∈ univ.filter (agreeOn (B ∪ C) x0), signBit (x i) * p x) =
        marginalOn p (B ∪ C) x0 * condSpinOn p (B ∪ C) i x0 := by
      have hpart :
          univ.filter (agreeOn (B ∪ C) x0) =
          univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false) ∪
          univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = true) := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_union]; cases y i <;> tauto
      have hdj : Disjoint
          (univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false))
          (univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = true)) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact Bool.false_ne_true ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hm_eq : marginalOn p (B ∪ C) x0 =
          (∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false), p y) +
          (∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = true), p y) := by
        unfold marginalOn; rw [hpart, sum_union hdj]
      have hlhs :
          (∑ y ∈ univ.filter (agreeOn (B ∪ C) x0), signBit (y i) * p y) =
          (∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false), p y) -
          (∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = true), p y) := by
        rw [hpart, sum_union hdj, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1
        · apply sum_congr rfl; intro y hy; rw [(mem_filter.mp hy).2.2]; simp [signBit]
        · apply sum_congr rfl; intro y hy; rw [(mem_filter.mp hy).2.2]; simp [signBit]
      rw [hlhs]
      by_cases hm0 : marginalOn p (B ∪ C) x0 = 0
      · rw [hm0, zero_mul]
        have hf0 : 0 ≤ ∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false), p y :=
          sum_nonneg fun y _ => hp y
        have ht0 : 0 ≤ ∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = true), p y :=
          sum_nonneg fun y _ => hp y
        linarith
      · unfold condSpinOn condFalseOn; dsimp only; rw [if_neg hm0]
        have : marginalOn p (B ∪ C) x0 *
            (2 * ((∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false), p y) /
              marginalOn p (B ∪ C) x0) - 1) =
            2 * (∑ y ∈ univ.filter (fun y => agreeOn (B ∪ C) x0 y ∧ y i = false), p y) -
            marginalOn p (B ∪ C) x0 := by
          rw [mul_sub, mul_one, ← mul_assoc, mul_comm (marginalOn p (B ∪ C) x0) 2, mul_assoc,
              mul_div_cancel₀ _ hm0]
        rw [this, hm_eq]; ring
    calc ∑ x ∈ univ.filter (agreeOn (B ∪ C) x0), (signBit (x i) - condSpinOn p B i x0) * p x
        = (∑ x ∈ univ.filter (agreeOn (B ∪ C) x0), signBit (x i) * p x) -
          (∑ x ∈ univ.filter (agreeOn (B ∪ C) x0), condSpinOn p B i x0 * p x) := by
            rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _; ring
      _ = marginalOn p (B ∪ C) x0 * condSpinOn p (B ∪ C) i x0 -
          condSpinOn p B i x0 * marginalOn p (B ∪ C) x0 := by
            rw [hsum_sign, ← Finset.mul_sum]; rfl
      _ = marginalOn p (B ∪ C) x0 * (condSpinOn p (B ∪ C) i x0 - condSpinOn p B i x0) := by ring
  rw [hfilt, htab, abs_mul, abs_of_nonneg (marginalOn_nonneg hp _ _)]
  have hconst : ∀ x ∈ univ.filter (agreeOn (B ∪ C) x0),
      p x * |condSpinOn p (B ∪ C) i x - condSpinOn p B i x| =
      p x * |condSpinOn p (B ∪ C) i x0 - condSpinOn p B i x0| := by
    intro x hx
    have hxa : agreeOn (B ∪ C) x0 x := (mem_filter.mp hx).2
    have hxb : agreeOn B x0 x := fun v hv => hxa v (subset_union_left hv)
    rw [← condSpinOn_congr hxa, ← condSpinOn_congr hxb]
  rw [sum_congr rfl hconst, ← Finset.sum_mul]
  rfl

/-- Exact equality `deltaSite p T w i = ‖T_{oldOf w i \ T} h‖₁` for every retained site `i ∈ T`
(SM Eq. S39)! -/
theorem deltaSite_eq_residual_norm {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (T : Finset (Site L)) (w : ℕ) {i : Site L} (hi : i ∈ T) :
    deltaSite p T w i =
    residualNorm (sumOut (oldOf w i \ T) (residualTable p (retainedWindow T w i) (oldOf w i) i)) := by
  have hfun : sumOut (oldOf w i \ T) (residualTable p (retainedWindow T w i) (oldOf w i) i) =
      residualTable p (retainedWindow T w i) (oldOf w i \ (oldOf w i \ T)) i :=
    funext fun b => funext fun y' => sumOut_residualTable p _ _ _ _ b y'
  rw [hfun]
  have hC : oldOf w i \ (oldOf w i \ T) = retainedOld T w i := by
    ext v; simp only [mem_sdiff, retainedOld, mem_inter]; tauto
  have hdisj : Disjoint (retainedWindow T w i) (oldOf w i \ (oldOf w i \ T)) := by
    rw [hC, Finset.disjoint_left]
    intro v h1 h2
    simp only [retainedWindow, retainedOld, oldOf, mem_inter, mem_sdiff] at h1 h2
    exact h2.2.2 h1.2
  have hunion : retainedWindow T w i ∪ (oldOf w i \ (oldOf w i \ T)) = T ∩ pastOf i := by
    rw [hC]
    ext v
    simp only [retainedWindow, retainedOld, oldOf, mem_union, mem_inter, mem_sdiff]
    have hsub := windowOf_subset_pastOf w i
    constructor
    · rintro (⟨hT, hw⟩ | ⟨hT, hp, _⟩)
      · exact ⟨hT, hsub hw⟩
      · exact ⟨hT, hp⟩
    · rintro ⟨hT, hp⟩
      by_cases hw : v ∈ windowOf w i
      · exact Or.inl ⟨hT, hw⟩
      · exact Or.inr ⟨hT, hp, hw⟩
  rw [residualNorm_eq_prediction_diff hp hdisj i, hunion]
  unfold deltaSite
  rw [if_pos hi]

/-! ## 5. Concrete Revelation `FinalLayer.History` (SM Eq. S2–S3) -/

/-- Conditioning a function `X` on `maskView A` satisfies `FinalLayer.given`. -/
theorem given_condExp {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (A : Finset V) (X : (V → Bool) → ℝ) :
    let M : (V → Bool) → ℝ := fun x =>
      let m := marginalOn p A x
      if m = 0 then 0 else (∑ y ∈ univ.filter (agreeOn A x), p y * X y) / m
    given p (maskView A) X M := by
  intro M
  constructor
  · intro x y hxy
    have hag : agreeOn A y x := (maskView_eq_iff A y x).mp hxy
    have hfilt : univ.filter (agreeOn A x) = univ.filter (agreeOn A y) := by
      ext z; simp only [mem_filter, mem_univ, true_and, agreeOn]
      exact ⟨fun hz v hv => (hz v hv).trans (hag v hv),
             fun hz v hv => (hz v hv).trans (hag v hv).symm⟩
    simp only [M, marginalOn_congr (show agreeOn A y x from hag), hfilt]
  · intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (g := maskView A) (fun _ _ => mem_univ _)]
    apply sum_eq_zero
    intro mask _
    let S := univ.filter (fun x : V → Bool => maskView A x = mask)
    by_cases hne : S.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0m : maskView A x0 = mask := (mem_filter.mp hx0).2
      have hS_eq : S = univ.filter (agreeOn A x0) := by
        ext y; simp only [S, mem_filter, mem_univ, true_and, ← hx0m, maskView_eq_iff]
      have hconst_f : ∀ x ∈ S, f x = f x0 := fun x hx =>
        hf x x0 ((mem_filter.mp hx).2.trans hx0m.symm)
      have hconst_M : ∀ x ∈ S, M x = M x0 := by
        intro x hx
        have hag : agreeOn A x0 x := (maskView_eq_iff A x0 x).mp ((mem_filter.mp hx).2.trans hx0m.symm)
        have hfilt : univ.filter (agreeOn A x) = univ.filter (agreeOn A x0) := by
          ext z; simp only [mem_filter, mem_univ, true_and, agreeOn]
          exact ⟨fun hz v hv => (hz v hv).trans (hag v hv),
                 fun hz v hv => (hz v hv).trans (hag v hv).symm⟩
        simp only [M, ← marginalOn_congr hag, hfilt]
      have hrew : ∑ x ∈ S, p x * ((X x - M x) * f x) =
          f x0 * ((∑ x ∈ S, p x * X x) - M x0 * marginalOn p A x0) := by
        have h1 : ∑ x ∈ S, p x * ((X x - M x) * f x) =
            f x0 * ∑ x ∈ S, (p x * X x - M x0 * p x) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl; intro x hx
          rw [hconst_f x hx, hconst_M x hx]; ring
        rw [h1, sum_sub_distrib, ← Finset.mul_sum, hS_eq]
        rfl
      rw [hrew]
      by_cases hm : marginalOn p A x0 = 0
      · have hpx : ∀ x ∈ S, p x = 0 := fun x hx =>
          le_antisymm (by
            rw [hS_eq] at hx
            have hle := single_le_sum (fun y _ => hp y) hx
            linarith [show ∑ y ∈ univ.filter (agreeOn A x0), p y = 0 from hm]) (hp x)
        have hsum0 : ∑ x ∈ S, p x * X x = 0 := sum_eq_zero fun x hx => by rw [hpx x hx, zero_mul]
        rw [hm, mul_zero, hsum0, sub_zero, mul_zero]
      · have hMx0 : M x0 = (∑ y ∈ S, p y * X y) / marginalOn p A x0 := by
          simp only [M, if_neg hm, hS_eq]
        rw [hMx0, div_mul_cancel₀ _ hm, sub_self, mul_zero]
    · change ∑ x ∈ S, p x * ((X x - M x) * f x) = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]

/-- Concrete instantiation of `FinalLayer.History` revealing a list `seq : List V` one bit at a time! -/
theorem revelation_history {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (B : Finset V) (i : V) (seq : List V) :
    let Fset (k : ℕ) : Finset V := B ∪ (seq.take k).toFinset
    let F (k : ℕ) (x : V → Bool) : V → Option Bool := maskView (Fset k) x
    let X (x : V → Bool) : ℝ := signBit (x i)
    let M (k : ℕ) (x : V → Bool) : ℝ := condSpinOn p (Fset k) i x
    let Y (k : ℕ) (x : V → Bool) : ℝ :=
      if h : k < seq.length then signBit (x (seq.get ⟨k, h⟩)) else 1
    let C (k : ℕ) (x : V → Bool) : ℝ :=
      if h : k < seq.length then condCovOn p (Fset k) i (seq.get ⟨k, h⟩) x else 0
    History p X F M Y C seq.length := by
  intro Fset F X M Y C
  have hmean_given : ∀ k, given p (F k) X (M k) := by
    intro k
    have hg := given_condExp hp (Fset k) X
    constructor
    · intro x y hxy
      exact (condSpinOn_congr ((maskView_eq_iff (Fset k) y x).mp hxy)).symm
    · intro f hf
      rw [← hg.2 f hf]
      apply sum_congr rfl
      intro x _
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hpos : marginalOn p (Fset k) x ≠ 0 := by
          have hle : p x ≤ marginalOn p (Fset k) x :=
            single_le_sum (fun y _ => hp y) (mem_filter.mpr ⟨mem_univ x, fun _ _ => rfl⟩)
          have hpxp : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
          linarith
        have hMeq : M k x =
            (∑ y ∈ univ.filter (agreeOn (Fset k) x), p y * X y) / marginalOn p (Fset k) x := by
          have hpart :
              univ.filter (agreeOn (Fset k) x) =
              univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = false) ∪
              univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = true) := by
            ext y; simp only [mem_filter, mem_univ, true_and, mem_union]; cases y i <;> tauto
          have hdj : Disjoint
              (univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = false))
              (univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = true)) := by
            rw [Finset.disjoint_left]; intro y h1 h2
            exact Bool.false_ne_true ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
          have hm_eq : marginalOn p (Fset k) x =
              (∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = false), p y) +
              (∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = true), p y) := by
            unfold marginalOn; rw [hpart, sum_union hdj]
          have hnum :
              (∑ y ∈ univ.filter (agreeOn (Fset k) x), p y * X y) =
              2 * (∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = false), p y) -
              marginalOn p (Fset k) x := by
            rw [hpart, sum_union hdj, hm_eq]
            have hf' : ∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = false), p y * X y =
                ∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = false), p y :=
              sum_congr rfl fun y hy => by simp only [X]; rw [(mem_filter.mp hy).2.2]; simp [signBit]
            have ht' : ∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = true), p y * X y =
                -(∑ y ∈ univ.filter (fun y => agreeOn (Fset k) x y ∧ y i = true), p y) := by
              rw [← sum_neg_distrib]
              exact sum_congr rfl fun y hy => by simp only [X]; rw [(mem_filter.mp hy).2.2]; simp [signBit]
            rw [hf', ht']; ring
          simp only [M, condSpinOn, condFalseOn, if_neg hpos]
          rw [hnum, sub_div, div_self hpos, mul_div_assoc]
        dsimp only
        rw [if_neg hpos, hMeq]
  refine ⟨hp, ?_, fun k _ => hmean_given k, ?_⟩
  · intro k hk
    constructor
    · intro x
      simp only [Y, dif_pos hk]
      cases x (seq.get ⟨k, hk⟩) <;> simp [signBit]
    · intro x y
      rw [maskView_eq_iff, maskView_eq_iff]
      have htake : Fset (k + 1) = insert (seq.get ⟨k, hk⟩) (Fset k) := by
        unfold Fset
        rw [List.take_succ_eq_append_getElem hk, List.toFinset_append, List.toFinset_cons,
            List.toFinset_nil, insert_empty_eq]
        ext v; simp only [mem_union, mem_insert, List.mem_toFinset, mem_singleton]; tauto
      have hY_iff : Y k x = Y k y ↔ x (seq.get ⟨k, hk⟩) = y (seq.get ⟨k, hk⟩) := by
        simp only [Y, dif_pos hk, signBit]
        cases x (seq.get ⟨k, hk⟩) <;> cases y (seq.get ⟨k, hk⟩) <;> norm_num
      rw [htake, hY_iff]
      simp only [agreeOn, mem_insert]
      constructor
      · intro h
        exact ⟨fun v hv => h v (Or.inr hv), (h _ (Or.inl rfl))⟩
      · rintro ⟨h1, h2⟩ v (rfl | hv)
        · exact h2
        · exact h1 v hv
  · intro k hk
    have hg := given_condExp hp (Fset k) (fun x => (X x - M k x) * Y k x)
    constructor
    · intro x y hxy
      simp only [C, dif_pos hk]
      exact (condCovOn_congr ((maskView_eq_iff (Fset k) y x).mp hxy)).symm
    · intro f hf
      rw [← hg.2 f hf]
      apply sum_congr rfl
      intro x _
      have hCeq : C k x = (if marginalOn p (Fset k) x = 0 then 0 else
          (∑ y ∈ univ.filter (agreeOn (Fset k) x),
            p y * ((X y - M k y) * Y k y)) / marginalOn p (Fset k) x) := by
        simp only [C, dif_pos hk, condCovOn]
        split_ifs with hm0
        · rfl
        · congr 1
          apply sum_congr rfl
          intro y hy
          have hres : agreeOn (Fset k) x y := (mem_filter.mp hy).2
          simp only [X, M, Y, dif_pos hk, condSpinOn_congr hres]
      rw [hCeq]

/-- **Concrete Revelation Bound (SM Eq. S3):** summing `|condCovOn|` along any enumeration
of `retainedOld T w i` upper-bounds `deltaSite p T w i`! -/
theorem deltaSite_le_sum_cov {L : ℕ} {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (T : Finset (Site L)) (w : ℕ) {i : Site L} (hi : i ∈ T)
    (seq : List (Site L)) (hseq : seq.toFinset = retainedOld T w i) :
    let Fset (k : ℕ) : Finset (Site L) := retainedWindow T w i ∪ (seq.take k).toFinset
    deltaSite p T w i ≤
      ∑ k ∈ range seq.length,
        if h : k < seq.length then
          ∑ x : Site L → Bool, p x * |condCovOn p (Fset k) i (seq.get ⟨k, h⟩) x|
        else 0 := by
  intro Fset
  have hH := revelation_history hp (retainedWindow T w i) i seq
  have hrev := reveal_sequence hH
  have hF0 : Fset 0 = retainedWindow T w i := by simp [Fset]
  have hFm : Fset seq.length = T ∩ pastOf i := by
    simp only [Fset, List.take_length, hseq]
    ext v
    simp only [retainedWindow, retainedOld, oldOf, mem_union, mem_inter, mem_sdiff]
    have hsub := windowOf_subset_pastOf w i
    constructor
    · rintro (⟨hT, hw⟩ | ⟨hT, hp, _⟩)
      · exact ⟨hT, hsub hw⟩
      · exact ⟨hT, hp⟩
    · rintro ⟨hT, hp⟩
      by_cases hw : v ∈ windowOf w i
      · exact Or.inl ⟨hT, hw⟩
      · exact Or.inr ⟨hT, hp, hw⟩
  unfold deltaSite
  rw [if_pos hi, ← hFm]
  have h0' : (∑ x : Site L → Bool,
      p x * |condSpinOn p (Fset seq.length) i x - condSpinOn p (retainedWindow T w i) i x|) =
      ∑ x : Site L → Bool,
        p x * |condSpinOn p (Fset seq.length) i x - condSpinOn p (Fset 0) i x| := by
    rw [hF0]
  rw [h0']
  apply hrev.trans
  apply le_of_eq
  apply sum_congr rfl
  intro k hk
  have hk' : k < seq.length := mem_range.mp hk
  rw [dif_pos hk']
  apply sum_congr rfl
  intro x _
  simp only [dif_pos hk', Fset]

end
end Paper.Seeded.Sampler
