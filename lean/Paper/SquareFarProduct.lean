import Paper.SquareFarDepol
import Paper.LightCone

/-!
# Marginalization and separated outcomes

The product law on a separated set follows by Boolean Walsh inversion.
No independence of the gates is used for this fixed-circuit result.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.Sampler
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def uniform (V : Type) [Fintype V] : (V → Bool) → ℝ :=
  fun _ => (1 / 2 : ℝ) ^ Fintype.card V

theorem uniform_sum (V : Type) [Fintype V] [DecidableEq V] : ∑ x, uniform V x = 1 := by
  rw [show uniform V = fun _ : V → Bool => ∏ _ : V, (1/2 : ℝ) by
    funext _; simp [uniform]]
  rw [← Fintype.prod_sum (fun (_ : V) (_ : Bool) => (1/2 : ℝ))]
  norm_num

theorem marginal_push (p : (V → Bool) → ℝ) (T : Finset V) :
    marginalDist p T = push p (fun x z => if Paper.Sampler.restrict T x = z then 1 else 0) := by
  funext z
  unfold marginalDist marginalOn push
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  have h : agreeOn T (pad T z) x ↔ Paper.Sampler.restrict T x = z := by
    rw [agreeOn_pad_iff Subset.rfl]
    exact funext_iff.symm
  simp [h]

theorem marginal_tv (p q : (V → Bool) → ℝ) (T : Finset V) :
    tv (marginalDist p T) (marginalDist q T) ≤ tv p q := by
  rw [marginal_push, marginal_push]
  apply tv_push
  constructor
  · intro x z
    dsimp only
    split <;> norm_num
  · intro x
    simp

theorem marginal_expect (p : (V → Bool) → ℝ) (T : Finset V) (f : (↥T → Bool) → ℝ) :
    ∑ z, marginalDist p T z * f z = ∑ x, p x * f (Paper.Sampler.restrict T x) := by
  rw [marginal_push]
  unfold push
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

theorem marginal_sum {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1) (T : Finset V) :
    ∑ z, marginalDist p T z = 1 := by
  simpa [hs] using marginal_expect p T (fun _ => 1)

/-- Restricting a product law restricts its factors. -/
theorem marginal_product (f : V → Bool → ℝ) (hf : ∀ v, ∑ b, f v b = 1) (T : Finset V)
    (z : ↥T → Bool) :
    marginalDist (fun x => ∏ v, f v (x v)) T z = ∏ v : ↥T, f v.val (z v) := by
  let g (v : V) (b : Bool) := f v b *
    (if v ∈ T then (if b = pad T z v then (1 : ℝ) else 0) else 1)
  have hg (v : V) : ∑ b, g v b = if v ∈ T then f v (pad T z v) else 1 := by
    by_cases hv : v ∈ T
    · simp [g, hv]
    · simpa [g, hv] using hf v
  rw [marginal_push, push]
  calc
    _ = ∑ x : V → Bool, ∏ v, g v (x v) := by
      apply sum_congr rfl
      intro x _
      unfold g
      rw [prod_mul_distrib, prod_ite_mem, univ_inter]
      congr 1
      by_cases hx : Paper.Sampler.restrict T x = z
      · rw [if_pos hx]
        symm
        apply prod_eq_one
        intro v hv
        have he : x v = pad T z v := by simpa [pad, hv, Paper.Sampler.restrict] using congrFun hx ⟨v,hv⟩
        exact if_pos he
      · rw [if_neg hx]
        obtain ⟨v,hv⟩ := Function.ne_iff.mp hx
        have he : x v.val ≠ pad T z v.val := by simpa [pad, v.property, Paper.Sampler.restrict] using hv
        exact (prod_eq_zero v.property (if_neg he)).symm
    _ = ∏ v : ↥T, f v.val (z v) := by
      rw [← Fintype.prod_sum g]
      simp_rw [hg]
      rw [prod_ite_mem, univ_inter, ← prod_coe_sort]
      exact prod_congr rfl fun v _ => by simp [pad, v.property]

theorem marginal_uniform (T : Finset V) :
    marginalDist (uniform V) T = uniform ↥T := by
  funext z
  unfold uniform
  simpa using marginal_product (fun (_ : V) (_ : Bool) => (1/2 : ℝ))
    (by intro v; norm_num) T z

theorem marginal_depol (γ : ℝ) (p : (V → Bool) → ℝ) (T : Finset V) :
    marginalDist (depol γ p) T = depol γ (marginalDist p T) := by
  funext z
  have hs (x : V → Bool) (v : V) : ∑ b, depBit γ (x v) b = 1 := by
    cases x v <;> simp [Fintype.sum_bool, depBit_eq]
  conv_rhs => unfold depol push
  rw [marginal_expect, marginal_push, push]
  unfold depol push
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  have he := marginal_product (fun v b => depBit γ (x v) b) (hs x) T z
  rw [marginal_push, push] at he
  exact he

/-- The actual probability of outcome b at v. -/
def single (p : (V → Bool) → ℝ) (v : V) (b : Bool) : ℝ :=
  ∑ x, p x * (if x v = b then 1 else 0)

theorem single_nonneg {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (v : V) (b : Bool) :
    0 ≤ single p v b :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (by split <;> norm_num)

theorem single_sum {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1) (v : V) :
    ∑ b, single p v b = 1 := by
  unfold single
  rw [sum_comm]
  simp [hs]

theorem single_walsh {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1) (v : V) (b : Bool) :
    2 * single p v b = 1 + walsh p {v} * signBit b := by
  unfold single walsh
  rw [← hs, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases b <;> cases hx : x v <;> simp [character, signBit, hx, hs] <;> ring

theorem single_depol {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1)
    (γ : ℝ) (v : V) (b : Bool) :
    single (depol γ p) v b = (1 - γ) * single p v b + γ / 2 := by
  let T : Finset V := {v}
  let z : ↥T → Bool := fun _ => b
  have hsingle (q : (V → Bool) → ℝ) : single q v b = marginalDist q T z := by
    rw [marginal_push, push]
    apply sum_congr rfl
    intro x _
    have he : Paper.Sampler.restrict T x = z ↔ x v = b := by
      simp [funext_iff, Paper.Sampler.restrict, T, z]
    simp only [he]
  rw [hsingle, marginal_depol, depol, push, marginal_expect]
  unfold single
  conv_rhs => rhs; rw [← one_mul (γ / 2), ← hs]
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change p x * (∏ i : ↥T, depBit γ (x i.val) b) = _
  rw [prod_coe_sort T (fun i => depBit γ (x i) b)]
  simp only [T, prod_singleton, depBit_eq]
  split <;> ring

theorem walsh_marginal (p : (V → Bool) → ℝ) (T : Finset V) (S : Finset ↥T) :
    walsh (marginalDist p T) S = walsh p (S.image Subtype.val) := by
  unfold walsh
  rw [marginal_expect]
  apply sum_congr rfl
  intro x _
  rw [character, character, prod_image (fun _ _ _ _ h => Subtype.ext h)]
  rfl

/-- Inversion of a multiplicative moment table. -/
theorem marginal_of_moments {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1)
    (T : Finset V)
    (hm : ∀ A ⊆ T, walsh p A = ∏ i ∈ A, walsh p {i}) (z : ↥T → Bool) :
    marginalDist p T z = ∏ i : ↥T, single p i.val (z i) := by
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card ↥T ≠ 0 by positivity)
  rw [← walsh_invert, ← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
  simp_rw [single_walsh hs]
  rw [prod_one_add, powerset_univ]
  apply sum_congr rfl
  intro S _
  rw [signedWalsh, walsh_marginal, hm _ (by
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp hi
    exact v.property), prod_image (fun _ _ _ _ h => Subtype.ext h), prod_mul_distrib]
  rfl

variable {L d : ℕ}

/-- Pairwise separation in the physical lattice. -/
def Separated (d : ℕ) (J : Finset (Site L)) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 2*d < gridDist i j

theorem separated_moments (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    {J : Finset (Site L)} (hj : Separated d J) (A : Finset (Site L)) (ha : A ⊆ J) :
    walsh (circuitBorn L d U) A = ∏ i ∈ A, walsh (circuitBorn L d U) {i} := by
  induction A using Finset.induction_on with
  | empty => simp [walsh, character, circuitBorn_sum]
  | @insert i A hi ih =>
    obtain ⟨hiJ,hA⟩ := insert_subset_iff.mp ha
    rw [prod_insert hi, ← ih hA, show insert i A = {i} ∪ A by ext; simp]
    apply circuit_light_cone_factorization
    intro j hj' k hk
    obtain rfl := mem_singleton.mp hj'
    exact hj _ hiJ _ (hA hk) (fun e => hi (e ▸ hk))

theorem separated_marginal (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    {J : Finset (Site L)} (hj : Separated d J) (z : ↥J → Bool) :
    marginalDist (circuitBorn L d U) J z = ∏ i : ↥J, single (circuitBorn L d U) i.val (z i) :=
  marginal_of_moments (circuitBorn_sum L d U) J (separated_moments U hj) z

/-- Independent local replacement preserves the product law on separated sites. -/
theorem separated_noisy_marginal (γ : ℝ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    {J : Finset (Site L)} (hj : Separated d J) (z : ↥J → Bool) :
    marginalDist (depol γ (circuitBorn L d U)) J z =
      ∏ i : ↥J, single (depol γ (circuitBorn L d U)) i.val (z i) := by
  rw [marginal_depol, depol, push]
  simp_rw [separated_marginal U hj, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ↥J) (b : Bool) =>
    single (circuitBorn L d U) i.val b * depBit γ b (z i))]
  apply prod_congr rfl
  intro i _
  have hs := single_sum (circuitBorn_sum L d U) i.val
  rw [single_depol (circuitBorn_sum L d U)]
  rw [Fintype.sum_bool] at hs ⊢
  cases z i <;> simp [depBit_eq] <;> linear_combination γ / 2 * hs

end
end Paper.SquareFar
