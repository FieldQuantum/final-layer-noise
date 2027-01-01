import Paper.DepthProofScale
import Mathlib.Data.Real.Sqrt

/-!
# Wire costs in the S11 forward estimate

The finite sums include the unweighted terminal step. Each incidence can
release a full row only on a normal layer. The argument retains the cyclic
constraint on those layers and uses no independence between incidences.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthNumbers Real Finset
noncomputable section

def alpha (θ : ℝ) := (κ:ℝ) / (θ + 2*(κ:ℝ))
def discount (θ : ℝ) := 1 - alpha θ

theorem alpha_pos {θ : ℝ} (hθ : 0 < θ) : 0 < alpha θ := by
  have := kappa_pos
  unfold alpha
  positivity

theorem discount_pos {θ : ℝ} (hθ : 0 < θ) : 0 < discount θ := by
  have := kappa_pos
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))

theorem discount_lt_one {θ : ℝ} (hθ : 0 < θ) : discount θ < 1 :=
  sub_lt_self _ (alpha_pos hθ)

theorem alpha_antitone {θ φ : ℝ} (hθ : 0 < θ) (h : θ ≤ φ) :
    alpha φ ≤ alpha θ := by
  have hk := kappa_pos
  exact div_le_div_of_nonneg_left hk.le (by positivity) (by linarith)

theorem discount_mono {θ φ : ℝ} (hθ : 0 < θ) (h : θ ≤ φ) :
    discount θ ≤ discount φ := sub_le_sub_left (alpha_antitone hθ h) _

theorem sqrt_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ √x := by
  simpa using sqrt_le_sqrt hx

theorem alpha_shift {θ x : ℝ} (hθ : 867/1000 ≤ θ) (hx : 1 ≤ x) :
    alpha θ ≤ √x * alpha (θ + shift x) := by
  have hp : 0 < x := by linarith
  have hk := kappa_pos
  have hs := shift_nonneg hx
  have ht : 0 < θ := by linarith
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at hh
  have h₁ : shift x ≤ 2/5 * (√x-1) := by unfold shift; linarith
  have h₂ := mul_le_mul_of_nonneg_right
    (show 2/5 ≤ θ + 2*(κ:ℝ) by linarith) (sub_nonneg.mpr (sqrt_ge_one hx))
  have h₃ : θ + shift x + 2*(κ:ℝ) ≤ √x * (θ + 2*(κ:ℝ)) := by
    linarith only [h₁, h₂]
  unfold alpha
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left h₃ hk.le]

/-- g m is the number of fresh sites at the step with m layers still to come.
The normal count includes incidences with multiplicity. -/
structure WireBudget (g : ℕ → ℝ) (ℓ B : ℝ) (n : ℕ) : Prop where
  nonneg : ∀ m, 0 ≤ g m
  normal : ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ (∀ m, a m ≤ B) ∧
    (∀ t, (∑ i ∈ range 4, a (t+i)) ≤ 2*B) ∧
    (∀ m ≤ n, g m ≤ (ℓ+3)*a m + ((m:ℝ)+2)*B)

/-- Deduce the global budget by summing local per-incidence release bounds. -/
theorem WireBudget.of_incidence {I : Type*} (S : Finset I) {g : ℕ → ℝ}
    {ℓ : ℝ} {n : ℕ} (a : I → ℕ → ℝ) (hg : ∀ m, 0 ≤ g m)
    (ha : ∀ i ∈ S, ∀ m, 0 ≤ a i m ∧ a i m ≤ 1)
    (hfour : ∀ i ∈ S, ∀ t, (∑ j ∈ range 4, a i (t+j)) ≤ 2)
    (hrelease : ∀ m ≤ n, g m ≤ ∑ i ∈ S, ((ℓ+3) * a i m + ((m:ℝ)+2))) :
    WireBudget g ℓ S.card n := by
  refine ⟨hg, fun m => ∑ i ∈ S, a i m, fun m => sum_nonneg fun i hi => (ha i hi m).1,
    ?_, ?_, ?_⟩
  · intro m
    simpa using sum_le_sum (s := S) (fun i hi => (ha i hi m).2)
  · intro t
    rw [sum_comm]
    simpa [mul_comm] using sum_le_sum (s := S) (fun i hi => hfour i hi t)
  · intro m hm
    apply (hrelease m hm).trans
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (S.card:ℝ)]

private theorem four_normal {r B : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ha' : ∀ m, a m ≤ B)
    (hf : ∀ t, (∑ i ∈ range 4, a (t+i)) ≤ 2*B) (t : ℕ) :
    ∑ i ∈ range 4, a (t+i) * r^i ≤ B * (1+r) := by
  have h := hf t
  norm_num [sum_range_succ] at h ⊢
  have h₁ := mul_le_mul_of_nonneg_right h hr
  have h₂ := mul_le_mul_of_nonneg_right (ha' t) (sub_nonneg.mpr hr')
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hr hr' (by decide : 2 ≠ 0))
    (ha (t+2))
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hr hr' (by decide : 3 ≠ 0))
    (ha (t+3))
  linarith only [h₁,h₂,h₃,h₄]


/-- Bound for prefixes even when the final group is incomplete. -/
theorem normal_sum {r B : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ha' : ∀ m, a m ≤ B)
    (hf : ∀ t, (∑ i ∈ range 4, a (t+i)) ≤ 2*B) (n : ℕ) :
    ∑ m ∈ range n, a m * r^m ≤ B / ((1-r)*(1+r^2)) := by
  let D := B / ((1-r)*(1+r^2))
  have hB := (ha 0).trans (ha' 0)
  have hr₁ := sub_pos.mpr hr'
  have hD : 0 ≤ D := by unfold D; positivity
  have hrec : B*(1+r) + r^4*D = D := by
    unfold D
    field_simp
    ring
  have htail : ∀ k : ℕ, (∑ m ∈ range (4*k), a m * r^m) + r^(4*k) * D ≤ D := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, pow_add]
      have heq : ∑ i ∈ range 4, a (4*k+i)*r^(4*k+i) =
          r^(4*k) * ∑ i ∈ range 4, a (4*k+i)*r^i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left (four_normal hr hr'.le ha ha' hf (4*k))
        (pow_nonneg hr (4*k))
      have hrec' := congrArg (fun z => r^(4*k)*z) hrec
      dsimp at hrec'
      linarith only [ih,hmul,hrec']
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun m => a m * r^m) (range_mono (show n ≤ 4*n by omega))
    (fun m _ _ => mul_nonneg (ha m) (pow_nonneg hr m))
  exact he.trans ((le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr _) hD)).trans (htail n))


/-- The explicit finite tail sidesteps convergence arguments. -/
theorem extension_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    ∑ m ∈ range n, ((m:ℝ)+2) * r^m ≤ (1+(1-r))/(1-r)^2 := by
  let tail (m : ℕ) := ((m:ℝ) * (1-r) + (1+(1-r))) / (1-r)^2
  have hr₁ := sub_pos.mpr hr'
  have hrec (m : ℕ) : ((m:ℝ)+2) + r * tail (m+1) = tail m := by
    unfold tail
    push_cast
    field_simp
    ring
  have hinv : (∑ m ∈ range n, ((m:ℝ)+2) * r^m) + r^n*tail n = tail 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ, ← ih]
      have he := congrArg (fun z => r^n*z) (hrec n)
      dsimp at he
      linarith only [he]
  apply (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr n)
    (show 0 ≤ tail n by unfold tail; positivity))).trans
  rw [hinv]
  simp [tail]

/-- Discounted fresh-site correction after i of the n interpolation steps. -/
def wireAccum (r : ℝ) (g : ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∑ m ∈ range i, 364/1000 * g (n-i+(m+1)) * r^m

theorem wireAccum_zero (r : ℝ) (g : ℕ → ℝ) (n : ℕ) : wireAccum r g n 0 = 0 := by
  simp [wireAccum]

theorem wireAccum_nonneg {r : ℝ} (hr : 0 ≤ r) {g : ℕ → ℝ}
    (hg : ∀ m, 0 ≤ g m) (n i : ℕ) : 0 ≤ wireAccum r g n i :=
  sum_nonneg fun m _ => mul_nonneg (mul_nonneg (by norm_num) (hg _)) (pow_nonneg hr m)


theorem wireAccum_succ {n i : ℕ} (hi : i < n) (r : ℝ) (g : ℕ → ℝ) :
    wireAccum r g n (i+1) = r * wireAccum r g n i + 364/1000 * g (n-i) := by
  unfold wireAccum
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, show n-(i+1)+(0+1) = n-i by omega]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [show n-(i+1)+(m+1+1) = n-i+(m+1) by omega, pow_succ]
  ring

theorem wireAccum_terminal {r : ℝ} (hr : r ≤ 1) {g : ℕ → ℝ} (hg : 0 ≤ g 0) (n : ℕ) :
    r * (wireAccum r g n n + 364/1000 * g 0) ≤
    364/1000 * ∑ m ∈ range (n+1), g m * r^m := by
  unfold wireAccum
  rw [sum_range_succ', mul_add, mul_add, mul_sum, mul_sum, pow_zero, mul_one]
  have he : (∑ m ∈ range n, r * (364/1000 * g (n-n+(m+1)) * r^m)) =
      ∑ m ∈ range n, 364/1000 * (g (m+1) * r^(m+1)) := by
    apply sum_congr rfl
    intro m _
    rw [Nat.sub_self, zero_add, pow_succ]
    ring
  rw [he, add_le_add_iff_left]
  exact mul_le_of_le_one_left (by positivity) hr


theorem WireBudget.discounted {g : ℕ → ℝ} {ℓ B r : ℝ} {n : ℕ}
    (h : WireBudget g ℓ B n) (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ m ∈ range (n+1), g m * r^m ≤
      (ℓ+3) * (B / ((1-r)*(1+r^2))) + ((1 + (1-r)) / (1-r)^2) * B := by
  obtain ⟨a,ha,ha',hf,hrel⟩ := h.normal
  have hB := (ha 0).trans (ha' 0)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (normal_sum hr hr' ha ha' hf (n+1)) (by positivity))
    (mul_le_mul_of_nonneg_right (extension_sum hr hr' (n+1)) hB))
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  apply (mul_le_mul_of_nonneg_right (hrel m (Nat.le_of_lt_succ (mem_range.mp hm)))
    (pow_nonneg hr m)).trans
  exact le_of_eq (by ring)


private theorem uniform_normal {x ℓ B a a' r r' : ℝ} (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ)
    (hB : 0 ≤ B) (ha : 0 < a) (ha' : 0 < a') (hr : 0 ≤ r) (hrr : r ≤ r')
    (hshift : a ≤ √x * a') :
    (ℓ+3) * (B / (a'*(1+r'^2))) ≤
      (1323 / (1320*a*(1+r^2))) * √x * B * ℓ := by
  have hl : 0 < ℓ := by linarith
  have h₁ : 1320*(ℓ+3) ≤ 1323*ℓ := by linarith
  have h₂ : 1+r^2 ≤ 1+r'^2 := by gcongr
  have h₃ := mul_le_mul h₁ (mul_le_mul hshift h₂ (by positivity) (by positivity))
    (by positivity) (by positivity)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right h₃ hB]

private theorem uniform_extension {x ℓ B a a' : ℝ} (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ)
    (hB : 0 ≤ B) (ha : 0 < a) (ha' : 0 < a') (haa : a' ≤ a)
    (hshift : a ≤ √x * a') :
    ((1 + a') / a'^2) * B ≤ ((1+a)/(1320*a^2)) * √x * B * ℓ := by
  have hl : 0 < ℓ := by linarith
  have hs := sqrt_ge_one hx
  have h₁ : 1320 * x ≤ √x * ℓ := hℓ.trans (le_mul_of_one_le_left hl.le hs)
  have h₂ := pow_le_pow_left₀ ha.le hshift 2
  rw [mul_pow, sq_sqrt (by linarith : 0 ≤ x)] at h₂
  have h₃ : 1320*a^2 ≤ √x*ℓ*a'^2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg a')]
  have h₄ := mul_le_mul (add_le_add_left haa 1) h₃ (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right h₄ hB]


def wireFactor (θ : ℝ) :=
  1323 / (1320 * alpha θ * (1 + discount θ^2)) +
    (1+alpha θ) / (1320 * alpha θ^2)

theorem wireFactor_pos {θ : ℝ} (ht : 0 < θ) : 0 < wireFactor θ := by
  have := alpha_pos ht
  unfold wireFactor
  positivity

theorem wire_cast (τ : ℕ) :
    (wire τ:ℝ) = 403/1000 + (364/1000) / discount (lastTheta τ) * wireFactor (lastTheta τ) := by
  unfold wire wireFactor discount alpha
  dsimp only
  push_cast
  rfl

theorem wire_pos (τ : ℕ) : (0:ℝ) < wire τ := by
  rw [wire_cast]
  have ht : 0 < (lastTheta τ:ℝ) := by linarith [(last_theta_range τ).1]
  have hf := wireFactor_pos ht
  have hr := discount_pos ht
  positivity

theorem WireBudget.uniform {g : ℕ → ℝ} {n : ℕ} {x ℓ B θ : ℝ}
    (h : WireBudget g ℓ B n) (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ) (hB : 0 ≤ B)
    (hθ : 867/1000 ≤ θ) :
    ∑ m ∈ range (n+1), g m * discount (θ + shift x)^m ≤
      wireFactor θ * √x * B * ℓ := by
  have ht : 0 < θ := by linarith
  have hts : θ ≤ θ + shift x := le_add_of_nonneg_right (shift_nonneg hx)
  have ht' := ht.trans_le hts
  have hh := h.discounted (by linarith) (discount_pos ht').le (discount_lt_one ht')
  rw [show 1 - discount (θ+shift x) = alpha (θ+shift x) by unfold discount; ring] at hh
  have hshift := alpha_shift hθ hx
  have ha := alpha_pos ht
  have ha' := alpha_pos ht'
  apply hh.trans
  unfold wireFactor
  rw [add_mul _ _ (√x), add_mul _ _ B, add_mul _ _ ℓ]
  exact add_le_add (uniform_normal hx hℓ hB ha ha' (discount_pos ht).le
    (discount_mono ht hts) hshift) (uniform_extension hx hℓ hB ha ha'
      (alpha_antitone ht hts) hshift)


def lastDiscount (x : ℝ) (τ : ℕ) := discount ((lastTheta τ:ℝ) + shift x)

/-- Full boundary correction including the 0.05 log-mass reserve. -/
theorem WireBudget.bound {g : ℕ → ℝ} {n : ℕ} {x ℓ B : ℝ}
    (h : WireBudget g ℓ B n) (hx : 1 ≤ x) (hℓ : 1320*x ≤ ℓ) (hB : 0 ≤ B)
    (τ : ℕ) :
    403/1000 * B * ℓ + (wireAccum (lastDiscount x τ) g n n + 364/1000 * g 0) ≤
      (wire τ:ℝ) * √x * B * ℓ := by
  have hθ := (last_theta_range τ).1
  have ht : 0 < (lastTheta τ:ℝ) := by linarith
  have ht' := add_pos_of_pos_of_nonneg ht (shift_nonneg hx)
  have hr := discount_pos ht
  have hrd : discount (lastTheta τ) ≤ lastDiscount x τ :=
    discount_mono ht (le_add_of_nonneg_right (shift_nonneg hx))
  have hw : 0 ≤ wireAccum (lastDiscount x τ) g n n + 364/1000 * g 0 :=
    add_nonneg (wireAccum_nonneg (hr.le.trans hrd) h.nonneg _ _)
      (mul_nonneg (by norm_num) (h.nonneg _))
  have h₁ := mul_le_mul_of_nonneg_right hrd hw
  have h₂ := wireAccum_terminal (discount_lt_one ht').le (h.nonneg 0) n
  have h₃ := mul_le_mul_of_nonneg_left (h.uniform hx hℓ hB hθ)
    (show (0:ℝ) ≤ 364/1000 by norm_num)
  have h₄ := (le_div_iff₀' hr).mpr (h₁.trans (h₂.trans h₃))
  have hl : 0 < ℓ := by linarith
  have h₅ := le_mul_of_one_le_left (show 0 ≤ 403/1000 * B * ℓ by positivity) (sqrt_ge_one hx)
  rw [wire_cast]
  apply (add_le_add h₅ h₄).trans
  exact le_of_eq (by ring)

end
end Paper.DepthProof
