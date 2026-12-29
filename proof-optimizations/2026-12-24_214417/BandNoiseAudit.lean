import FinalLayer.Finite
import FinalLayer.Masks

set_option autoImplicit false
open Finset Real FinalLayer
noncomputable section
namespace BandAudit

/-!
Finite verification of the comparison of two band orders used in the noise bound.

The underlying finite spaces store prefixes by padding unset coordinates.
A schedule starts with a constant view and ends with the identity view.
The two schedules can differ. The reference distribution for each comparison
determines all its prefix weights. Conditional probabilities on null events
are totalized with the point mass at the current state.

To check this file, place it in the lean directory at b8432c55 of
FieldQuantum/final-layer-noise. After building FinalLayer.Finite and
FinalLayer.Masks, run lake env lean BandNoiseAudit.lean.

The spatial two-point estimate and Haar single-site comparison are inputs
to the analytic argument. This file checks the finite kernel identities
and scalar inequalities, independently of quantum circuit realization.
-/

/-
Read the theorem groups in the following order.

1. true_prefix_chain and band_comparison allow different orders inside each
   comparison. The prefix law is computed from the left distribution.
   Q only needs the forward transport property Runs for its physical order.
2. row_column_discount handles overlapping witnesses by using their maximum.
   window_budget uses only the distance term n exp(-lam w) after shell summation.
   short_window handles its complementary regime by the bound TV ≤ 1.
3. iterate_tree, flags_independent and one_target cover the scalar single-loss
   recurrence and the cap. The iid flag likelihood is a hypothesis on the
   finite mask, valid for a fixed vector of representatives in disjoint blocks.
4. The indices f and t of sum_target_bounds count remaining rows and columns.
   physical_rows, choose_c and combine make the system-size factors explicit.
   precision gives the target mean number of losses for an error budget ε/2.

Analytic interfaces to supply when applying this file to the circuit include
the validity of the physical sampler transitions, the required counts of
unobserved blocks, estimates (S8) in both coordinate directions and (S21),
and the identification of the random-mask averages with binomial trials.
-/

section Kernels
variable {X C H : Type*} [Fintype X] [Fintype C] [Fintype H] [DecidableEq X]

def Law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def massAt (p : X → ℝ) (u : X → X) (z : X) : ℝ :=
  ∑ x, if u x = z then p x else 0

def jointAt (p : X → ℝ) (u v : X → X) (z y : X) : ℝ :=
  ∑ x, if u x = z then (if v x = y then p x else 0) else 0

theorem mass_nn {p : X → ℝ} (hp : Law p) (u : X → X) (z : X) :
    0 ≤ massAt p u z := by
  apply sum_nonneg
  intro x _
  split
  · exact hp.1 _
  · exact le_rfl

theorem joint_nn {p : X → ℝ} (hp : Law p) (u v : X → X) (z y : X) :
    0 ≤ jointAt p u v z y := by
  apply sum_nonneg
  intro x _
  split_ifs <;> first | exact hp.1 _ | exact le_rfl

theorem joint_row (p : X → ℝ) (u v : X → X) (z : X) :
    ∑ y, jointAt p u v z y = massAt p u z := by
  unfold jointAt massAt
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : u x = z <;> simp [he]

theorem joint_col (p : X → ℝ) (u v : X → X) (y : X) :
    ∑ z, jointAt p u v z y = massAt p v y := by
  unfold jointAt massAt
  rw [sum_comm]
  simp

theorem actual_prefix (p : X → ℝ) (u : X → X) (g : X → ℝ) :
    ∑ z, massAt p u z * g z = ∑ x, p x * g (u x) := by
  unfold massAt
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def exactNext (p : X → ℝ) (u v : X → X) (z y : X) : ℝ :=
  if massAt p u z = 0 then (if z = y then 1 else 0)
  else jointAt p u v z y / massAt p u z

theorem exact_stochastic {p : X → ℝ} (hp : Law p) (u v : X → X) :
    Stochastic (exactNext p u v) := by
  constructor
  · intro z y
    unfold exactNext
    split
    · split <;> norm_num
    · exact div_nonneg (joint_nn hp _ _ _ _) (mass_nn hp _ _)
  · intro z
    by_cases hz : massAt p u z = 0
    · simp [exactNext, hz]
    · simp only [exactNext, if_neg hz, div_eq_mul_inv, ← sum_mul, joint_row]
      exact mul_inv_cancel₀ hz

theorem exact_joint {p : X → ℝ} (hp : Law p) (u v : X → X) (z y : X) :
    massAt p u z * exactNext p u v z y = jointAt p u v z y := by
  unfold exactNext
  split
  next hz =>
    have hle := single_le_sum (s := (univ : Finset X)) (f := jointAt p u v z)
      (fun a _ => joint_nn hp u v z a) (mem_univ y)
    rw [joint_row, hz] at hle
    rw [hz, zero_mul]
    exact le_antisymm (joint_nn hp _ _ _ _) hle
  next hz => exact mul_div_cancel₀ _ hz

theorem exact_transport {p : X → ℝ} (hp : Law p) (u v : X → X) :
    push (massAt p u) (exactNext p u v) = massAt p v := by
  funext y
  unfold push
  simp_rw [exact_joint hp, joint_col]

structure Order (X : Type*) where
  length : ℕ
  view : ℕ → X → X
  empty : ∀ x y, view 0 x = view 0 y
  full : ∀ x, view length x = x

def exactChain (o : Order X) (p : X → ℝ) (k : ℕ) :=
  exactNext p (o.view k) (o.view (k+1))

def Runs (o : Order X) (q : X → ℝ) (K : ℕ → X → X → ℝ) : Prop :=
  ∀ k < o.length, Stochastic (K k) ∧
    push (massAt q (o.view k)) (K k) = massAt q (o.view (k+1))

theorem exact_runs {p : X → ℝ} (hp : Law p) (o : Order X) :
    Runs o p (exactChain o p) :=
  fun _ _ => ⟨exact_stochastic hp _ _, exact_transport hp _ _⟩

def cost (o : Order X) (p : X → ℝ) (K : ℕ → X → X → ℝ) (x : X) : ℝ :=
  ∑ k ∈ range o.length, tv (exactChain o p k (o.view k x)) (K k (o.view k x))

theorem true_prefix_chain (o : Order X) {p q : X → ℝ}
    (hp : Law p) (hq : Law q) {K : ℕ → X → X → ℝ} (hK : Runs o q K) :
    tv p q ≤ ∑ x, p x * cost o p K x := by
  have start : massAt p (o.view 0) = massAt q (o.view 0) := by
    funext z
    have hv : o.view 0 = fun _ => o.view 0 z := funext (fun x => o.empty x z)
    rw [hv]
    by_cases h : o.view 0 z = z <;> simp [massAt, h, hp.2, hq.2]
  have finish (r : X → ℝ) : massAt r (o.view o.length) = r := by
    funext z
    simp [massAt, o.full]
  let g := fun k z => tv (exactChain o p k z) (K k z)
  have propagate (m : ℕ) (hm : m ≤ o.length) :
      tv (massAt p (o.view m)) (massAt q (o.view m)) ≤
        ∑ k ∈ range m, ∑ x, p x * g k (o.view k x) := by
    induction m with
    | zero => simp [start, tv]
    | succ m ih =>
      obtain ⟨hk, hqnext⟩ := hK m hm
      have step := tv_step (mass_nn hp (o.view m)) (massAt q (o.view m))
        (exactChain o p m) hk
      rw [(exact_runs hp o m hm).2, hqnext] at step
      rw [sum_range_succ, ← actual_prefix p (o.view m) (g m)]
      exact step.trans (add_le_add (ih (by omega)) le_rfl)
  have bound := propagate o.length le_rfl
  rw [finish, finish, sum_comm] at bound
  simpa only [cost, g, mul_sum] using bound

omit [Fintype C] [DecidableEq X] in
/-- Marginalizing older histories under the *true* history law. The test
    may depend on the short context and the full band configuration. -/
theorem reweight (mu : C → H → ℝ) (P : C → H → X → ℝ) (R : C → X → ℝ)
    (hR : ∀ c x, (∑ h, mu c h) * R c x = ∑ h, mu c h * P c h x)
    (g : C → X → ℝ) (c : C) :
    (∑ h, mu c h * ∑ x, R c x * g c x) =
    ∑ h, mu c h * ∑ x, P c h x * g c x := by
  rw [← sum_mul, mul_sum]
  simp_rw [← mul_assoc, hR, sum_mul]
  rw [sum_comm]
  simp_rw [mul_sum, mul_assoc]

/-- Block order for P versus R and physical order for R versus Q.
    The two costs on the right are integrated under exactly the same joint law.
    P is the full-history kernel, R the short-context conditional marginal,
    Q the given row sampler with its own transition kernels K. -/
theorem two_orders (block row : Order X)
    (mu : C → H → ℝ) (hmu : ∀ c h, 0 ≤ mu c h)
    (P : C → H → X → ℝ) (R Q : C → X → ℝ)
    (hP : ∀ c h, Law (P c h)) (hR : ∀ c, Law (R c)) (hQ : ∀ c, Law (Q c))
    (hmix : ∀ c x, (∑ h, mu c h) * R c x = ∑ h, mu c h * P c h x)
    (K : C → ℕ → X → X → ℝ) (hK : ∀ c, Runs row (Q c) (K c)) :
    (∑ c, ∑ h, mu c h * tv (P c h) (Q c)) ≤
    ∑ c, ∑ h, mu c h * ∑ x, P c h x *
      (cost block (P c h) (exactChain block (R c)) x + cost row (R c) (K c) x) := by
  apply sum_le_sum
  intro c _
  simp only [mul_add, sum_add_distrib]
  rw [← reweight mu P R hmix (fun r => cost row (R r) (K r)) c]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hmu c h)
  exact (tv_triangle (P c h) (R c) (Q c)).trans (add_le_add
    (true_prefix_chain block (hP c h) (hR c) (exact_runs (hR c) block))
    (true_prefix_chain row (hR c) (hQ c) (hK c)))


/-- The short-context conditional is the mixture over older histories.
    An arbitrary fixed configuration handles a zero-probability context. -/
def coarse (mu : C → H → ℝ) (P : C → H → X → ℝ) (fallback : X)
    (c : C) (x : X) : ℝ :=
  if (∑ h, mu c h) = 0 then (if fallback = x then 1 else 0)
  else (∑ h, mu c h * P c h x) / ∑ h, mu c h

omit [Fintype C] in
theorem coarse_spec (mu : C → H → ℝ) (hm : ∀ c h, 0 ≤ mu c h)
    (P : C → H → X → ℝ) (hp : ∀ c h, Law (P c h)) (fallback : X) (c : C) :
    Law (coarse mu P fallback c) ∧
    ∀ x, (∑ h, mu c h) * coarse mu P fallback c x = ∑ h, mu c h * P c h x := by
  by_cases hz : (∑ h, mu c h) = 0
  · have zero (h : H) : mu c h = 0 := by
      have he := single_le_sum (s := (univ : Finset H)) (f := mu c)
        (fun j _ => hm c j) (mem_univ h)
      exact le_antisymm (he.trans_eq hz) (hm c h)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x
      simp only [coarse, if_pos hz]
      split <;> norm_num
    · simp [coarse, hz]
    · intro x
      simp [zero]
  · have mass_pos : 0 ≤ ∑ h, mu c h := sum_nonneg fun h _ => hm c h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x
      simp only [coarse, if_neg hz]
      exact div_nonneg (sum_nonneg fun h _ => mul_nonneg (hm c h) ((hp c h).1 x)) mass_pos
    · simp only [coarse, if_neg hz, div_eq_mul_inv, ← sum_mul]
      rw [sum_comm]
      simp_rw [← mul_sum, fun h => (hp c h).2, mul_one]
      exact mul_inv_cancel₀ hz
    · intro x
      simp only [coarse, if_neg hz]
      exact mul_div_cancel₀ _ hz

theorem band_comparison (block row : Order X)
    (mu : C → H → ℝ) (hmu : ∀ c h, 0 ≤ mu c h)
    (P : C → H → X → ℝ) (Q : C → X → ℝ) (fallback : X)
    (hP : ∀ c h, Law (P c h)) (hQ : ∀ c, Law (Q c))
    (K : C → ℕ → X → X → ℝ) (hK : ∀ c, Runs row (Q c) (K c)) :
    let R := coarse mu P fallback
    (∑ c, ∑ h, mu c h * tv (P c h) (Q c)) ≤
    ∑ c, ∑ h, mu c h * ∑ x, P c h x *
      (cost block (P c h) (exactChain block (R c)) x + cost row (R c) (K c) x) :=
  two_orders block row mu hmu P (coarse mu P fallback) Q hP
    (fun c => (coarse_spec mu hmu P hP fallback c).1) hQ
    (fun c => (coarse_spec mu hmu P hP fallback c).2) K hK

omit [DecidableEq X] in
theorem bit_extension (U : Bool → X → ℝ) (hU : Stochastic U) (p q : ℝ) :
    tv (push (bit p) U) (push (bit q) U) ≤ |(2*p-1) - (2*q-1)| / 2 :=
  (tv_push _ _ hU).trans_eq (tv_bit p q)

end Kernels


section Counting

/-- s counts complete omitted blocks in distinct rows, t in distinct columns,
    and q further unprocessed reserved rows. Only three individual lower bounds
    on m are needed. No independence or disjointness of their row/column
    projections is required. -/
theorem row_column_discount {β : ℝ} (hβ : 0 ≤ β) {s t q m : ℕ}
    (hs : s ≤ m) (ht : t ≤ m) (hq : q ≤ m) :
    exp (-β * m) ≤ exp (-β/3 * (s+t : ℕ)) * exp (-β/3 * q) := by
  have hc : ((s+t : ℕ) : ℝ) + (q:ℝ) ≤ 3 * m := by
    exact_mod_cast (show s+t+q ≤ 3*m by omega)
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hc hβ]

/-- W is a bound on the distance term after summing the first part of (S8).
    This version can retain a factor n, with W = n exp(-lam w). -/
theorem window_budget {n lam ξ : ℝ} (w : ℕ)
    (hw : n * exp (-lam/2 * w) ≤ 1) (hξ : exp (-lam/2) ≤ ξ) :
    n * exp (-lam * w) ≤ ξ^w := by
  calc
    _ = n * exp (-lam/2 * w) * exp (-lam/2 * w) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    _ ≤ 1 * exp (-lam/2 * w) := mul_le_mul_of_nonneg_right hw (exp_pos _).le
    _ ≤ ξ^w := by
      rw [one_mul, mul_comm (-lam/2), exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hξ w

/-- At a leaf u is the total count s+t of designated whole blocks.
    Two different branches carrying the same count may have different errors.
    The branch inequality is the analytic one-site estimate (S21). -/
inductive LossTree (B W v η r : ℝ) : ℕ → ℕ → ℝ → Prop where
  | whole {u : ℕ} {x : ℝ} (bound : x ≤ B * (W + v^u)) :
      LossTree B W v η r 0 u x
  | erase {j u : ℕ} {x y z : ℝ}
      (keep : LossTree B W v η r j u y)
      (dropBlock : LossTree B W v η r j (u+1) z)
      (bound : x ≤ (1-η)*y + (η/r)*z) : LossTree B W v η r (j+1) u x

theorem contraction {η r ξ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : 0 < ξ) (hr : ξ < r) (hr1 : r < 1) :
    ξ ≤ 1-η+η/r*ξ ∧ 1-η+η/r*ξ < 1 := by
  have hr0 := hx.trans hr
  have hxl := hr.trans hr1
  have h : η ≤ η/r := (le_div_iff₀ hr0).mpr (by nlinarith)
  have g : η/r*ξ < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr0]
    exact mul_lt_mul_of_pos_left hr hη
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h hx.le]
  · linarith

theorem iterate_tree {B W v η r ξ : ℝ} {j u w : ℕ} {x : ℝ}
    (tree : LossTree B W v η r j u x)
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hvξ : v ≤ ξ) (hξ : ξ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : 0 < r)
    (hW : W ≤ ξ^w) (cap : j+u ≤ w) :
    x ≤ 2*B*(1-η+η/r*ξ)^j * ξ^u := by
  induction tree with
  | @whole u x h =>
    have h₁ := hW.trans (pow_le_pow_of_le_one (hv.trans hvξ) hξ (show u ≤ w by omega))
    have h₂ := pow_le_pow_left₀ hv hvξ u
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB).trans ?_)
    exact le_of_eq (by ring)
  | @erase j u x y z keep dropBlock bound ih₀ ih₁ =>
    refine bound.trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih₀ (by omega)) (sub_nonneg.mpr hη1))
      (mul_le_mul_of_nonneg_left (ih₁ (by omega)) (div_nonneg hη hr.le))).trans ?_)
    simp only [pow_succ]
    exact le_of_eq (by ring)

/-- V can be the full vector of representatives and F the whole pattern
    of flags. For an iid mask at distinct chosen sites, the law of the
    pattern given representatives v is the same product mass for every v.
    Integrating out all remaining mask bits preserves the representative law. -/
theorem flags_independent {V F Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq F]
    (mu : V → ℝ) (m : Ω → ℝ) (flag : V → Ω → F)
    (hn : ∑ x, mu x = 1) (p : F → ℝ)
    (iid : ∀ v i, (∑ s, if flag v s = i then m s else 0) = p i) (v : V) (i : F) :
    (∑ s, if flag v s = i then mu v * m s else 0) =
      mu v * ∑ j, ∑ s, if flag j s = i then mu j * m s else 0 := by
  have slice (w : V) : (∑ s, if flag w s = i then mu w*m s else 0) = mu w*p i := by
    rw [← iid w i, mul_sum]
    simp only [mul_ite, mul_zero]
  simp_rw [slice, ← sum_mul, hn, one_mul]

def capMean (a p : ℝ) (b f t w : ℕ) : ℝ :=
  trials p b (fun k => a ^ min w (f+t+k))

theorem capped {p a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (b f t w : ℕ) :
    capMean a p b f t w ≤ a^w + a^(f+t) * (1-(1-a)*p)^b := by
  unfold capMean
  rw [← trials_geometric]
  apply trials_mono hp hp1
  intro k _
  rw [← pow_add]
  rcases le_total w (f+t+k) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg ha _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg ha _)

theorem split_exponent {a p u : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (b f t : ℕ)
    (hscale : 2*u ≤ (1-a)*p*((f+b : ℕ) : ℝ)) :
    a^(f+t) * (1-(1-a)*p)^b ≤
      exp (-u) * (exp (-(1-a)/2)^f * exp (-(1-a)/2)^t) := by
  have ea : a ≤ exp (-(1-a)) := by linarith [add_one_le_exp (-(1-a))]
  have hq : 0 ≤ 1-(1-a)*p := by nlinarith
  refine (mul_le_mul (pow_le_pow_left₀ ha ea (f+t)) (power_tail ha hp hp1 b)
    (pow_nonneg hq _) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add,
      ← exp_add, exp_le_exp]
  push_cast at *
  have h₁ := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ (f:ℝ) by positivity)
  have h₂ : p * f ≤ (f:ℝ) + t := by linarith [(show 0 ≤ (t:ℝ) by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ha1)
  have h₄ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) hp) (show 0 ≤ (b:ℝ) by positivity)
  linarith

theorem finite_geom {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ i ∈ range N, x^i) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  linarith [geom_sum_mul x N, pow_nonneg hx N]

theorem count_corner {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ f ∈ range N, ∑ t ∈ range N, x^f * x^t) ≤ (1/(1-x))^2 := by
  rw [← sum_mul_sum, ← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hx _) (finite_geom hx hx1 N) 2


/-- Combine the cap, all future rows, and the remaining columns of the
    current band. b f is the number of complete old rows when f rows remain.
    Shape hypotheses hold with D at least the square of the largest block
    width and ρ bounded below at fixed depth. -/
theorem band_total {γ a ρ D c : ℝ} {n N L w : ℕ} (b : ℕ → ℕ)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hr : 0 ≤ ρ) (hc : 0 < c) (hrate : 2*c * D ≤ (1-a)*ρ/2)
    (hL : (L:ℝ) ≤ D*N) (hn : (n:ℝ) ≤ D*N^2) (hw : w ≤ L)
    (hb : ∀ f < N, ρ*N ≤ ((f+b f : ℕ) : ℝ)) :
    (∑ f ∈ range N, ∑ t ∈ range N, capMean a (1-(1-γ)^N) (b f) f t w) ≤
      (N:ℝ)^2 * a^w + (exp (-c*w) + exp (-c*(n*γ))) *
        (1/(1-exp (-(1-a)/2)))^2 := by
  let p := 1-(1-γ)^N
  let x := exp (-(1-a)/2)
  let u := c * min (L:ℝ) (n*γ)
  obtain ⟨hp,hp1⟩ := success_bounds hg hg1 N
  have step (f : ℕ) (hf : f < N) (t : ℕ) :
      capMean a p (b f) f t w ≤ a^w + exp (-u)*(x^f*x^t) := by
    have phys := physical_scale hg hg1 ha1.le hr (show 0 ≤ 2*c by positivity)
      hrate hL hn (hb f hf)
    have hsc : 2*u ≤ (1-a)*p*((f+b f : ℕ) : ℝ) := by
      unfold p u
      rw [← mul_assoc]
      exact phys
    exact (capped hp hp1 ha (b f) f t w).trans
      (add_le_add le_rfl (split_exponent ha ha1.le hp hp1 _ _ _ hsc))
  have het : exp (-u) ≤ exp (-c*w) + exp (-c*(n*γ)) := by
    unfold u
    rcases le_total (L:ℝ) (n*γ) with h|h
    · rw [min_eq_left h]
      refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
      have hwl : (w:ℝ) ≤ L := by exact_mod_cast hw
      linarith [mul_le_mul_of_nonneg_left hwl hc.le]
    · rw [min_eq_right h, ← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  calc
    _ ≤ ∑ f ∈ range N, ∑ t ∈ range N, (a^w + exp (-u)*(x^f*x^t)) :=
      sum_le_sum fun f hf => sum_le_sum fun t _ => step f (mem_range.mp hf) t
    _ = (N:ℝ)^2 * a^w + exp (-u) * (∑ f ∈ range N, ∑ t ∈ range N, x^f*x^t) := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, pow_two, mul_assoc]
    _ ≤ _ := by
      have hx1 : x < 1 := exp_lt_one_iff.mpr (by linarith)
      exact add_le_add le_rfl (mul_le_mul het (count_corner (exp_pos _).le hx1 N)
        (by apply sum_nonneg; intro i _; apply sum_nonneg; intro j _; unfold x; positivity)
        (by positivity))

theorem scale_trials (p A : ℝ) (b : ℕ) (x : ℕ → ℝ) :
    trials p b (fun k => A*x k) = A * trials p b x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [trials, trials, ih x, ih (fun k => x (k+1))]
    ring

/-- b complete past rows, f complete future rows, t unopened columns.
    For any number k of successes, the chosen total is min w (f+t+k).
    x k can be a conditional mean over choices of flags. -/
theorem one_target {B W v η r ξ p : ℝ} {b f t w : ℕ} (x : ℕ → ℝ)
    (tree : ∀ k ≤ b, ∃ j u, j+u = min w (f+t+k) ∧ LossTree B W v η r j u (x k))
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hvξ : v ≤ ξ) (hx : 0 < ξ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : ξ < r) (hr1 : r < 1)
    (hW : W ≤ ξ^w) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    trials p b x ≤ 2*B * capMean (1-η+η/r*ξ) p b f t w := by
  have ha := (contraction hη hη1 hx hr hr1).1
  unfold capMean
  rw [← scale_trials]
  apply trials_mono hp hp1
  intro k hk
  obtain ⟨j,u,hju,ht⟩ := tree k hk
  have hw := hju.trans_le (min_le_left _ _)
  apply (iterate_tree ht hB hv hvξ (hr.trans hr1).le hη.le hη1 (hx.trans hr) hW hw).trans
  rw [← hju, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ha u)
    (mul_nonneg (by positivity) (pow_nonneg (hx.le.trans ha) _))

/-- Scalar closure of the block-order comparison. Each block contributes at
    most its size times a uniform site bound. A block's site bound can be
    instantiated by one_target even when the actual site terms differ. -/
theorem sum_target_bounds {γ a ρ D c B : ℝ} {n N L w : ℕ}
    (b : ℕ → ℕ) (err : ℕ → ℕ → ℝ)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hr : 0 ≤ ρ) (hc : 0 < c) (hrate : 2*c * D ≤ (1-a)*ρ/2)
    (hL : (L:ℝ) ≤ D*N) (hn : (n:ℝ) ≤ D*N^2) (hw : w ≤ L)
    (hb : ∀ f < N, ρ*N ≤ ((f+b f : ℕ) : ℝ)) (hB : 0 ≤ B)
    (he : ∀ f < N, ∀ t < N, err f t ≤ B * capMean a (1-(1-γ)^N) (b f) f t w) :
    (∑ f ∈ range N, ∑ t ∈ range N, err f t) ≤
      B * ((N:ℝ)^2 * a^w + (exp (-c*w) + exp (-c*(n*γ))) *
        (1/(1-exp (-(1-a)/2)))^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (band_total b hg hg1 ha ha1 hr hc hrate hL hn hw hb) hB)
  simp only [mul_sum]
  exact sum_le_sum fun f hf => sum_le_sum fun t ht =>
    he f (mem_range.mp hf) t (mem_range.mp ht)


/-- Converting the physical strip height to a uniform count of complete rows.
    The last two conclusions are the shape hypotheses of band_total with
    D replaced by D² and ρ = 1/(2D). -/
theorem physical_rows {L D N w M : ℝ} (hD : 1 ≤ D) (hN : 0 ≤ N)
    (hsize : N ≤ L) (hwidth : L ≤ D*N)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hcover : L ≤ D*M + w + 3*D) :
    L^2 ≤ D^2*N^2 ∧ L ≤ D^2*N ∧ (1/(2*D))*N ≤ M := by
  have hpos : 0 < 2*D := by linarith
  constructor
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (hN.trans hsize) hwidth 2
  constructor
  · exact hwidth.trans (mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D^2) hN)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith

/-- With M = b + f, one constant works over all bands and mask rates. -/
theorem choose_c {D a : ℝ} (hD : 1 ≤ D) (ha : a < 1) :
    ∃ c : ℝ, 0 < c ∧ 2*c * D^2 ≤ (1-a) * (1/(2*D))/2 := by
  have hpos : 0 < D := by linarith
  have hx : 0 < 1-a := by linarith
  refine ⟨(1-a) * (1/(2*D)) / (4*D^2), by positivity, ?_⟩
  exact le_of_eq (by field_simp; ring)

/-- One remaining geometric coordinate per future row and per future column.
    A accounts for the physical order comparison. B includes the block size.
    K is the constant from the square of the geometric series. -/
theorem combine {n N w γ c A B K error : ℝ}
    (hn : 1 ≤ n) (hN : N^2 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (he : error ≤ A*n*exp (-c*w) +
      B*(N^2*exp (-c*w) + (exp (-c*w)+exp (-c*(n*γ)))*K)) :
    error ≤ (A+B+B*K)*(n*exp (-c*w)+exp (-c*(n*γ))) := by
  have hu := (exp_pos (-c*w)).le
  have hv := (exp_pos (-c*(n*γ))).le
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN hu) hB
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hu) (mul_nonneg hB hK)
  linarith [mul_nonneg hA hv, mul_nonneg hB hv]

/-- When the distance term is still large, TV ≤ 1 already pays for it.
    This is the short-window branch of the proof from the original (S8). -/
theorem short_window {n lam c w error : ℝ} (hw : 0 ≤ w) (hn : 0 ≤ n)
    (hc : c ≤ lam/2) (big : 1 ≤ n * exp (-lam/2*w)) (hTV : error ≤ 1) :
    error ≤ n * exp (-c*w) := by
  apply hTV.trans (big.trans (mul_le_mul_of_nonneg_left ?_ hn))
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hc hw]

/-- A sufficient choice of mean losses µ and window w at fixed precision. -/
theorem precision {n c C w μ ε : ℝ} (hn : 0 < n) (hc : 0 < c) (hC : 0 < C)
    (he : 0 < ε) (hw : log (4*C*n/ε) / c ≤ w) (hμ : log (4*C/ε) / c ≤ μ) :
    C * (n * exp (-c*w) + exp (-c*μ)) ≤ ε/2 := by
  have budget (v x : ℝ) (hv : 0 < v) (h : log (4*v/ε)/c ≤ x) :
      v * exp (-c*x) ≤ ε/4 := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have hh := (div_le_iff₀ hc).mp h
    rw [mul_comm x c] at hh
    have hlog := (log_le_iff_le_exp (by positivity : 0 < 4*v/ε)).mp hh
    have hv' := (div_le_iff₀ he).mp hlog
    linarith
  have h₁ := budget (C*n) w (by positivity) (by simpa [mul_assoc] using hw)
  have h₂ := budget C μ hC hμ
  linarith
end Counting

#print axioms band_comparison
#print axioms bit_extension
#print axioms flags_independent
#print axioms row_column_discount
#print axioms window_budget
#print axioms contraction
#print axioms iterate_tree
#print axioms one_target
#print axioms sum_target_bounds
#print axioms physical_rows
#print axioms choose_c
#print axioms combine
#print axioms short_window
#print axioms precision
end BandAudit
