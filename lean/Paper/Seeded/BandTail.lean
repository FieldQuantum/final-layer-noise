import FinalLayer.Evidence
import FinalLayer.Masks
import Mathlib.Algebra.GeomSum

/-!
# Summable corner weights for the refined TV bound (arXiv SM, sm:bands)

Keep the future-row and right-column counts throughout the concrete
single-site comparison. Only the random successes need to be capped at w.
We allow the distance term to carry a polynomial factor and reduce its
exponent once, at the very end, using TV ≤ 1. The loss term never incurs
this factor. This avoids a lattice-shell estimate and an extra case split.

The split of the Bernoulli exponent and finite geometric sum below adapt
the scalar calculations in the repository's 2026-12-24 BandNoiseAudit.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandTail
open Finset Real FinalLayer
noncomputable section

/-- All constants depend on block size and depth alone. -/
structure Rates (M : ℕ) (lam : ℝ) where
  η : ℝ
  κ : ℝ
  pos : 0 < η
  le : η ≤ 1
  decay : 0 < κ
  uniform : ∀ m : ℕ, 0 < m → m ≤ M → η ≤ lossRate m ((1 + exp (-(1:ℝ)/3))/2)
  growth : 1-η+η/((1 + exp (-(1:ℝ)/3))/2) ≤ exp (lam/2)
  contract : 1-η+η/((1 + exp (-(1:ℝ)/3))/2)*exp (-(1:ℝ)/3) ≤ exp (-κ)

variable {M : ℕ} {lam : ℝ}

theorem rates_exist (hM : 0 < M) (hl : 0 < lam) : Nonempty (Rates M lam) := by
  have hv : exp (-(1:ℝ)/3) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hr : 0 < (1 + exp (-(1:ℝ)/3))/2 := by positivity
  obtain ⟨η₀,hη₀,hu⟩ := uniform_loss_rate hM hr (by linarith)
  obtain ⟨η,κ,hη,hub,h1,hκ,hg,hc⟩ :=
    choose_rates (show 0 < (1:ℝ)/3 by norm_num) hl hη₀
  rw [neg_div] at hu
  refine ⟨η,κ,hη,h1,hκ,fun m hm hm' => ?_,?_,?_⟩
  · rw [neg_div]
    exact hub.trans (hu m hm hm')
  · rw [neg_div]
    exact hg
  · rw [neg_div]
    exact hc

/-- A bound on the conditional grid from the representative coupling.
The deterministic offset u is f+t. Crucially it survives all branches. -/
theorem iterate_offset (R : Rates M lam) {A Z : ℝ} {m u w : ℕ}
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hl : 0 < lam) (hm : m ≤ w)
    (F : ℕ → ℕ → ℝ)
    (whole : ∀ s ≤ m, F 0 s ≤ A * (Z * exp (-lam*w) + exp (-(1:ℝ)/3)^(u+s)))
    (step : ∀ j s, j+1+s ≤ m → SingleData M (F (j+1) s) (F j s) (F j (s+1))) :
    F m 0 ≤ A * (Z * exp (-(lam/2)*w) + exp (-(1:ℝ)/3)^u * exp (-R.κ*m)) := by
  let v := exp (-(1:ℝ)/3)
  let r := (1+v)/2
  have hv : 0 < v := exp_pos _
  have hv1 : v < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by unfold r; linarith
  have hvu : 0 < v^u := pow_pos hv _
  have H : Comparison F m (A*v^u) (Z * exp (-lam*w) / v^u) v (1-R.η) (R.η/r) := by
    constructor
    · intro s hs
      refine (whole s hs).trans_eq ?_
      change A * (_ + v^(u+s)) = _
      rw [pow_add]
      field_simp
      ring
    · exact fun j s hs => single_data hr hr1 R.pos.le R.uniform (step j s hs)
  have h0 := sub_nonneg.mpr R.le
  have h1 := div_nonneg R.pos.le hr.le
  have h := iterate H h0 h1 m 0 (by omega)
  rw [pow_zero, one_mul] at h
  have hg : exp (-lam*w) * (1-R.η + R.η/r)^m ≤ exp (-(lam/2)*w) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg h0 h1) R.growth m)
      (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have hmw : (m:ℝ) ≤ w := by exact_mod_cast hm
    nlinarith
  have hq : (1-R.η + R.η/r*v)^m ≤ exp (-R.κ*m) := by
    rw [mul_comm (-R.κ), exp_nat_mul]
    exact pow_le_pow_left₀ (add_nonneg h0 (mul_nonneg h1 hv.le)) R.contract _
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hg hZ) (mul_le_mul_of_nonneg_left hq hvu.le)) hA))
  field_simp
  ring

theorem finite_geom {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ i ∈ range N, x^i) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  linarith [geom_sum_mul x N, pow_nonneg hx N]

theorem corner_sum {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ f ∈ range N, ∑ t ∈ range N, x^f * x^t) ≤ (1/(1-x))^2 := by
  rw [← sum_mul_sum, ← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hx _) (finite_geom hx hx1 N) 2

/-- Split off a summable corner even when no random trials are available. -/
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


/-- The mask average retains both geometric coordinates in the loss term.
Here n is the actual number of sites, and f + b counts untouched rows.
The input hF will come from iterate_offset with m = min k w. -/
theorem average_offset {γ κ c D ρ : ℝ} {n N L b f t w : ℕ}
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hk : 0 < κ) (hr : 0 ≤ ρ)
    (hc : 0 < c) (hck : c ≤ κ) (hrate : 2*c * D ≤ (1-exp (-κ))*ρ/2)
    (hL : (L:ℝ) ≤ D*N) (hn : (n:ℝ) ≤ D*N^2) (hw : w ≤ L)
    (hb : ρ*N ≤ ((f+b : ℕ) : ℝ))
    {A z : ℝ} (hA : 0 ≤ A) (F : ℕ → ℝ)
    (hF : ∀ k ≤ b, F k ≤ A * (z + exp (-(1:ℝ)/3)^(f+t) * exp (-κ*(min k w : ℕ))))
    (hbase : exp (-(1:ℝ)/3) ≤ exp (-κ)) :
    let x := exp (-(1-exp (-κ))/2)
    trials (1-(1-γ)^N) b F ≤
      A * (z + exp (-c*w) + (exp (-c*w) + exp (-c*(n*γ))) * (x^f*x^t)) := by
  intro x
  let a := exp (-κ)
  let p := 1-(1-γ)^N
  have ha : 0 ≤ a := (exp_pos _).le
  have ha1 : a ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨hp,hp1⟩ := success_bounds hg hg1 N
  have hstep (k : ℕ) (h : k ≤ b) :
      F k ≤ A*(z + exp (-κ*w)) + (A*a^(f+t))*a^k := by
    have aux : exp (-(1:ℝ)/3)^(f+t) * exp (-κ*(min k w : ℕ)) ≤
        exp (-κ*w) + a^(f+t)*a^k := by
      rcases le_total k w with hkw|hwk
      · rw [min_eq_left hkw, mul_comm (-κ), exp_nat_mul]
        exact le_add_of_nonneg_of_le (exp_pos _).le
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hbase _) (pow_nonneg ha _))
      · rw [min_eq_right hwk]
        exact le_add_of_le_of_nonneg
          (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ (exp_pos _).le (hbase.trans ha1)))
          (by positivity)
    exact (hF k h).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl aux) hA).trans_eq
      (by ring))
  refine (trials_mono hp hp1 b hstep).trans ?_
  rw [trials_geometric, mul_assoc A (a^(f+t)), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hA
  have hcw : exp (-κ*w) ≤ exp (-c*w) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hck) (by positivity))
  refine add_le_add (add_le_add le_rfl hcw) ?_
  let u := c * min (L:ℝ) (n*γ)
  have hsc : 2*u ≤ (1-a)*p*((f+b : ℕ) : ℝ) := by
    unfold u
    rw [← mul_assoc]
    exact physical_scale hg hg1 ha1 hr (by positivity) hrate hL hn hb
  refine (split_exponent ha ha1 hp hp1 b f t hsc).trans ?_
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ x^f*x^t by unfold x; positivity)
  unfold u
  rcases le_total (L:ℝ) (n*γ) with h|h
  · rw [min_eq_left h]
    refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    have hwl : (w:ℝ) ≤ L := by exact_mod_cast hw
    linarith [mul_le_mul_of_nonneg_left hwl hc.le]
  · rw [min_eq_right h, ← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- Shrink the *window* exponent only. This step cannot absorb an n factor
in front of the independent loss term. -/
theorem absorb_window {E A n c w γ : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ c)
    (hg : 0 ≤ γ) (hA : 1 ≤ A) (hTV : E ≤ 1)
    (h : E ≤ A * (n^3 * exp (-c*w) + exp (-c*(n*γ)))) :
    E ≤ A * (n * exp (-(c/3)*w) + exp (-(c/3)*(n*γ))) := by
  have hn0 : 0 ≤ n := by linarith
  have hA0 : 0 ≤ A := by linarith
  let y := n * exp (-(c/3)*w)
  have hy : 0 ≤ y := by unfold y; positivity
  rcases le_total 1 y with hbig|hsmall
  · exact hTV.trans (one_le_mul_of_one_le_of_one_le hA
      (hbig.trans (le_add_of_nonneg_right (exp_pos _).le)))
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA0)
  · have eq : n^3 * exp (-c*w) = y^3 := by
      unfold y
      rw [mul_pow, ← exp_nat_mul]
      push_cast
      congr 2
      ring
    rw [eq]
    exact pow_le_of_le_one hy hsmall (by decide : (3:ℕ) ≠ 0)
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hn0 hg))

end
end Paper.Seeded.BandTail
