import Paper.DepthProofRecursion
import Paper.DepthProofPhysical
import Paper.DepthCountMonotone
import Paper.DepthProofScale

/-!
# The analytic pair recursion before numerical rounding in SM S11

Here Q is the pressure formed from the exact walk counts. To compare the
last Q with the unrounded iterate Y, first replace all earlier pressures
by the last one. The resulting lower bound uses only one Q and a rational
product of pair multipliers, so the final comparison needs just an upper
enclosure of that one Q.
-/

set_option autoImplicit false

namespace Paper.DepthProof.ExactSchedule
open Real Paper.DepthCount.Walk Paper.DepthNumbers
noncomputable section

def run {α : Type} (s : ℕ → ℕ → α → α) (a : α) (τ : ℕ) : α :=
  let n := (τ-2)/2
  let y := s 867 (min n 64) a
  let y := s 954 (min (n-64) 38) y
  let y := s 1040 (min (n-102) 34) y
  let y := s 1127 (min (n-136) 36) y
  let y := s 1214 (min (n-172) 44) y
  s 1300 (min (n-216) 26) y

def lastCode (τ : ℕ) : ℕ :=
  if τ ≤ 130 then 867 else if τ ≤ 206 then 954 else
  if τ ≤ 274 then 1040 else if τ ≤ 346 then 1127 else
  if τ ≤ 434 then 1214 else 1300

theorem last_code (τ : ℕ) : Scheduled (lastCode τ) ∧
    (lastCode τ : ℚ)/1000 = lastTheta τ := by
  unfold lastCode lastTheta
  split_ifs <;> decide +kernel

private theorem run_induction {α β : Type} {s : ℕ → ℕ → α → α} {t : ℕ → ℕ → β → β}
    {a : α} {b : β} {τ : ℕ} (hτ : Admissible τ) (P : ℕ → α → β → Prop)
    (h : P 0 a b)
    (step : ∀ {n y z}, P n y z → ∀ c m, Scheduled c → (m = 0 ∨ c ≤ lastCode τ) →
      P (n+m) (s c m y) (t c m z)) :
    P ((τ-2)/2) (run s a τ) (run t b τ) := by
  let n := (τ-2)/2
  have hn : n ≤ 242 := by have := hτ.range; unfold n; omega
  have h₁ := step h 867 (min n 64) (by decide)
    (by unfold n lastCode; split_ifs <;> omega)
  have h₂ := step h₁ 954 (min (n-64) 38) (by decide)
    (by unfold n lastCode; split_ifs <;> omega)
  have h₃ := step h₂ 1040 (min (n-102) 34) (by decide)
    (by unfold n lastCode; split_ifs <;> omega)
  have h₄ := step h₃ 1127 (min (n-136) 36) (by decide)
    (by unfold n lastCode; split_ifs <;> omega)
  have h₅ := step h₄ 1214 (min (n-172) 44) (by decide)
    (by unfold n lastCode; split_ifs <;> omega)
  have h₆ := step h₅ 1300 (min (n-216) 26) (by decide)
    (by unfold n lastCode; split_ifs <;> omega)
  rw [schedule_length hn] at h₆
  exact h₆

def step (x : ℝ) (c m : ℕ) (Y : ℝ) : ℝ :=
  pressureCost c + (Y - pressureCost c) * pairRatio (theta c + shift x)^m

theorem step_succ (x : ℝ) (c m : ℕ) (Y : ℝ) :
    step x c (m+1) Y =
    pressureCost c + (step x c m Y - pressureCost c) * pairRatio (theta c + shift x) := by
  simp [step, pow_succ, mul_assoc]

def value (x : ℝ) (τ : ℕ) := run (step x) (startCost x) τ

private def factor (c m : ℕ) (r : ℚ) : ℚ :=
  let t := (c : ℚ)/1000
  r * (t / (t + 2*κ))^m

private def multiplier (τ : ℕ) : ℚ := run factor 1 τ

private theorem temperature {c : ℕ} (hc : Scheduled c) : 867/1000 ≤ theta c := by
  have h : (867 : ℝ) ≤ c := by exact_mod_cast code_ge hc
  unfold theta
  linarith

private theorem lower {τ : ℕ} (hτ : Admissible τ) :
    0 ≤ (multiplier τ:ℝ) ∧
    pressureCost (lastCode τ) + (startCost 1 - pressureCost (lastCode τ)) *
      (multiplier τ:ℝ) ≤ value 1 τ := by
  let q := pressureCost (lastCode τ)
  refine run_induction (s := factor) (t := step 1) hτ
    (fun _ r y => 0 ≤ (r:ℝ) ∧ q + (startCost 1 - q) * (r:ℝ) ≤ y) ?_ ?_
  · simp
  intro n r y h c m hc hcl
  have ht : 0 < theta c := by linarith [temperature hc]
  have hp := pow_nonneg (pairRatio_pos ht).le m
  have hu := pow_le_one₀ (pairRatio_pos ht).le (pairRatio_le ht) (n := m)
  have he : (factor c m r:ℝ) = (r:ℝ) * pairRatio (theta c)^m := by
    unfold factor theta pairRatio
    push_cast
    rfl
  rw [he]
  refine ⟨mul_nonneg h.1 hp, ?_⟩
  have hq : 0 ≤ (pressureCost c - q) * (1 - pairRatio (theta c)^m) := by
    rcases hcl with rfl | hcl
    · simp
    rcases hcl.eq_or_lt with hcl | hcl
    · simp [q,hcl]
    exact mul_nonneg (sub_nonneg.mpr (pressureCost_strictAnti (code_ge hc) hcl).le)
      (sub_nonneg.mpr hu)
  simp only [step,shift,log_one,mul_zero,add_zero]
  linarith only [hq, mul_le_mul_of_nonneg_right h.2 hp]

private theorem certificate {τ : ℕ} (hτ : Admissible τ) :
    (9 + multiplier τ) * pressure (lastTheta τ) <
      361/1000 * (487872000 : ℚ)^2 * multiplier τ := by
  rcases hτ with rfl | ⟨b, rfl⟩
  · decide +kernel
  cases b <;> decide +kernel

/-- SM 3214 for the analytic pressure and the unrounded iterate. -/
theorem pressure_small {τ : ℕ} (hτ : Admissible τ) :
    10 * pressureCost (lastCode τ) < value 1 τ := by
  obtain ⟨hr,hy⟩ := lower hτ
  have hq : pressureCost (lastCode τ) ≤ (pressure (lastTheta τ):ℝ) := by
    rw [← (last_code τ).2]
    exact (pressure_bounds _ (last_code τ).1).2
  have h := (Rat.cast_lt (K := ℝ)).mpr (certificate hτ)
  push_cast at h
  have hs := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hq (show 0 ≤ 9 + (multiplier τ:ℝ) by positivity)) h
  unfold startCost at hy
  linarith only [hs, hy]

/-- Rounding each individual pressure up, as in the numerical check, can
only increase the schedule value. -/
theorem le_baseline {τ : ℕ} (hτ : Admissible τ) :
    value 1 τ ≤ (baseline τ:ℝ) := by
  have h := run_induction (s := step 1) (t := fun c => phase ((c:ℚ)/1000))
    (a := startCost 1) (b := 361/1000 * 487872000^2) hτ
    (fun _ y z => y ≤ (z:ℝ)) (by norm_num [startCost])
  have hh : ∀ {y : ℝ} {z : ℚ}, y ≤ (z:ℝ) → ∀ c m,
      Scheduled c → (m = 0 ∨ c ≤ lastCode τ) →
      step 1 c m y ≤ (phase ((c:ℚ)/1000) m z:ℝ) := by
    intro y z hy c m hc _
    have ht : 0 < theta c := by linarith [temperature hc]
    have hp := pow_nonneg (pairRatio_pos ht).le m
    have hu := pow_le_one₀ (pairRatio_pos ht).le (pairRatio_le ht) (n := m)
    have hq : pressureCost c ≤ (pressure ((c:ℚ)/1000):ℝ) := (pressure_bounds _ hc).2
    have he : (phase ((c:ℚ)/1000) m z:ℝ) = pressure ((c:ℚ)/1000) +
        ((z:ℝ) - pressure ((c:ℚ)/1000)) * pairRatio (theta c)^m := by
      unfold phase theta pairRatio
      push_cast
      rfl
    rw [he]
    simp only [step,shift,log_one,mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_right hy hp,
      mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu)]
  simpa only [value,run,baseline,Nat.cast_ofNat] using h (fun {_ _ _} => hh)

private theorem nonneg {c : ℕ} (hc : Scheduled c) : 0 ≤ pressureCost c := by
  have hr := ratio_pos c
  have h₁ := sub_pos.mpr (ratio_lt_one hc)
  have h₂ := sub_pos.mpr (pow_lt_one₀ hr.le (ratio_lt_one hc) (by decide : (2:ℕ) ≠ 0))
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h₀ : 0 ≤ c0 c := by
    unfold c0
    exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
      (div_nonneg (pow_nonneg hr.le _) (mul_nonneg (by norm_num) h₂.le))
  have hp : 0 ≤ c1 c := by
    unfold c1
    exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
      (div_nonneg (pow_nonneg hr.le _) (mul_nonneg (by norm_num) h₁.le))
  have hj : 0 ≤ c2 c := add_nonneg
    (div_nonneg hr.le (sq_nonneg _)) (div_nonneg hr.le h₁.le)
  unfold pressureCost
  exact add_nonneg (add_nonneg (add_nonneg hl
    (mul_nonneg (sq_nonneg _) h₀)) (mul_nonneg (by norm_num) hp))
    (mul_nonneg (by norm_num) hj)

private theorem comparison {x : ℝ} {τ : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ) :
    0 ≤ value 1 τ ∧ value x τ ≤ exp (4*log x + ((τ-2)/2 : ℕ)*shiftCost x) * value 1 τ := by
  refine run_induction (s := step 1) (t := step x) hτ
    (fun n Y y => 0 ≤ Y ∧ y ≤ exp (4*log x + n*shiftCost x)*Y) ?_ ?_
  · simp only [Nat.cast_zero,zero_mul,add_zero]
    rw [show (4:ℝ) = (4:ℕ) by norm_num, exp_nat_mul, exp_log (by linarith : 0 < x)]
    unfold startCost
    constructor
    · positivity
    · exact le_of_eq (by ring)
  intro n Y y h c m hc _
  have hq := nonneg hc
  have ht : 0 < theta c := by linarith [temperature hc]
  have hs := shift_nonneg hx
  have hts := add_pos_of_pos_of_nonneg ht hs
  have hu := pow_le_one₀ (pairRatio_pos ht).le (pairRatio_le ht) (n := m)
  have hp := pow_nonneg (pairRatio_pos ht).le m
  simp only [step,show shift 1 = 0 by simp [shift],add_zero,Nat.cast_add,add_mul,
    ← add_assoc,exp_add (4 * _ + _)]
  constructor
  · linarith only [mul_nonneg h.1 hp,mul_nonneg hq (sub_nonneg.mpr hu)]
  have hl := log_nonneg hx
  have hb := shiftCost_nonneg hx
  have hT : 1 ≤ exp (4 * log x + n * shiftCost x) := one_le_exp_iff.mpr (by positivity)
  have hE : 1 ≤ exp (m * shiftCost x) := one_le_exp_iff.mpr (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right h.2 (pow_nonneg (pairRatio_pos hts).le m)
  have h₂ := pow_le_pow_left₀ (pairRatio_pos hts).le (pairRatio_shift (temperature hc) hx) m
  rw [mul_pow, ← exp_nat_mul] at h₂
  have h₃ := pow_le_pow_left₀ (pairRatio_pos ht).le (pairRatio_mono ht
    (le_add_of_nonneg_right hs)) m
  have h₄ := le_mul_of_one_le_left (mul_nonneg hq (sub_nonneg.mpr hu))
    (one_le_mul_of_one_le_of_one_le hT hE)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_nonneg (exp_pos (4 * log x + n * shiftCost x)).le h.1),
    mul_le_mul_of_nonneg_left h₃ hq,h₄]

theorem shifted_prefix {x : ℝ} {τ : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ) :
    value x τ ≤ exp (a₁ τ * log x) * value 1 τ := by
  obtain ⟨hn,h⟩ := comparison hx hτ
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hn)
  have hm : 2 * (((τ-2)/2 : ℕ) : ℝ) ≤ τ := by
    exact_mod_cast (show 2*((τ-2)/2) ≤ τ by omega)
  have hs := mul_le_mul_of_nonneg_right hm (shiftCost_nonneg hx)
  calc
    _ ≤ 4 * log x + τ * shiftCost x / 2 := by linarith only [hs]
    _ = _ := by unfold a₁ shiftCost shift; ring

/-- The exact Y from the unshifted recursion suffices at every depth. -/
theorem shifted_bound {x : ℝ} {τ : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ)
    (m : ℕ) (hm : (τ:ℝ) * (x-1) ≤ 2 * (m:ℝ)) :
    step x (lastCode τ) m (value x τ) ≤ value 1 τ := by
  let q := pressureCost (lastCode τ)
  let B := a₂ τ * log x
  have hq : 10*q ≤ value 1 τ := (pressure_small hτ).le
  have hn : 0 ≤ value 1 τ := (comparison hx hτ).1
  have ht : 0 < (lastTheta τ:ℝ) := by linarith [(last_theta_range τ).1]
  have hl := log_nonneg hx
  have hk := kappa_pos
  have hb : 1 ≤ exp B := one_le_exp_iff.mpr (by unfold B a₂; positivity)
  have hp := (Rat.cast_lt (K := ℝ)).mpr hτ.power
  push_cast at hp
  have ha : a₁ τ * log x ≤ 9/10 * B := by
    unfold B
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.le hl
  have hcv := convexOn_exp.2 (Set.mem_univ B) (Set.mem_univ 0)
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hcv
  have hex := (shifted_prefix hx hτ).trans
    (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr ha).trans hcv) hn)
  have hsub : value x τ - q ≤ exp B * (value 1 τ - q) := by
    linarith only [hex, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb)]
  have hdiff : 0 ≤ value 1 τ - q := by linarith only [hq,hn]
  have hθ : theta (lastCode τ) = (lastTheta τ:ℝ) := by
    rw [← (last_code τ).2]
    unfold theta
    push_cast
    rfl
  unfold step
  rw [hθ]
  have hp' := pow_nonneg (pairRatio_pos (add_pos_of_pos_of_nonneg ht (shift_nonneg hx))).le m
  have hextra : exp B * (value 1 τ - q) * pairRatio ((lastTheta τ:ℝ) + shift x)^m ≤
      exp B * (value 1 τ - q) * exp (-B) :=
    mul_le_mul_of_nonneg_left (extra_discount hx τ m hm) (mul_nonneg (exp_pos _).le hdiff)
  rw [mul_right_comm _ _ (exp (-B)),← exp_add,add_neg_cancel,exp_zero,one_mul] at hextra
  change q + (value x τ - q) * _ ≤ _
  linarith only [hextra, mul_le_mul_of_nonneg_right hsub hp']

end
end Paper.DepthProof.ExactSchedule

/-!
# The physical split bound with the analytic pressure

The logarithmic recursion for an actual front implies the same upper
bound with Y computed before rounding. Boundary terms are subtracted
from each logarithm at the same index at which the wire was released.
-/

set_option autoImplicit false

namespace Paper.DepthProof.ExactSchedule

open Real Paper.DepthCount.Walk Paper.DepthNumbers Paper.DepthGeometry
open FinalLayer Paper.ShellCut
noncomputable section

variable {x : ℝ} {τ n : ℕ} {M : ℕ → ℝ}

/-- One step after separating the boundary and wire costs. -/
private structure Evolution (x : ℝ) (τ n : ℕ) (M : ℕ → ℝ) : Prop where
  depth : 1 ≤ x
  base : M 0 ≤ startCost x
  pair : ∀ i, i+2 ≤ n → ∀ c, Scheduled c → c ≤ lastCode τ →
    ∀ y, M i ≤ y → pressureCost c ≤ y → M (i+2) ≤ step x c 1 y

private theorem Evolution.pairs (h : Evolution x τ n M)
    {i k c : ℕ} (hlen : 2*(i+k) ≤ n) (hc : Scheduled c) (hl : c ≤ lastCode τ)
    {y : ℝ} (hy : M (2*i) ≤ y) (hq : pressureCost c ≤ y) :
    M (2*(i+k)) ≤ step x c k y ∧ pressureCost c ≤ step x c k y := by
  have ht : 0 < theta c := by
    have hh : (0:ℝ) < c := by exact_mod_cast (show 0 < c by have := code_ge hc; omega)
    unfold theta
    positivity
  have hp := pairRatio_pos (add_pos_of_pos_of_nonneg ht (shift_nonneg h.depth))
  induction k with
  | zero => simpa [step] using And.intro hy hq
  | succ k ih =>
    obtain ⟨hy',hq'⟩ := ih (by omega)
    rw [step_succ,show 2*(i+(k+1)) = 2*(i+k)+2 by omega]
    refine ⟨?_, le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq') hp.le)⟩
    exact (h.pair _ (by omega) _ hc hl _ hy' hq').trans_eq (by simp [step])

private structure Stage (M : ℕ → ℝ) (τ i c : ℕ) (y : ℝ) : Prop where
  mass : M (2*i) ≤ y
  lower : pressureCost c ≤ y
  terminal : pressureCost (lastCode τ) ≤ y

private theorem decreasing {a b : ℕ} (ha : 867 ≤ a) (hab : a ≤ b) :
    pressureCost b ≤ pressureCost a := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  exact (pressureCost_strictAnti ha h).le

private theorem Evolution.segment (h : Evolution x τ n M) {i k b : ℕ} {y : ℝ}
    (s : Stage M τ i b y) (hlen : 2*(i+k) ≤ n) (c : ℕ)
    (hc : Scheduled c) (hb : 867 ≤ b ∧ b ≤ c) (hl : c ≤ lastCode τ ∨ k = 0) :
    Stage M τ (i+k) c (step x c k y) := by
  have hq := (decreasing hb.1 hb.2).trans s.lower
  rcases hl with hl | rfl
  · obtain ⟨hm,hp⟩ := h.pairs hlen hc hl s.mass hq
    exact ⟨hm,hp,(decreasing (code_ge hc) hl).trans hp⟩
  simpa only [Nat.add_zero,show step x c 0 y = y by simp [step]] using
    (show Stage M τ i c y from ⟨s.mass,hq,s.terminal⟩)

private theorem shorter {a b n : ℕ} (h : 2*(a+b) ≤ n) : 2*a ≤ n := by omega

private theorem eligible {τ : ℕ} (hτ : Admissible τ) :
    let k := (τ-2)/2
    1040 ≤ lastCode τ ∧
    (1127 ≤ lastCode τ ∨ min (k-136) 36 = 0) ∧
    (1214 ≤ lastCode τ ∨ min (k-172) 44 = 0) ∧
    (1300 ≤ lastCode τ ∨ min (k-216) 26 = 0) := by
  rcases hτ with rfl | ⟨b,rfl⟩
  · decide +kernel
  cases b <;> decide +kernel

private theorem Evolution.finish (h : Evolution x τ n M) (hτ : Admissible τ)
    (m : ℕ) (hn : n = 2*((τ-2)/2+m)) (hm : (τ:ℝ) * (x-1) ≤ 2 * (m:ℝ)) :
    M n ≤ value 1 τ := by
  have hx := h.depth
  have hl : pressureCost 867 ≤ startCost x :=
    initial_above.le.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
  have h₀ : Stage M τ 0 867 (startCost x) :=
    ⟨h.base,hl,(decreasing le_rfl (code_ge (last_code τ).1)).trans hl⟩
  let k := (τ-2)/2
  have hk : k ≤ 242 := by unfold k; have := hτ.range; omega
  have hlen := schedule_length hk
  have l₆ := (Nat.mul_le_mul_left 2 hlen.le).trans (shorter hn.ge)
  have l₅ := shorter l₆
  have l₄ := shorter l₅
  have l₃ := shorter l₄
  have l₂ := shorter l₃
  have l₁ := shorter l₂
  obtain ⟨hc,h₄',h₅',h₆'⟩ := eligible hτ
  have h₁ := h.segment h₀ l₁ 867 (by decide) (by decide)
    (.inl ((by decide : 867 ≤ 1040).trans hc))
  have h₂ := h.segment h₁ l₂ 954 (by decide) (by decide)
    (.inl ((by decide : 954 ≤ 1040).trans hc))
  have h₃ := h.segment h₂ l₃ 1040 (by decide) (by decide)
    (.inl hc)
  have h₄ := h.segment h₃ l₄ 1127 (by decide) (by decide)
    h₄'
  have h₅ := h.segment h₄ l₅ 1214 (by decide) (by decide)
    h₅'
  have h₆ := h.segment h₅ l₆ 1300 (by decide) (by decide)
    h₆'
  rw [hlen] at h₆
  have hf := (h.pairs hn.ge (last_code τ).1 le_rfl h₆.mass h₆.terminal).1
  rw [← hn] at hf
  exact hf.trans (shifted_bound hx hτ m hm)

private theorem remove_cost {C : ℝ} {σ : ℕ → Fin 4} {g : ℕ → ℝ} (hσ : Cyclic σ)
    (hx : 1 ≤ x) (hc : 0 ≤ C) (hg : ∀ m, 0 ≤ g m)
    (h₀ : M 0 ≤ startCost x) (τ : ℕ)
    (h : ∀ i < n, ∀ c, Scheduled c →
      M (i+1) ≤ mix (kind σ i) (theta c + shift x) (M i) (pressureCost c + C) +
        364/1000*g (n-i)) :
    Evolution x τ n (fun i => M i - C - wireAccum (lastDiscount x τ) g n i) := by
  have single (i : ℕ) (hi : i < n) (c : ℕ) (hs : Scheduled c) (hl : c ≤ lastCode τ)
      (y : ℝ) (hy : M i - C - wireAccum (lastDiscount x τ) g n i ≤ y) :
      M (i+1) - C - wireAccum (lastDiscount x τ) g n (i+1) ≤
        mix (kind σ i) (theta c + shift x) y (pressureCost c) := by
    have hp : 0 < theta c + shift x := by
      have hh : (0:ℝ) < c := by exact_mod_cast (show 0 < c by have := code_ge hs; omega)
      exact add_pos_of_pos_of_nonneg (by unfold theta; positivity) (shift_nonneg hx)
    have ht : theta c + shift x ≤ (lastTheta τ:ℝ) + shift x := by
      rw [← (last_code τ).2]
      unfold theta
      push_cast
      gcongr
    have hw := wireAccum_nonneg (discount_pos (hp.trans_le ht)).le hg n i
    have hu := mix_overhead hp ht hw (kind σ i) y (pressureCost c) C
    have hm := mul_le_mul_of_nonneg_left
      (show M i ≤ y+C+wireAccum (lastDiscount x τ) g n i by linarith only [hy])
      (sub_nonneg.mpr (eta_le_one (kind σ i) hp))
    have he := h i hi c hs
    rw [wireAccum_succ hi]
    unfold lastDiscount mix at *
    linarith only [hu,hm,he]
  constructor
  · exact hx
  · rw [wireAccum_zero]
    linarith only [hc,h₀]
  intro i hi c hs hl y hy hq
  have h₁ := single i (by omega) c hs hl y hy
  have h₂ := single (i+1) (by omega) c hs hl _ h₁
  have hp : 0 < theta c + shift x := by
    have hh : (0:ℝ) < c := by exact_mod_cast (show 0 < c by have := code_ge hs; omega)
    exact add_pos_of_pos_of_nonneg (by unfold theta; positivity) (shift_nonneg hx)
  rw [kind_succ hσ] at h₂
  simpa only [step,pow_one] using h₂.trans (mix_pair hp _ hq)

variable {σ : ℕ → Fin 4} {V : Box} {I : Finset Incidence} {L ℓ d : ℕ} {U : Labels}

/-- An actual retained sequence of layers satisfies the unrounded split
estimate whenever its cuts have the required shape. -/
theorem split (hσ : Cyclic σ) (hd : 550 ≤ d) (hτ : Admissible τ)
    (hV : V.sites ⊆ grid L) (hU : U ⊆ V.sites)
    (hℓ : 1320 * scale d ≤ ℓ)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3)
    (hsize : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000 * (scale d)^2)
    (hs : ∀ t, ContourShape.Slice ℓ V I (remaining σ d t)) :
    splitZ V.sites U (reverseLayers σ L d V I) (outputLayers d τ) *
      exp ((3/1000 + 5/100)*(I.card:ℝ)*ℓ) ≤
      exp (value 1 τ + (wire τ:ℝ) * √(scale d) * I.card * ℓ) := by
  obtain ⟨hq,_,hn,_⟩ := split_valid hd hτ
  have ht : inputLayers d τ + (interpLayers d τ + 2) = d := hn ▸ hq
  have hf := slice_front hV ht σ I
  have hw := wire_budget hσ (by omega : interpLayers d τ < d) hwidth V
  have hx := scale_ge hd
  have hclock := cyclic_clock hσ (inputLayers d τ)
  have h₀ := hf.first_coefficient hx (ContourPressure.active_area hsize)
  let w := weighted (clock σ (inputLayers d τ)) (slice σ d V I (inputLayers d τ))
    (offset (layers σ L d V I) (inputLayers d τ))
  have h := remove_cost (n := interpLayers d τ) hclock hx
    (show 0 ≤ 35/100 * (I.card:ℝ) * ℓ by positivity) hw.nonneg
    (M := fun i => log (w i)) (h₀.1.trans h₀.2.le) τ
  have hrun := h (by
    intro i hi c hc
    rw [slice_fresh ht i hi.le]
    have hcut := hs (inputLayers d τ + i + 1)
    exact hf.recurrence_log hclock hi hc hx (Nat.cast_nonneg I.card) (by linarith : (1320:ℝ) ≤ ℓ)
      (ContourPressure.box_area hsize) (ContourPressure.perimeter hsize)
      (by push_cast; exact le_rfl) hcut.chart hcut.island)
  obtain ⟨m,hm,hm'⟩ := extra_pairs hd hτ
  have hl := hrun.finish hτ m hm hm'
  unfold w at hl
  have hc := hw.bound hx hℓ (Nat.cast_nonneg _) τ
  rw [← hn]
  apply (mul_le_mul_of_nonneg_right (split_terminal ht hU hf) (exp_pos _).le).trans
  rw [← exp_log (weighted_pos _ _ _ _),← exp_add,← exp_add,exp_le_exp]
  linarith only [hl,hc]

/-- The first line of SM 3245 for the actual forward and reverse layers.
The exponential form also covers a record of zero mass. -/
theorem record_bound {A J R : Labels} {h F : ℝ} {allowed : Labels → Prop}
    (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hV : V.sites ⊆ grid L) (hA : A ⊆ V.sites)
    (hℓ : 1320 * scale d ≤ ℓ) (h₀ : 0 ≤ h)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3)
    (hsize : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000 * (scale d)^2)
    (p : Passes (scale d) ℓ I.card F τ) (hJ : J.card ≤ 4*I.card)
    (hR : ∀ t, R ⊆ active V I (remaining σ d t))
    (hs : ∀ t, ContourShape.Slice ℓ V I (remaining σ d t))
    (hper : Periods V.sites R A J (reverseLayers σ L d V I) d (outputLayers d τ)
      (inputLayers d τ) allowed (demand I.card F h)) :
    (2:ℝ)^J.card * mass d V.sites A J (backward σ L d V I) allowed ≤
      exp (value 1 τ + (wire τ:ℝ) * √(scale d) * I.card * ℓ -
        scale d * (rate τ:ℝ) * demand I.card F h - 5/100 * (I.card:ℝ) * ℓ) := by
  obtain ⟨ht,hq,hn,hrate⟩ := split_valid hd p.admissible
  have hz := split hσ hd p.admissible hV (show A \ J ⊆ V.sites from
    Finset.sdiff_subset.trans hA) hℓ hwidth hsize hs
  have hcore := core_sweep hσ hV hR ht (by omega)
  have hr := reverse_mass ((Nat.add_comm _ _).trans ht)
    (cyclic_clock (CycleCircuit.reverseAt_cyclic hσ d) _) hcore hq
    (fun i _ => reverseLayers_internal σ L d V I i)
    (demand_nonneg _ _ h₀) hper
  rw [through_reverseLayers] at hr
  have hj : (J.card:ℝ) ≤ 4*(I.card:ℝ) := by exact_mod_cast hJ
  have hl : (1320:ℝ) ≤ ℓ := by linarith [scale_ge hd]
  refine (mul_le_mul (idle_bound hj p.nonneg hl) hr (mass_nonneg _ _ _ _ _ _)
    (exp_pos _).le).trans ?_
  have hZ := mul_le_mul_of_nonneg_right hz (exp_pos
    (-((κ:ℝ) * ((inputLayers d τ:ℝ)-7) * demand I.card F h) - 5/100 * I.card * ℓ)).le
  refine le_trans ?_ (hZ.trans ?_)
  · apply le_of_eq
    rw [mul_left_comm, mul_assoc (splitZ _ _ _ _), ← exp_add, ← exp_add]
    congr 2
    ring
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hrate (demand_nonneg I.card F h₀)]

/-- The margin in the text, retaining the positive part. -/
theorem analytic_margin (b : Band) :
    let r := table b
    (90064/1000000:ℝ) < 996/1000 * (rate r.τ:ℝ) - (wire r.τ:ℝ) * r.p -
      min (15 / (379/100)) (15 * 6000 / (r.a:ℝ)) -
        max (value 1 r.τ-2100) 0 / r.a := by
  intro r
  have ha : 0 < (r.a:ℝ) := by exact_mod_cast (table_certificate b).1
  have hlo : (2100:ℝ) ≤ baseline r.τ := by exact_mod_cast table_Y_lower b
  have hhi : value 1 r.τ ≤ (baseline r.τ:ℝ) := le_baseline (.inr ⟨b,rfl⟩)
  have hmax : max (value 1 r.τ-2100) 0 ≤ (baseline r.τ:ℝ)-2100 :=
    max_le (sub_le_sub_right hhi _) (sub_nonneg.mpr hlo)
  have h := (Rat.cast_lt (K := ℝ)).mpr (table_baseline b).2.2
  unfold margin at h
  push_cast at h
  exact h.trans_le (sub_le_sub_left (div_le_div_of_nonneg_right hmax ha.le) _)

end
end Paper.DepthProof.ExactSchedule
