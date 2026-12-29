import Unconditional.RowSampler
import Unconditional.ChannelTheory
import Unconditional.FinitePrecision

/-! Unconditional end-to-end sampling theorems for depth-`d` nearest-neighbor 2D
Haar-random quantum circuits under final-layer noise (main text Theorems 1–2,
SM Sec. VII–VIII):
- `unconditional_retained_and_fill`: for every `d ≥ depthThreshold`, there exist
  constants `c, C, K_w > 0` such that for all `2 ≤ L`, `w ≤ L / 4`, `0 ≤ γ ≤ 1`,
  and every fill bias `0 ≤ q ≤ 1`, both the expected mask-averaged retained-marginal
  TV distance and the expected noisy-output TV distance of the width-`w` row-major
  sampler are bounded by `C * n^3 * (exp (-c * w) + exp (-c * (n * γ)))`, and drop
  below `ε / 2` once `w, n * γ ≥ K_w * log (n / ε)` (with `n = L * L`).
- `unconditional_depolarized_sampling`: specialization to single-qubit depolarizing
  noise `q = 1 / 2` (Eqs. 1–4 of the main text).
- `unconditional_channel_sampling`: arbitrary single-qubit CPTP readout channel
  `N : QubitChannel`, after absorbing the effect-diagonalizing unitary `N.diagGate`
  into the last layer of 2-qubit Haar gates, together with strict positivity
  `0 < N.effRate` whenever `¬ N.IsUnital` and the finite-precision `< ε` budget. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

/-- Exact noisy output distribution under erasure rate `γ` and bias-`q` fill. -/
def noisyOutput {L d : ℕ} (u : CircuitSpace L d) (γ q : ℝ) (y : Site L → Bool) : ℝ :=
  push (maskWeight γ) (fun S => push (marginalBorn (univ \ S) u) (retainedFill S q)) y

/-- Width-`w` windowed sequential sampler output under erasure rate `γ` and bias-`q` fill. -/
def winNoisyOutput {L d : ℕ} (u : CircuitSpace L d) (γ q : ℝ) (w : ℕ) (y : Site L → Bool) : ℝ :=
  push (maskWeight γ) (fun S => push (winLaw u S w) (retainedFill S q)) y

/-- Exact noisy output of a single-qubit depolarizing readout channel of rate `γ`. -/
def depolarizedOutput {L d : ℕ} (u : CircuitSpace L d) (γ : ℝ) (y : Site L → Bool) : ℝ :=
  ∑ x : Site L → Bool, circuitBorn u x * ∏ i : Site L, readout (1 - γ / 2) (γ / 2) (x i) (y i)

theorem depolarizedOutput_eq_noisyOutput {L d : ℕ} (u : CircuitSpace L d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (y : Site L → Bool) :
    depolarizedOutput u γ y = noisyOutput u γ (1 / 2) y := by
  have hlo : 0 ≤ γ / 2 := by linarith
  have hle : γ / 2 ≤ 1 - γ / 2 := by linarith
  have hhi : 1 - γ / 2 ≤ 1 := by linarith
  have hme := mask_expansion hlo hle hhi (circuitBorn u) y
  have hr : rate (1 - γ / 2) (γ / 2) = γ := by unfold rate; ring
  have hfill : ∀ S : Finset (Site L),
      maskWeight γ S * retained (circuitBorn u) S y * ∏ i ∈ S, bit (bias (1 - γ / 2) (γ / 2)) (y i) =
      maskWeight γ S * retained (circuitBorn u) S y * ∏ i ∈ S, bit (1 / 2) (y i) := by
    intro S
    rcases hγ0.eq_or_lt with rfl | hpos
    · by_cases hS : S = ∅
      · subst hS; simp
      · have hcard : S.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hS)
        simp [maskWeight, zero_pow hcard]
    · have hb : bias (1 - γ / 2) (γ / 2) = 1 / 2 := by
        unfold bias; rw [hr]; field_simp; ring
      rw [hb]
  rw [depolarizedOutput, hme, hr, powerset_univ]
  rw [sum_congr rfl fun S _ => hfill S]
  rw [noisyOutput, push]
  refine sum_congr rfl fun S _ => ?_
  rw [push_retainedFill_marginalBorn, mul_assoc]

/-- Exact output distribution when measuring the depth-`d` circuit through `N^{⊗ n}`. -/
def channelOutput {L d : ℕ} (N : QubitChannel) (u : CircuitSpace L d) (y : Site L → Bool) : ℝ :=
  povmProb (fun b => circuitState u (fun v => bitToQubit (b v))) (binaryPOVM (fun _ => N.effect0)) y

/-- Width-`w` windowed sequential sampler for an arbitrary single-qubit channel `N`,
defined by absorbing `N.diagGate` into the last layer of 2-qubit gates. -/
def winChannelOutput {L d : ℕ} (N : QubitChannel) (u : CircuitSpace L d) (w : ℕ)
    (y : Site L → Bool) : ℝ :=
  winNoisyOutput (fun g => absorbRotation (fun _ => N.diagGate) g * u g) N.effRate N.effBias w y

private theorem winLaw_nonneg {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L)) (w : ℕ)
    (z : ↥((univ \ S : Finset (Site L))) → Bool) : 0 ≤ winLaw u S w z := by
  unfold winLaw hybLaw
  refine prod_nonneg fun k _ => ?_
  unfold hybFactor; dsimp only; split_ifs with hk hlt
  · exact zero_le_one
  · have hb := condProb_bounds u (preSet L k.1 \ S) (rowMajor L k)
      (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    cases hz : z _ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · have hb := condProb_bounds u (winSet L w k \ S) (rowMajor L k)
      (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    cases hz : z _ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem winLaw_sum_one {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L)) (w : ℕ) :
    ∑ z : ↥((univ \ S : Finset (Site L))) → Bool, winLaw u S w z = 1 := by
  have h := hybLaw_prefixChange u S w
  suffices hs : ∀ t ≤ L * L, ∑ z : ↥((univ \ S : Finset (Site L))) → Bool, hybLaw u S w t z = 1 from
    hs (L * L) le_rfl
  intro t; induction t with
  | zero => intro _; rw [hybLaw_zero]; exact marginalBorn_sum_one _ u
  | succ t ih =>
    intro ht
    rcases h t ht with ⟨heq, _⟩ | ⟨l, μ, a, b, K, _, hK, hp, hq, _⟩
    · rw [← heq]; exact ih (by omega)
    · have hprev := ih (by omega)
      have hsum_push : ∀ (cFn : Fin l → ℝ),
          (∑ z, push μ (fun i => push (bit (cFn i)) (K i)) z) = ∑ i, μ i := fun cFn => by
        simp only [push, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        have h1 : ∀ x : Bool, (∑ z, μ i * (bit (cFn i) x * K i x z)) = μ i * bit (cFn i) x := fun x => by
          rw [← Finset.mul_sum, ← Finset.mul_sum, (hK i).2 x, mul_one]
        rw [sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Fintype.sum_bool]
        simp [bit]
      rw [hp, hsum_push a] at hprev
      rw [hq, hsum_push b, hprev]

private theorem tv_prob_le_one {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hps : ∑ x, p x = 1) (hqs : ∑ x, q x = 1) :
    tv p q ≤ 1 := by
  unfold tv
  have h : (∑ x, |p x - q x|) ≤ ∑ x, (p x + q x) := sum_le_sum fun x _ => by
    have := abs_sub (p x) (q x)
    rwa [abs_of_nonneg (hp x), abs_of_nonneg (hq x)] at this
  rw [sum_add_distrib, hps, hqs] at h
  linarith

private theorem winLaw_measurable {L d : ℕ} (S : Finset (Site L)) (w : ℕ)
    (z : ↥((univ \ S : Finset (Site L))) → Bool) :
    Measurable fun u : CircuitSpace L d => winLaw u S w z := by
  unfold winLaw hybLaw
  refine Finset.measurable_prod _ fun k _ => ?_
  unfold hybFactor; dsimp only; split_ifs with hk hlt
  · exact measurable_const
  · cases hz : z ⟨rowMajor L k, mem_sdiff.mpr ⟨mem_univ _, hk⟩⟩ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte]
    · exact condProb_continuous_meas _ _ _
    · exact measurable_const.sub (condProb_continuous_meas _ _ _)
  · cases hz : z ⟨rowMajor L k, mem_sdiff.mpr ⟨mem_univ _, hk⟩⟩ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte]
    · exact condProb_continuous_meas _ _ _
    · exact measurable_const.sub (condProb_continuous_meas _ _ _)

private theorem tv_nonneg_gen {X : Type*} [Fintype X] (p q : X → ℝ) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

private theorem retained_and_noisy_integrable {L d : ℕ} (w : ℕ) {γ q : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable (fun u : CircuitSpace L d =>
      ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w))
      (circuitMeasure L d) ∧
    Integrable (fun u : CircuitSpace L d =>
      tv (noisyOutput u γ q) (winNoisyOutput u γ q w))
      (circuitMeasure L d) := by
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S := fun S =>
    mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
  have hmw_sum : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    simpa [powerset_univ] using mask_normalized (I := Site L) γ
  have htv_S_m : ∀ S : Finset (Site L),
      Measurable fun u : CircuitSpace L d => tv (marginalBorn (univ \ S) u) (winLaw u S w) := fun S =>
    (Finset.measurable_sum _ fun z _ =>
      meas_abs (((marginalBorn_continuous (univ \ S) z).measurable).sub (winLaw_measurable S w z))).div_const _
  have hkept_m : Measurable fun u : CircuitSpace L d =>
      ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w) :=
    Finset.measurable_sum _ fun S _ => measurable_const.mul (htv_S_m S)
  have hkept_bd : ∀ u : CircuitSpace L d,
      |∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w)| ≤ 1 := by
    intro u
    rw [abs_of_nonneg (sum_nonneg fun S _ => mul_nonneg (hmw_nn S) (tv_nonneg_gen _ _))]
    calc ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w)
        ≤ ∑ S : Finset (Site L), maskWeight γ S * 1 := sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (tv_prob_le_one (marginalBorn_nonneg _ u) (winLaw_nonneg u S w)
            (marginalBorn_sum_one _ u) (winLaw_sum_one u S w)) (hmw_nn S)
      _ = 1 := by simp [hmw_sum]
  have hnoisy_m : Measurable fun u : CircuitSpace L d =>
      tv (noisyOutput u γ q) (winNoisyOutput u γ q w) :=
    (Finset.measurable_sum _ fun y _ => meas_abs <|
      (Finset.measurable_sum _ fun S _ => measurable_const.mul <|
        Finset.measurable_sum _ fun z _ => (marginalBorn_continuous (univ \ S) z).measurable.mul measurable_const).sub
      (Finset.measurable_sum _ fun S _ => measurable_const.mul <|
        Finset.measurable_sum _ fun z _ => (winLaw_measurable S w z).mul measurable_const)).div_const _
  have hnoisy_bd : ∀ u : CircuitSpace L d,
      |tv (noisyOutput u γ q) (winNoisyOutput u γ q w)| ≤ 1 := by
    intro u
    rw [abs_of_nonneg (tv_nonneg_gen _ _)]
    exact (tv_readout hmw_nn (fun S => marginalBorn (univ \ S) u) (fun S => winLaw u S w)
      (fun S => retainedFill S q) (fun S => retainedFill_stochastic S hq0 hq1)).trans
      ((le_abs_self _).trans (hkept_bd u))
  exact ⟨bounded_int hkept_m hkept_bd, bounded_int hnoisy_m hnoisy_bd⟩

set_option maxHeartbeats 400000 in
/-- Unconditional main sampling theorem (all lattice sizes `L ≥ 2`, depths `d ≥ depthThreshold`,
erasure rates `0 ≤ γ ≤ 1`, fill biases `0 ≤ q ≤ 1`, and window widths `w ≤ L / 4`). -/
theorem unconditional_retained_and_fill {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (L w : ℕ) (γ q : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 → 0 ≤ q → q ≤ 1 →
      let n : ℝ := (L * L : ℕ)
      let err := ∫ u : CircuitSpace L d,
        ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w)
        ∂circuitMeasure L d
      (∫ u : CircuitSpace L d, tv (noisyOutput u γ q) (winNoisyOutput u γ q w) ∂circuitMeasure L d) ≤ err ∧
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 := by
  have hd1 : 1 ≤ d := depthThreshold_ge_one.trans hd
  set K := blockSide d
  have hK1 : 1 ≤ K := blockSide_pos d
  let M : ℕ := (40 * d * K) ^ 2
  let Lp : ℝ := ((40 * d * K : ℕ) : ℝ)
  let ρ : ℝ := 1 / 20
  let D : ℝ := ((40 * d * K : ℕ) : ℝ) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hLp : 0 < Lp := by dsimp [Lp]; positivity
  have hρ : 0 < ρ := by norm_num [ρ]
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨c₀, K₀, hc₀, hK₀, H⟩ := sampling_of_regions hM hLp hρ hD
  let C₀ : ℝ := 3 * (16 * exp 1 * exp 1) / 2
  let L₀ : ℕ := 400 * d * K
  let C : ℝ := max C₀ (exp (c₀ * L₀))
  let K_w : ℝ := max K₀ ((L₀ : ℝ) / log 2 + 1)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (exp_pos _) (le_max_right _ _)
  have hKw_pos : 0 < K_w := lt_of_lt_of_le hK₀ (le_max_left _ _)
  refine ⟨c₀, C, K_w, hc₀, hC_pos, hKw_pos, ?_⟩
  intro L w γ q hL2 hw hγ0 hγ1 hq0 hq1 n err
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S := fun S =>
    mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
  have hmw_sum : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    simpa [powerset_univ] using mask_normalized (I := Site L) γ
  have ⟨hkept_int, hnoisy_int⟩ := retained_and_noisy_integrable (L := L) (d := d) w hγ0 hγ1 hq0 hq1
  by_cases hbig : L₀ ≤ L
  · have hL : 20 * d * K ≤ L := by dsimp [L₀] at hbig; linarith
    have hN20 : 20 ≤ numBlocks L d := by
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by dsimp [L₀] at hbig; linarith)
    have hgs := grid_scaling_bounds hd1 hL (by omega : w ≤ L)
    have hh : ρ * (numBlocks L d : ℝ) ≤ ((numBlocks L d / 10 : ℕ) : ℝ) := by
      have h1 : numBlocks L d ≤ 20 * (numBlocks L d / 10) := by omega
      have h2 : (numBlocks L d : ℝ) ≤ 20 * ((numBlocks L d / 10 : ℕ) : ℝ) := by exact_mod_cast h1
      dsimp [ρ]; linarith
    have hstep_int : ∀ i < L * L,
        Integrable (fun u : CircuitSpace L d => ∑ S : Finset (Site L), maskWeight γ S * stepErr w i u S)
          (circuitMeasure L d) := by
      intro i hi
      refine integrable_finset_sum _ fun S _ => ?_
      simp only [stepErr, dif_pos hi]
      split_ifs
      · simp only [mul_zero]; exact integrable_zero _ _ _
      · exact (stat_int (residErr_stat _ _ _ _)).const_mul _
    have hres := H (L * L) (numBlocks L d) w (numBlocks L d / 10) γ
      (CircuitSpace L d) (circuitMeasure L d) (Finset (Site L)) (Site L → Bool)
      (fun S => ↥((univ \ S : Finset (Site L))) → Bool)
      (maskWeight γ) (fun u S t => hybLaw u S w t) (stepErr w) (fun S => retainedFill S q)
      hgs.1 hgs.2.1 hγ0 hγ1 hgs.2.2.1 hgs.2.2.2 hh hmw_nn
      (fun S => retainedFill_stochastic S hq0 hq1)
      (fun u S i hi => hybLaw_prefixChange u S w i hi)
      (by simpa only [hybLaw_zero] using hkept_int)
      (by simpa only [noisyOutput, winNoisyOutput, winLaw, hybLaw_zero] using hnoisy_int)
      hstep_int
      (fun i hi => rowSampler_regionalSite hd hL hN20 hw hi hγ0 hγ1)
    simp only [hybLaw_zero] at hres
    refine ⟨hres.1, hres.2.1.trans ?_, fun ε hε0 hε1 hKw1 hKw2 => hres.2.2 ε
      (by exact_mod_cast (show 2 ≤ L * L by have := Nat.mul_le_mul hL2 hL2; omega)) hε0 hε1
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (log_nonneg (by
        have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show 2 ≤ L * L by have := Nat.mul_le_mul hL2 hL2; omega)
        rw [one_le_div hε0]; linarith))).trans hKw1)
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (log_nonneg (by
        have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show 2 ≤ L * L by have := Nat.mul_le_mul hL2 hL2; omega)
        rw [one_le_div hε0]; linarith))).trans hKw2)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (by positivity))
      (add_nonneg (exp_pos _).le (exp_pos _).le)
  · -- Small-lattice regime `2 ≤ L < L₀`: trivial TV `≤ 1` absorbed into `C` and `K_w`
    push_neg at hbig
    have herr_le1 : err ≤ 1 := by
      have hpt : ∀ u : CircuitSpace L d,
          ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w) ≤ 1 := by
        intro u
        calc _ ≤ ∑ S : Finset (Site L), maskWeight γ S * 1 := sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_left (tv_prob_le_one (marginalBorn_nonneg _ u) (winLaw_nonneg u S w)
                (marginalBorn_sum_one _ u) (winLaw_sum_one u S w)) (hmw_nn S)
          _ = 1 := by simp [hmw_sum]
      exact (integral_mono hkept_int (integrable_const 1) hpt).trans_eq
        (by simp [measureReal_univ_eq_one])
    refine ⟨integral_mono hnoisy_int hkept_int fun u =>
        tv_readout hmw_nn (fun S => marginalBorn (univ \ S) u) (fun S => winLaw u S w)
          (fun S => retainedFill S q) (fun S => retainedFill_stochastic S hq0 hq1), ?_, ?_⟩
    · have hwL : (w : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (show w ≤ L₀ by omega)
      have hexp : exp (-c₀ * (L₀ : ℝ)) ≤ exp (-c₀ * w) := exp_le_exp.mpr (by nlinarith only [hc₀, hwL])
      have hn1 : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ (by dsimp only [n]; exact_mod_cast (show 1 ≤ L * L by have := Nat.mul_le_mul hL2 hL2; omega))
      have hC1 : 1 ≤ C * exp (-c₀ * (L₀ : ℝ)) := by
        have h1 : exp (c₀ * L₀) * exp (-c₀ * (L₀ : ℝ)) = 1 := by
          rw [← exp_add]; simp
        rw [← h1]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
      calc err ≤ 1 := herr_le1
        _ ≤ C * exp (-c₀ * (L₀ : ℝ)) := hC1
        _ ≤ C * n ^ 3 * exp (-c₀ * (L₀ : ℝ)) := by
            have hCn : C ≤ C * n ^ 3 := le_mul_of_one_le_right hC_pos.le hn1
            exact mul_le_mul_of_nonneg_right hCn (exp_pos _).le
        _ ≤ C * n ^ 3 * (exp (-c₀ * w) + exp (-c₀ * (n * γ))) :=
          mul_le_mul_of_nonneg_left (hexp.trans (le_add_of_nonneg_right (exp_pos _).le)) (mul_nonneg hC_pos.le (by linarith only [hn1]))
    · intro ε hε0 hε1 hKw1 _
      have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show 2 ≤ L * L by have := Nat.mul_le_mul hL2 hL2; omega)
      have hlog : log 2 ≤ log (n / ε) := log_le_log (by norm_num) ((le_div_iff₀ hε0).mpr (by linarith only [hn2, hε1]))
      have h1 : (L₀ : ℝ) + log 2 ≤ K_w * log (n / ε) := by
        have h2 : ((L₀ : ℝ) / log 2 + 1) * log 2 = (L₀ : ℝ) + log 2 := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hlog2.ne']
        calc (L₀ : ℝ) + log 2 = ((L₀ : ℝ) / log 2 + 1) * log 2 := h2.symm
          _ ≤ ((L₀ : ℝ) / log 2 + 1) * log (n / ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ ≤ K_w * log (n / ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (hlog2.le.trans hlog)
      have hw_lt : (w : ℝ) < (L₀ : ℝ) := by exact_mod_cast (show w < L₀ by omega)
      linarith

/-- Unconditional Theorem 1: depolarizing final-layer noise (`q = 1 / 2`). -/
theorem unconditional_depolarized_sampling {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
      let n : ℝ := (L * L : ℕ)
      let err := ∫ u : CircuitSpace L d,
        tv (depolarizedOutput u γ) (winNoisyOutput u γ (1 / 2) w) ∂circuitMeasure L d
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 := by
  obtain ⟨c, C, K_w, hc, hC, hKw, H⟩ := unconditional_retained_and_fill hd
  refine ⟨c, C, K_w, hc, hC, hKw, fun L w γ hL2 hw hγ0 hγ1 => ?_⟩
  have h := H L w γ (1 / 2) hL2 hw hγ0 hγ1 (by norm_num) (by norm_num)
  have heq : (fun u : CircuitSpace L d => tv (depolarizedOutput u γ) (winNoisyOutput u γ (1 / 2) w)) =
      fun u => tv (noisyOutput u γ (1 / 2)) (winNoisyOutput u γ (1 / 2) w) :=
    funext fun u => congrArg (fun p => tv p _) (funext fun y => depolarizedOutput_eq_noisyOutput u hγ0 hγ1 y)
  simp only [heq]
  exact ⟨h.1.trans h.2.1, fun ε hε0 hε1 h1 h2 => h.1.trans (h.2.2 ε hε0 hε1 h1 h2)⟩

/-- Unconditional Theorem 2: arbitrary single-qubit CPTP final-layer channel `N`. -/
theorem unconditional_channel_sampling {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
      let n : ℝ := (L * L : ℕ)
      let γ : ℝ := N.effRate
      let err := ∫ u : CircuitSpace L d,
        tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d
      (0 ≤ γ ∧ γ ≤ 1) ∧
      (¬ N.IsUnital → 0 < γ) ∧
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 := by
  have hd4 : 4 ≤ d := depthThreshold_ge_four.trans hd
  obtain ⟨c, C, K_w, hc, hC, hKw, H⟩ := unconditional_retained_and_fill hd
  refine ⟨c, C, K_w, hc, hC, hKw, fun N L w hL2 hw => ?_⟩
  have hb := channel_effRate_bounds N
  have h := H L w N.effRate N.effBias hL2 hw hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  let rot : CircuitSpace L d → CircuitSpace L d :=
    fun u g => absorbRotation (fun _ => N.diagGate) g * u g
  have hchan_eq : ∀ u : CircuitSpace L d, channelOutput N u = noisyOutput (rot u) N.effRate N.effBias := by
    intro u; funext y
    rw [channelOutput, povmProb_eq_mask_expansion, powerset_univ]
    have hborn : bornProb (applyProdUnit (fun _ => N.diagGate)
        (fun b => circuitState u (fun v => bitToQubit (b v)))) = circuitBorn (rot u) := by
      funext z
      have hab := congrFun (circuitState_absorb_rotations hL2 hd4 (fun _ => N.diagGate) u)
        (fun v => bitToQubit (z v))
      let eB : (Site L → Bool) ≃ Config (Site L) := Equiv.piCongrRight fun _ => bitQubitEquiv
      have hsum : applyProdUnit (fun _ => N.diagGate)
          (fun b => circuitState u (fun v => bitToQubit (b v))) z =
          ∑ x : Config (Site L), (∏ v : Site L, N.diagGate.val (bitToQubit (z v)) (x v)) * circuitState u x := by
        rw [applyProdUnit, ← Equiv.sum_comp eB]
        rfl
      rw [bornProb, hsum, hab, circuitBorn]
    rw [hborn]
    rw [noisyOutput, push]
    refine sum_congr rfl fun S _ => ?_
    rw [push_retainedFill_marginalBorn, mul_assoc]
  have hf_meas : Measurable fun u : CircuitSpace L d =>
      tv (noisyOutput u N.effRate N.effBias) (winNoisyOutput u N.effRate N.effBias w) :=
    (Finset.measurable_sum _ fun y _ => meas_abs <|
      (Finset.measurable_sum _ fun S _ => measurable_const.mul <|
        Finset.measurable_sum _ fun z _ => (marginalBorn_continuous (univ \ S) z).measurable.mul measurable_const).sub
      (Finset.measurable_sum _ fun S _ => measurable_const.mul <|
        Finset.measurable_sum _ fun z _ => (winLaw_measurable S w z).mul measurable_const)).div_const _
  have hint_eq : (∫ u : CircuitSpace L d, tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d) =
      ∫ u : CircuitSpace L d, tv (noisyOutput u N.effRate N.effBias) (winNoisyOutput u N.effRate N.effBias w)
        ∂circuitMeasure L d := by
    have hfn : (fun u : CircuitSpace L d => tv (channelOutput N u) (winChannelOutput N u w)) =
        fun u => tv (noisyOutput (rot u) N.effRate N.effBias) (winNoisyOutput (rot u) N.effRate N.effBias w) :=
      funext fun u => by rw [hchan_eq u]; rfl
    rw [hfn]
    exact map_mean (circuitMeasure_absorb_rotations (fun _ => N.diagGate)) hf_meas
  refine ⟨⟨hb.1, hb.2.1⟩, channel_nonunital_effRate_pos N, ?_, ?_⟩
  · rw [hint_eq]; exact h.1.trans h.2.1
  · intro ε hε0 hε1 h1 h2; rw [hint_eq]; exact h.1.trans (h.2.2 ε hε0 hε1 h1 h2)

/-- Full finite-precision `< ε` end-to-end sampling error combining the unconditional
channel-truncation bound with the clipping, Bernoulli-draw, and POVM-perturbation
budgets (SM Sec. VIII.B). -/
theorem unconditional_finite_precision_budget {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ K_w : ℝ, 0 < K_w ∧
    ∀ (N : QubitChannel) (L w : ℕ) (ε e_clip e_draws e_povm : ℝ),
      2 ≤ L → w ≤ L / 4 → 0 < ε → ε ≤ 1 →
      K_w * log (((L * L : ℕ) : ℝ) / ε) ≤ w →
      K_w * log (((L * L : ℕ) : ℝ) / ε) ≤ ((L * L : ℕ) : ℝ) * N.effRate →
      e_clip ≤ ε / 16 → e_draws ≤ 3 * ε / 16 → e_povm ≤ ε / 8 →
      (∫ u : CircuitSpace L d, tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d) +
        e_clip + e_draws + e_povm < ε := by
  obtain ⟨_, _, K_w, _, _, hKw, H⟩ := unconditional_channel_sampling hd
  refine ⟨K_w, hKw, fun N L w ε e_clip e_draws e_povm hL2 hw hε0 hε1 h1 h2 hc hd' hp => ?_⟩
  exact total_error_budget hε0 ((H N L w hL2 hw).2.2.2 ε hε0 hε1 h1 h2) hc hd' hp

end
end FinalLayer.Repaired
