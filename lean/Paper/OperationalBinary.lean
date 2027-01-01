import Paper.OperationalCostResult
import Paper.AccuracyScan

/-!
# The direct loops at a binary accuracy, with the printed loss condition

There is no exact reciprocal or real logarithm in the choice of parameters.
We read through the first nonzero fractional digit, then charge the same
gate queries and loops as in the supplied-integer model. Only in the proof
of the time bound do we use the auxiliary tolerance 1/M and double c.
The sampling error is bounded at the original tolerance and constants.
-/

set_option autoImplicit false
namespace Paper.OperationalBinary
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.ChannelsConcrete Paper.Sampler Paper.OracleInput
open Paper.SpecialUnitary (embed productHaar)
open Paper.AccuracyInput (Represents first_exists read_spec budget)
variable {C c γ ε : ℝ} {n M : ℕ} {b : ℕ → Bool}

theorem auxiliary (hC : 1 ≤ C) (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 1 ≤ ε*M) (hu : (M:ℝ) ≤ 2/ε) (hr : log (4*C/ε)/c ≤ ↑n*γ) :
    0 < 1/(M:ℝ) ∧ 1/(M:ℝ) ≤ 1 ∧ ⌈1/(1/(M:ℝ))⌉₊ = M ∧
      log (4*C/(1/(M:ℝ)))/(2*c) ≤ ↑n*γ := by
  have hM : 1 ≤ (M:ℝ) := hl.trans (mul_le_of_le_one_left (by positivity) he')
  have hmp : (0:ℝ) < M := by linarith
  have hp : 0 < C := by linarith
  have h2 : 2 ≤ 4*C/ε := (le_div_iff₀ he).mpr (by linarith)
  have hlog : log (4*C/(1/(M:ℝ))) ≤ log ((4*C/ε) * 2) := by
    apply log_le_log (by positivity)
    rw [one_div, div_inv_eq_mul, show 4*C/ε*2 = 4*C*(2/ε) by ring]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  rw [Real.log_mul (by positivity) (by norm_num)] at hlog
  have ht := (div_le_iff₀ hc).mp hr
  refine ⟨by positivity, (div_le_iff₀ hmp).mpr (by simpa using hM), by simp, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).mpr
  linarith [log_le_log (by norm_num) h2]

theorem scan_cost (h : ∃ i, b i = true) (hn : 1 ≤ n) (d : ℕ) :
    let x := AccuracyInput.read b h
    x.2 ≤ 40 * (request d n x.1)^2 := by
  intro x
  have hx : x.1 = 2^(Nat.find h+1) := (read_spec h).1
  have hp : 0 < x.1 := by rw [hx]; positivity
  have hu : Nat.find h + 1 ≤ Nat.log2 (n*x.1) :=
    (Nat.le_log2 (Nat.mul_pos hn hp).ne').mpr
      (hx.symm.trans_le (Nat.le_mul_of_pos_left _ hn))
  have hb := noise_request d n x.1
  unfold bits scale at hb
  apply (read_spec h).2.trans
  rw [Nat.mul_comm (Nat.find h+1),sq, ← Nat.mul_assoc 40 (request d n x.1)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

private theorem total {D B q r z w : ℕ} (hu : r ≤ 40*(D*n)^2)
    (hv : z ≤ 3*B*(n+1)^q*2^w) :
    r+z ≤ (40*D^2+3*B)*(n+1)^(q+2)*2^w := by
  rw [Nat.add_mul, Nat.add_mul]
  refine Nat.add_le_add (hu.trans ?_) (hv.trans ?_)
  · rw [mul_pow, ← Nat.mul_assoc]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^w))
    gcongr <;> omega
  · gcongr <;> omega

/-- Every random tape is charged, including the common accuracy scan.
The first output law is conditional on retaining the complement of the
supplied loss set. The second samples the loss set and fills its holes. -/
theorem physical {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      ∀ T j : ℕ, ∃ B q : ℕ,
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L : ℕ} {γ ε : ℝ}, 1 ≤ L → ∀ (he : 0 < ε), ε ≤ 1 →
      ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      ∀ b : ℕ → Bool, ∀ hb : Represents b ε,
      ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ X, (o X).Model (embed X) γ T j) →
      let x := AccuracyInput.read b (first_exists hb he)
      let M := x.1
      let n := L*L
      let w := rows L K M
      let μ := productHaar (Index σ L d)
      let F := fun X => ∑ S, maskWeight γ S *
        tv (marginalDist (born σ L d (embed X)) (univ \ S))
          (LabelWords.empirical (fun s : KeptTape (univ \ S) M =>
            (OperationalCost.keep (o X) K M (univ \ S) s).1))
      let G := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
        (state σ L d (embed X))) (LabelWords.empirical (fun s : Tape L M =>
          (OperationalCost.run (o X) K M none s).1))
      1 ≤ ε*M ∧ (M:ℝ) ≤ 2/ε ∧ (w:ℝ) ≤ 4*K*(2 + log (↑n/ε)/log 2) ∧
      request d n M ≤ digitFactor d (1/(2*c)) * n ∧
      randomBits n M ≤ 2 * digitFactor 0 (1/(2*c)) * n^2 ∧
      (Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε) ∧
      (Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε) ∧
      ∀ X, (∀ (S : Finset (Site L)) (s : KeptTape S M),
        x.2 + (OperationalCost.keep (o X) K M S s).2 ≤ B*(n+1)^q*2^(24*d*(w+d))) ∧
      ∀ s : Tape L M, x.2 + (OperationalCost.run (o X) K M none s).2 ≤
        B*(n+1)^q*2^(24*d*(w+d)) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hK,hW⟩ := width_constant hc C
  refine ⟨C,c,K,hC,hc,hK,?_⟩
  intro T j
  obtain ⟨B,q,h⟩ := RouteCostModel.service_budget hC
    (show 0 < 2*c by positivity) (show 1 ≤ d by omega) K T j
  let D := digitFactor d (1/(2*c))
  refine ⟨40*D^2+3*B,q+2,?_⟩
  intro σ hσ L γ ε hL he he' h₀ h₁ hr b hb o ho hs x M n w μ F G
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hl : 1 ≤ ε*M := (budget hb he (first_exists hb he)).1
  have hu : (M:ℝ) ≤ 2/ε := (budget hb he (first_exists hb he)).2.1
  obtain ⟨ha,hb',hm,hc'⟩ := auxiliary hC hc he he' hl hu hr
  have ht := h σ L γ (1/(M:ℝ)) hL ha hb' h₀ h₁ hc'
  rw [hm] at ht
  obtain ⟨_,hp,hbits,_,_,hkeep,hfull⟩ := ht
  have hs₀ : x.2 ≤ 40*(D*n)^2 :=
    (scan_cost (first_exists hb he) hn d).trans
      (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left hp 2))
  refine ⟨hl,hu,?_,hp,hbits,?_,?_,?_⟩
  · have hw := (Nat.cast_le (α := ℝ)).mpr (rows_bound L K M)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (scale_log hn he hl hu) (by positivity))
  · have hF := ReviewOracle.masked_service (H hσ) hW hL h₀ h₁ he hl hr
      (o := fun _ => o) (fun _ => ho.entries) (fun _ X => (hs X).entries)
    unfold F
    simp only [fun X => (OperationalCost.laws (o X) K M).1]
    exact hF.2
  · have hG := ReviewOracle.filled_accuracy (H hσ) hW hK hL h₀ h₁ he hl hr
    unfold G
    simp only [fun X => (OperationalCost.laws (o X) K M).2.1]
    exact hG.service_mean ho hs
  · intro X
    constructor
    · intro S s
      have ha' := (hkeep _ _ (hs X).entries).2.2 S s
      apply total hs₀
      exact ((OperationalCost.keep_simulates (o X) K M S s).2.trans
        (Nat.mul_le_mul_left 3 ha')).trans_eq (by ring)
    · intro s
      have hb'' := ((hfull _ _ (hs X)).2.2 s).1
      apply total hs₀
      exact ((OperationalCost.run_simulates (o X) K M s).2.trans
        (Nat.mul_le_mul_left 3 hb'')).trans_eq (by ring)

end Paper.OperationalBinary
