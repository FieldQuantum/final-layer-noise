import Paper.CyclePrecisionFixed

/-!
# Cost and probability at inverse-polynomial precision

The confidence exponents enter the program only through the integer
ceiling of their sum. Thus no call to a real logarithm or real power
is required by the high-probability marginal sampler.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.OracleInput Paper.CycleColumns Paper.FixedCount Paper.LossCount
open Paper.SpecialUnitary (productHaar)
variable {σ : ℕ → Fin 4} {L d K M A n k : ℕ} {C c γ ε a b : ℝ}

/-- Accept the supplied mask as input, with no rejection overhead. -/
theorem increased_time (d K T j : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L k M : ℕ) (U : Gates σ L d) (z : Raw σ L d),
      let M' := increased (L*L) k M
      let A := allowance d T j (L*L) M'
      Available U A M' z →
      ∀ (R : Finset (Site L)) (seed : KeptTape R M'),
        keptCharge A K M' z R seed ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,h⟩ := keptTime d K T j
  refine ⟨B,2*q,?_⟩
  intro σ L k M U z M' A hz R seed
  have hm : M' ≤ M*(L*L+1) := increased_le _ _ _
  have hb : L*L + M' + 1 ≤ (L*L + M + 1)^2 := by nlinarith
  exact (h σ L M' U z hz R seed).trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb q).trans_eq (pow_mul _ _ _).symm))

def confidenceRequest (n k J : ℕ) := increased n k (n^J)

private theorem power_bound (n J : ℕ) : n + n^J + 1 ≤ 2*(n+1)^(J+1) := by
  have h1 : n+1 ≤ (n+1)^(J+1) := Nat.le_self_pow (by omega) _
  have h2 : n^J ≤ (n+1)^(J+1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  omega

theorem confidence_time (d K T j J : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L k : ℕ) (U : Gates σ L d) (z : Raw σ L d),
      let n := L*L
      let M' := confidenceRequest n k J
      let A := allowance d T j n M'
      Available U A M' z →
      ∀ (R : Finset (Site L)) (seed : KeptTape R M'),
        keptCharge A K M' z R seed ≤ B*(n+1)^q := by
  obtain ⟨B,q,h⟩ := increased_time d K T j
  refine ⟨B*2^q,(J+1)*q,?_⟩
  intro σ L k U z n M' A hz R seed
  apply (h σ L k (n^J) U z hz R seed).trans
  rw [pow_mul, Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (power_bound n J) q)

theorem confidence_precision {x : ℝ} (hn : 1 ≤ n) :
    1 ≤ (n:ℝ)^(-x) * ↑(n^⌈x⌉₊) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := zero_lt_one.trans_le h1
  rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_add h0]
  exact Real.one_le_rpow h1 (by linarith [Nat.le_ceil x])

theorem confidence_rate {Z : ℝ} (hZ : 0 < Z)
    (hn : 2 ≤ n) (hr : Z*(a+b+1)*log n ≤ k) :
    Z * log (2 / ((n:ℝ)^(-(a+b)))) ≤ k := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  apply le_trans _ hr
  rw [log_div (by norm_num) (by positivity),log_rpow hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hZ.le
  linarith [Real.log_le_log (by norm_num) hn']

theorem confidence_of_scale (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ (L k : ℕ), 2 ≤ L*L → k ≤ L*L →
      D * log ↑(L*L) ≤ k →
      let n := L*L
      let M' := confidenceRequest n k ⌈a+b⌉₊
      let μ := productHaar (Index σ L d)
      uniformMean k (fun S => μ.real (failure σ L d K M' S ((n:ℝ)^(-a)))) ≤ (n:ℝ)^(-b) := by
  obtain ⟨Z,hZ,hz⟩ := absorb_factor h.pos h.large
  refine ⟨Z*(a+b+1),by positivity,?_⟩
  intro L k hn hk hr n M' μ
  have hL : 1 ≤ L := by
    by_contra! hL
    have : L = 0 := by omega
    simp [this] at hn
  have hp : 1 ≤ n := by unfold n; omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have he : 0 < (n:ℝ)^(-(a+b)) := Real.rpow_pos_of_pos h0 _
  have he' : (n:ℝ)^(-(a+b)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  have ht := hz n k _ he he' (confidence_rate hZ hn hr)
  apply (fixedBound_tail h hK hL hk he (confidence_precision hp)
    ht _ (rpow_pos_of_pos h0 (-a))).trans
  rw [div_le_iff₀ (rpow_pos_of_pos h0 _), ← rpow_add h0,
    show -b + -a = -(a+b) by ring]

end Paper.CyclePrecision
