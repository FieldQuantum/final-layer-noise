import Paper.ReleaseCorollaryNonunital

/-!
# Inverse-power accuracy for a fixed nonunital channel

The estimator uses a product of independent finite tapes. The polynomial
bounds below pay for all of them, the binary tolerance scan, the tripling
operation, and rational evaluation. Their exponents may depend on the
requested inverse power but never on the channel or measurement basis.
-/
set_option autoImplicit false
namespace Paper.ReleaseCorollary
open Filter Real FinalLayer
open Paper.Circuit Paper.ReviewBlockorder
open Paper.ObservableCost (repetitions)
open Paper.EffectSampler (Tape)
open Paper.OracleInput (randomBits)
open Paper.NewObservable (bound)

def seedBits (n m : ℕ) := randomBits n (512*m) * repetitions m

/-- The actual seed array averaged in NewObservable.traceError. -/
theorem seed_size (L m : ℕ) :
    Fintype.card (Fin (repetitions m) → Tape L m) = 2^seedBits (L*L) m := by
  rw [Fintype.card_fun,Fintype.card_fin,seedBits,pow_mul,← OracleInput.seed_size]

noncomputable section

private theorem scan_envelope {n A q B v : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (he : 0 < ε) (hA : A ≤ B) (hq : q ≤ v) (hv : 2 ≤ v) :
    bound n A q ε ≤ (↑(B+1192:ℕ):ℝ)*((n:ℝ)+2/ε+1)^v := by
  let X := (n:ℝ)+2/ε+1
  have hX : 1 ≤ X := by unfold X; linarith [show (0:ℝ) ≤ n+2/ε by positivity]
  have hh := pow_le_pow_right₀ hX hv
  have h₁ : (2/ε+1)^2 ≤ X^v :=
    (pow_le_pow_left₀ (by positivity) (by unfold X; linarith [Nat.cast_nonneg (α := ℝ) n]) 2).trans hh
  have h₂ : (2/ε+3)^2 ≤ 9*X^v := by
    have hL : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ (3*X)^2 := pow_le_pow_left₀ (by positivity)
        (by unfold X; linarith [show (0:ℝ) ≤ 2/ε by positivity]) _
      _ = 9*X^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have h₃ : (A:ℝ)*X^q ≤ B*X^v :=
    mul_le_mul (Nat.cast_le.mpr hA) (pow_le_pow_right₀ hX hq) (by positivity) (by positivity)
  change 40*(2/ε+1)^2 + 128*(2/ε+3)^2 + A*X^q ≤ (↑(B+1192:ℕ):ℝ)*X^v
  push_cast
  linarith only [h₁,h₂,h₃]

private theorem seed_work (k : ℕ) (hk : 1 ≤ k) :
    ∃ b p : ℕ, ∀ (n m : ℕ) (ε : ℝ), 1 ≤ n → 1/ε ≤ (n:ℝ)^k →
      (m:ℝ) ≤ 6/ε → seedBits n m ≤ b*n^p := by
  obtain ⟨R,t,hR⟩ := OracleInput.randomBits_polynomial
  refine ⟨R*3074^t*144,k*t+k*2,?_⟩
  intro n m ε hn hi hm
  have hh : 6/ε ≤ 6*(n:ℝ)^k := by
    rw [show (6:ℝ)/ε = 6*(1/ε) by ring]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  have hm' : m ≤ 6*n^k := by exact_mod_cast hm.trans hh
  have hn' : n ≤ n^k := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn hk)
  have hx : n + 512*m + 1 ≤ 3074*n^k := by omega
  have h₁ := (hR n (512*m)).trans (Nat.mul_le_mul_left R (Nat.pow_le_pow_left hx t))
  have h₂ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm' 2)
  refine (Nat.mul_le_mul h₁ h₂).trans_eq ?_
  rw [pow_add,pow_mul,pow_mul]
  ring

/-- One polynomial majorizes both work bounds and the full random tape
budget for every precision in the range used by AtAccuracy. -/
theorem resources (C q B u k : ℕ) (hk : 1 ≤ k) :
    ∃ b p : ℕ, ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ε ≤ 1 → 1/ε ≤ (n:ℝ)^k →
      bound n C q ε ≤ ↑(b*n^p) ∧ bound n B u ε ≤ ↑(b*n^p) ∧
      ∀ m : ℕ, (m:ℝ) ≤ 6/ε → seedBits n m ≤ b*n^p := by
  let v := max (max q u) 2
  obtain ⟨A,r,hA⟩ := ReviewS8square.resource_bound (max C B+1192) v k hk
  obtain ⟨D,t,hD⟩ := seed_work k hk
  refine ⟨A+D,max r t,?_⟩
  intro n ε hn he hu hi
  have hc : A*n^r ≤ (A+D)*n^max r t :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hn (le_max_left _ _))
  have ht := (hA n ε hn he hu hi).2.trans (Nat.cast_le.mpr hc)
  have hv : 2 ≤ v := le_max_right _ _
  refine ⟨(scan_envelope hn he (le_max_left C B)
      ((le_max_left q u).trans (le_max_left _ _)) hv).trans ht,
    (scan_envelope hn he (le_max_right C B)
      ((le_max_right q u).trans (le_max_left _ _)) hv).trans ht,?_⟩
  intro m hm
  exact (hD n m ε hn hi hm).trans
    (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hn (le_max_right _ _)))

/-- The channel-dependent side threshold precedes the choice of product
basis and gate schedule. Both the TV tolerance and the mean trace error
are inverse powers. The work and independent random bits are polynomial
in the number of sites alone. -/
theorem inverse_power {d : ℕ} (hd : 550 ≤ d) :
    ∃ K : ℕ, 0 < K ∧
    ∀ (T j P k : ℕ) (a : ℝ), 0 < a → ∃ C q B u b p : ℕ,
    ∀ (Φ : QMap), CPTP Φ → Φ 1 ≠ 1 → ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let ε := (n:ℝ)^(-a)
      0 < ε ∧ ε ≤ 1 ∧ EveryBasis d K T j P k C q B u L Φ ε ∧
      bound n C q ε ≤ ↑(b*n^p) ∧ bound n B u ε ≤ ↑(b*n^p) ∧
      ∀ m : ℕ, (m:ℝ) ≤ 6/ε → seedBits n m ≤ b*n^p := by
  obtain ⟨K,_,hK,_,h⟩ := nonunital hd
  refine ⟨K,hK,?_⟩
  intro T j P k a ha
  obtain ⟨C,q,B,u,H⟩ := h T j P k
  let z := ⌈a⌉₊ + 1
  obtain ⟨b,p,hb⟩ := resources C q B u z (Nat.succ_pos _)
  refine ⟨C,q,B,u,b,p,?_⟩
  intro Φ hΦ hn
  have he (n : ℕ) (hn : 1 ≤ n) : 0 < (n:ℝ)^(-a) ∧ (n:ℝ)^(-a) ≤ 1 := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _,
      rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr ha.le)⟩
  have ht := (H Φ hΦ hn).2 _ ((eventually_ge_atTop 1).mono he) (RouteNonunital.log_inverse_power a)
  filter_upwards [eventually_ge_atTop 1,ht] with L hL hs
  intro n ε
  have hnn : 1 ≤ n := Nat.mul_pos hL hL
  obtain ⟨he₀,he₁⟩ := he n hnn
  have hi : 1/ε ≤ (n:ℝ)^z := by
    have hnn' : (1:ℝ) ≤ n := by exact_mod_cast hnn
    unfold ε
    rw [rpow_neg (zero_le_one.trans hnn'),one_div,inv_inv,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hnn'
      ((Nat.le_ceil a).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  exact ⟨he₀,he₁,hs.2,hb n ε hnn he₀ he₁ hi⟩

end
end Paper.ReleaseCorollary
