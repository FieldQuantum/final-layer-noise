import Paper.ReleaseUniformLaw

/-!
# Input precision and random bits at the uniform log(1/ε) rate

The cap on the physical rate gives R log(1/ε) ≤ n. This also pays
for the additive log 2 in the bit estimates. Using 1 as a numerical
upper bound for γ below is only an arithmetic device. The output law
always uses the two actual tables for the original noise.
-/
set_option autoImplicit false
namespace Paper.ReleaseUniform
open Real Paper.CyclePrecision Paper.OracleInput
open Paper.AccuracyInput (Represents first_exists read)
open Paper.RouteCostModel (Call digits)
variable {σ : ℕ → Fin 4} {n L d M : ℕ} {γ ε R : ℝ}

noncomputable def factor (R : ℝ) : ℝ := 1 / (log 4 + 1/R)

theorem factor_pos (hR : 0 < R) : 0 < factor R :=
  div_pos one_pos (add_pos (log_pos (by norm_num)) (one_div_pos.mpr hR))

theorem cap (hR : 0 < R) (hn : 1 ≤ n) (he : 0 < ε) (hu : γ ≤ 1)
    (hr : R*log (1/ε) / n ≤ γ) :
    Sufficient (factor R) n 1 ε ∧ Sufficient (factor R) n 1 (1/2) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hf := add_pos (log_pos (by norm_num : (1:ℝ) < 4)) (one_div_pos.mpr hR)
  have hlog : log (1/ε) ≤ n/R := by
    rw [le_div_iff₀ hR,mul_comm]
    exact (div_le_one hp).mp (hr.trans hu)
  have h₁ : log 4 ≤ n * (log 4 + 1/R) := by
    apply le_trans _ (le_mul_of_one_le_left hf.le hn')
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : log (2/ε) ≤ n * (log 4 + 1/R) := by
    rw [show (2:ℝ)/ε = 2*(1/ε) by ring, log_mul (by norm_num) (by positivity),mul_add]
    exact add_le_add ((log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_left (log_nonneg (by norm_num)) hn'))
      (hlog.trans_eq (by ring))
  constructor
  · left
    rwa [factor,one_div,inv_mul_eq_div,mul_one,div_le_iff₀ hf]
  · left
    rwa [show (2:ℝ)/(1/2) = 4 by norm_num, factor,one_div,inv_mul_eq_div,mul_one,div_le_iff₀ hf]

def tapeBits (n M : ℕ) :=
  randomBits n M + (1 + randomBits n 4 + randomBits n 4)

def Resources (d n M : ℕ) (R : ℝ) : Prop :=
  let W := digitFactor d (factor R)
  request d n M ≤ W*n ∧ request d n 4 ≤ W*n ∧
  tapeBits n M ≤ 1 + 6*W*n^2

theorem two_tables (d : ℕ) (hR : 0 < R) (hn : 1 ≤ n) (he : 0 < ε) (hu : γ ≤ 1)
    (hr : R*log (1/ε) / n ≤ γ) {b : ℕ → Bool} (hb : Represents b ε) :
    Resources d n (read b (first_exists hb he)).1 R := by
  obtain ⟨h₁,h₂⟩ := cap hR hn he hu hr
  have hm := (NewBasic.resources d (factor_pos hR) hn he le_rfl h₁ hb).1
  have ha := NewBasic.request_for_bracket d (factor_pos hR) hn
    (by norm_num : (0:ℝ) < 1/2) le_rfl h₂ (M := 4) (by norm_num) (by norm_num)
  let W := digitFactor d (factor R)
  have rand {m : ℕ} (h : request d n m ≤ W*n) : randomBits n m ≤ 2*W*n^2 := by
    unfold randomBits
    exact (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
      ((noise_request d n m).trans h))).trans_eq (by ring)
  refine ⟨hm,ha,?_⟩
  unfold tapeBits
  calc
    _ ≤ 2*W*n^2 + (1 + 2*W*n^2 + 2*W*n^2) :=
      Nat.add_le_add (rand hm) (Nat.add_le_add (Nat.add_le_add_left (rand ha) _) (rand ha))
    _ = _ := by unfold W; ring

theorem digits_le (h : Resources d (L*L) M R) (a : Call σ L d) :
    let W := digitFactor d (factor R)
    digits M a + 1 ≤ W*(L*L) ∧ digits 4 a + 1 ≤ W*(L*L) := by
  cases a with
  | none => exact ⟨(noise_request _ _ _).trans h.1,(noise_request _ _ _).trans h.2.1⟩
  | some _ => exact ⟨h.1,h.2.1⟩

end Paper.ReleaseUniform
