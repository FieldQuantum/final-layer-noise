import Paper.DepthCountPrecision
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Precision rules for the depth-550 finite checks

Rational interval arithmetic for the power-of-two reduction of logarithms,
the 25 odd terms, and the 76 upward-rounded squarings. These statements
also verify agreement of both area cutoffs at every required length.
-/
set_option autoImplicit false

namespace Paper.DepthProof.Precision
open Real Finset Paper.DepthCount.Walk Paper.DepthCount.Kernel
noncomputable section

def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumQ f n + f n

theorem sumQ_eq (f : ℕ → ℚ) (n : ℕ) : sumQ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [sumQ,ih,sum_range_succ]

def z (t : ℚ) := (t-1)/(t+1)

def series (t : ℚ) : ℚ :=
  sumQ (fun i => 2 * z t ^ (2*i+1) / (2*i+1)) 25

def upper (t : ℚ) : ℚ := series t + 2 * z t ^ 51 / (51*(1-(z t)^2))

theorem series_bounds {t : ℚ} (ht : 1 ≤ t) :
    (series t:ℝ) ≤ log t ∧ log t ≤ (upper t:ℝ) := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t:ℝ)+1 := by linarith
  let r := (z t:ℝ)
  have he : r = ((t:ℝ)-1)/((t:ℝ)+1) := by simp [r,z]
  have hr : 0 ≤ r := he ▸ div_nonneg (sub_nonneg.mpr ht') hp.le
  have h₁ : r < 1 := by rw [he,div_lt_iff₀ hp]; linarith
  let f (i : ℕ) := 2 * r^(2*i+1) / ((2:ℝ)*i+1)
  have hs : HasSum f (log t) := by
    have h := hasSum_log_one_add (sub_nonneg.mpr ht')
    rw [show (1:ℝ) + ((t:ℝ)-1) = t by ring,show (t:ℝ)-1+2 = (t:ℝ)+1 by ring,← he] at h
    convert h using 1
    funext i
    unfold f
    ring
  have htail := (hasSum_nat_add_iff' 25).mpr hs
  have hsum : (series t:ℝ) = ∑ i ∈ range 25, f i := by
    unfold series
    rw [sumQ_eq]
    push_cast
    rfl
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg r)
    (pow_lt_one₀ hr h₁ (by decide : (2:ℕ) ≠ 0))).mul_left (2*r^51/51)
  have hb : log t - series t ≤ 2*r^51/51 * (1-r^2)⁻¹ := by
    rw [hsum]
    apply hasSum_le _ htail hgeom
    intro i
    unfold f
    rw [show 2*(i+25)+1 = 51+2*i by omega,pow_add,pow_mul,div_mul_eq_mul_div,
      ← mul_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  constructor
  · rw [hsum,← sub_nonneg]
    exact htail.nonneg fun i => by unfold f; positivity
  · rw [upper]
    push_cast
    rw [div_mul_eq_div_div,div_eq_mul_inv _ (1-_)]
    linarith only [hb]


theorem reduce {u : ℚ} (hu : 1 ≤ u) :
    ∃ n : ℕ, let t := u/2^n
             1 ≤ t ∧ t < 2 ∧
              ((series t + n*series 2:ℚ):ℝ) ≤ log u ∧
              log u ≤ ((upper t + n*upper 2:ℚ):ℝ) := by
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near hu (by norm_num : (1:ℚ) < 2)
  let t := u/2^n
  have h₁ : 1 ≤ t := (one_le_div (by positivity)).mpr hlo
  have h₂ : t < 2 := (div_lt_iff₀ (by positivity)).mpr (by rwa [← pow_succ'])
  obtain ⟨ha,hb⟩ := series_bounds h₁
  obtain ⟨hx,hy⟩ := series_bounds (t := 2) (by norm_num)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have he : log u = log t + n * log ((2:ℚ):ℝ) := by
    unfold t
    push_cast
    rw [log_div (by linarith) (by positivity),log_pow,sub_add_cancel]
  refine ⟨n,h₁,h₂,?_⟩
  rw [he]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact ⟨add_le_add ha (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)),
    add_le_add hb (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))⟩

theorem two_enclosure :
    6931471803/10^10 < series 2 ∧ upper 2 < 693147181/10^9 := by decide +kernel

private theorem cutUpper (c : ℕ) (hc : Scheduled c) :
    ∀ m : Fin 105, c*m.val*10^7 < (cut c m.val+1)*6931471803 := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem cut_agreement {c m : ℕ} (hc : Scheduled c) (hm : m ≤ 104)
    {y : ℚ} (hy : series 2 ≤ y) (hu : y ≤ upper 2) :
    ⌊((c:ℚ)/1000*m)/y⌋₊ = cut c m := by
  have hl := two_enclosure.1.trans_le hy
  have hh := hu.trans_lt two_enclosure.2
  have hp : 0 < y := by linarith
  rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ hp,div_lt_iff₀ hp]
  have hr : (cut c m:ℚ)*693147181 ≤ c*m*1000000 := by
    exact_mod_cast (Nat.div_mul_le_self (c*m*1000000) 693147181)
  have ht : (c:ℚ)*m*10^7 < ((cut c m:ℚ)+1)*6931471803 := by
    exact_mod_cast cutUpper c hc ⟨m,by omega⟩
  constructor
  · linarith only [hr,mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℚ) (cut c m))]
  linarith only [ht,mul_le_mul_of_nonneg_left hl.le
    (show (0:ℚ) ≤ cut c m + 1 by positivity)]

theorem both_cuts {c m : ℕ} (hc : Scheduled c) (hm : m ≤ 104) :
    ⌊((c:ℚ)/1000*m)/series 2⌋₊ = cut c m ∧ ⌊((c:ℚ)/1000*m)/upper 2⌋₊ = cut c m := by
  have hs := series_bounds (t := 2) (by norm_num)
  have he := (Rat.cast_le (K := ℝ)).mp (hs.1.trans hs.2)
  exact ⟨cut_agreement hc hm le_rfl he,cut_agreement hc hm he le_rfl⟩


def roundHi (k : ℕ) (x : ℚ) : ℚ := (⌈x*10^k⌉:ℚ)/10^k

theorem round_bounds (k : ℕ) (x : ℚ) :
    x ≤ roundHi k x ∧ roundHi k x < x + 1/10^k := by
  rw [roundHi,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact ⟨Int.le_ceil _,Int.ceil_lt_add_one _⟩

def rounds (x : ℚ) : ℕ → ℚ
  | 0 => x
  | n+1 => roundHi 42 (rounds x n ^ 2)

theorem rounds_lower {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    x^(2^n) ≤ rounds x n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (round_bounds _ _).1

def expHi (x : ℚ) := roundHi 19 (rounds (1/(1+x/2^76)) 76)

theorem exp_upper {x : ℚ} (hx : 0 ≤ x) :
    exp (-(x:ℝ)) ≤ (1/(1+(x:ℝ)/2^76))^(2^76) ∧
    (1/(1+(x:ℝ)/2^76))^(2^76) ≤ (expHi x:ℝ) := by
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  constructor
  · have he : 1 + (x:ℝ)/2^76 ≤ exp ((x:ℝ)/2^76) := by
      rw [add_comm]
      exact add_one_le_exp _
    rw [exp_neg,one_div,inv_pow]
    apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
    have hr := pow_le_pow_left₀ (by positivity) he (2^76)
    rw [← Real.exp_nat_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)] at hr
    exact hr
  have h := (Rat.cast_le (K := ℝ)).mpr
    ((rounds_lower (show 0 ≤ 1/(1+x/2^76) by positivity) 76).trans (round_bounds 19 _).1)
  push_cast at h
  exact h

theorem exp_power {x : ℚ} (hx : 0 ≤ x) (m : ℕ) :
    exp (-((x:ℝ)*m)) ≤ (expHi x:ℝ)^m := by
  rw [mul_comm,← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le ((exp_upper hx).1.trans (exp_upper hx).2) m

end
end Paper.DepthProof.Precision
