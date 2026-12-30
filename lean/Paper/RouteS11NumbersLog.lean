import Paper.DepthProofCheckLog
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Floor

/-!
# Integer arithmetic in the S11 precision check

The verifier chooses the power of two from the bit lengths of the
numerator and denominator, then corrects the difference by at most one.
The decimal ceilings are implemented by signed Euclidean division.
-/

set_option autoImplicit false

namespace Paper.DepthProof.Precision
open Real Paper.DepthNumbers
noncomputable section

def scriptShift (u : ℚ) : ℕ :=
  let j := u.num.natAbs.size - u.den.size
  if u < 2^j then j-1 else j

private theorem reduced_iff {u : ℚ} {n : ℕ} :
    reduced u n ↔ 2^n ≤ u ∧ u < 2^(n+1) := by
  rw [reduced,one_le_div (by positivity),div_lt_iff₀ (by positivity),pow_succ']

/-- Neither natural-number subtraction in the bit-length computation
underflows. This includes the cases u = 1 and u an exact power of two. -/
theorem script_reduction {u : ℚ} (hu : 1 ≤ u) :
    let j := u.num.natAbs.size - u.den.size
    u.den.size ≤ u.num.natAbs.size ∧ (u < 2^j → 0 < j) ∧ reduced u (scriptShift u) := by
  let n := u.num.natAbs
  let d := u.den
  let j := n.size - d.size
  have hd : 0 < d := u.den_pos
  have hd' : 0 < (d:ℚ) := by positivity
  have hn : (n:ℤ) = u.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (zero_le_one.trans hu))
  have he : (n:ℚ)/d = u := by
    rw [← Int.cast_natCast,hn]
    exact u.num_div_den
  have hnd : d ≤ n := by
    have h := (one_le_div hd').mp (hu.trans_eq he.symm)
    exact_mod_cast h
  have hsize := Nat.size_le_size hnd
  have hs (i : ℕ) : (d*2^i).size = d.size+i := by
    rw [← Nat.shiftLeft_eq_mul_pow,Nat.size_shiftLeft hd.ne']
  have hpos (h : u < 2^j) : 0 < j := by
    by_contra! hz
    rw [show j = 0 by omega,pow_zero] at h
    exact (not_lt_of_ge hu) h
  refine ⟨hsize,hpos,?_⟩
  change reduced u (if u < 2^j then j-1 else j)
  rw [reduced_iff]
  split
  · next h =>
    have hj := hpos h
    refine ⟨?_, by rwa [Nat.sub_add_cancel hj]⟩
    have hl : d*2^(j-1) ≤ n := by
      apply le_of_not_gt
      intro hlt
      have h' := Nat.size_le_size hlt.le
      rw [hs] at h'
      unfold j at *
      omega
    rw [← he,le_div_iff₀ hd',mul_comm]
    exact_mod_cast hl
  · next h =>
    refine ⟨le_of_not_gt h,?_⟩
    have hh : n < d*2^(j+1) := by
      apply lt_of_not_ge
      intro hle
      have h' := Nat.size_le_size hle
      rw [hs] at h'
      unfold j at *
      omega
    rw [← he,div_lt_iff₀ hd',mul_comm]
    exact_mod_cast hh

theorem script_log_bounds {u : ℚ} (hu : 1 ≤ u) :
    (logLo u (scriptShift u):ℝ) ≤ log u ∧ log u ≤ (logHi u (scriptShift u):ℝ) :=
  log_bracket (script_reduction hu).2.2

/-- Every supplied shift in the logarithmic certificates must be the
shift computed by the integer algorithm. -/
theorem supplied_shift {u : ℚ} {n : ℕ} (h : reduced u n) : scriptShift u = n := by
  obtain ⟨hl,hr⟩ := reduced_iff.mp h
  have hu := (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)).trans hl
  obtain ⟨hl',hr'⟩ := reduced_iff.mp (script_reduction hu).2.2
  apply le_antisymm
  · apply le_of_not_gt
    intro hlt
    exact (not_le_of_gt hr) ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (show n+1 ≤ scriptShift u from hlt)).trans hl')
  · apply le_of_not_gt
    intro hlt
    exact (not_le_of_gt hr') ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (show scriptShift u+1 ≤ n from hlt)).trans hl)

theorem stopping_shift (b : Band) :
    scriptShift (nextEndpoint b/(table b).a) = binaryShift b :=
  supplied_shift (rates_reduced b)

/-- The two endpoints computed for log 2 agree with the unshifted
series and its remainder, so every choice inside the interval yields
the same strict area threshold. -/
theorem script_two :
    logLo 2 (scriptShift 2) = series 2 ∧ logHi 2 (scriptShift 2) = upper 2 := by
  rw [supplied_shift (show reduced 2 1 by decide +kernel)]
  decide +kernel

theorem script_cut {c m : ℕ} (hc : DepthCount.Walk.Scheduled c) (hm : m ≤ 104)
    {u : ℚ} (hu : u ∈ Set.Icc (logLo 2 (scriptShift 2)) (logHi 2 (scriptShift 2))) :
    ⌊((c:ℚ)/1000*m)/u⌋₊ = DepthCount.Kernel.cut c m := by
  rw [script_two.1,script_two.2] at hu
  exact cut_agreement hc hm hu.1 hu.2

/-- The exact integer quotient used for both the 42-digit and the
19-digit upward roundings, including arguments already on the grid. -/
theorem script_round (k : ℕ) (x : ℚ) :
    ((-((-x.num * (10:ℤ)^k) / x.den):ℤ):ℚ)/10^k = roundHi k x := by
  have he : x*10^k = ((x.num * (10:ℤ)^k:ℤ):ℚ)/x.den := by
    push_cast
    rw [mul_div_right_comm,x.num_div_den]
  rw [roundHi,he,Rat.ceil_intCast_div_natCast,neg_mul]

end
end Paper.DepthProof.Precision
