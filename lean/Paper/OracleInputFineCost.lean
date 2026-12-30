import Paper.OracleInputLog
import Paper.CyclePrecisionMask

/-!
# Dependence on the strip width

At the sufficient loss rate the setup, requests and individual
arithmetic costs are polynomial in n alone. The remaining dependence
is separated as a single exponential in (d+1)(w+2d+1).
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Real Paper.CycleColumns Paper.TensorCost Paper.CycleCircuit
open Paper.CyclePrecision (Sufficient Service Tape)
variable {σ : ℕ → Fin 4} {n M L d K T j R : ℕ} {γ ε Z : ℝ}
variable {U : Gates σ L d} {o : Service σ L d}

def serviceBound (R T j n : ℕ) := T*(n+R*n+1)^j

def linearCost (d K R T j n : ℕ) :=
  let A := serviceBound R T j n
  22*opCost ((R+d+K+17)*n) + 2*n*(R*n) +
    replyBudget A (R*n) d n + (A + adaptCost A (R*n))

def baseCost (d K R T j n : ℕ) :=
  linearCost d K R T j n + sampleBudget 0 n d (R*n) (R*n)

open PolynomialIn in
theorem base_polynomial (d K R T j : ℕ) :
    PolynomialIn (fun n _ => baseCost d K R T j n) := by
  have hr := (const R).mul sites
  have ha : PolynomialIn (fun n _ => serviceBound R T j n) :=
    (const T).mul (((sites.add hr).add (const 1)).pow j)
  have ho : PolynomialIn (fun n _ => 22 * opCost ((R+d+K+17)*n)) :=
    (const 22).mul ((const 16384).mul ((((const (R+d+K+17)).mul sites).add (const 1)).pow 2))
  have ht := ha.add (adapt_polynomial ha (hr.add (const 1)))
  have hy := (((const 16).mul (const d)).mul sites).mul (ht.add ht)
  have hb := ((const 2).mul sites).mul hr
  exact ((((ho.add hb).add hy).add (ha.add (adapt_polynomial ha hr))).add
    (sample d (const 0) hr hr))

private theorem header_cost (ho : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) :
    (o.control K M).2.2.1 ≤ 22*opCost (bootWidth L d K M) := by
  have hn := ho.rate_bound M
  have hh := (threshold_spec hγ hγ' hn.valid hn.lengths (boot_fits L d K M)).2
  simp only [Service.control,(configure_spec L d K M).1,header,
    (hn.read_spec (bits (L*L) M)).1]
  apply (Nat.add_le_add (configure_spec L d K M).2 hh).trans
  rw [← Nat.add_mul]

private theorem time_split (ho : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (K M : ℕ) (seed : Tape L M) :
    let n := L*L
    let A := allowance d T j n M
    let D := stripDim L d (rows L K M)
    o.time K M seed ≤
      22*opCost (bootWidth L d K M) + randomBits n M +
        replyBudget A (gateBits L d M) d n + (A + adaptCost A (bits n M)) +
        sampleBudget D L d (gateBits L d M) (bits n M) := by
  intro n A D
  simp only [Service.time,Service.header_eq,header,ho.invoke_eq hγ hγ']
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right (header_cost ho hγ hγ' K M) _)
      (ho.gateTime_le M)) (ho.control_cost hγ hγ' K M).2)
    (bitFromInput_cost (ho.supplied M).answers (rows_le _ _ _) (clip_le _ _)
      (Nat.div_le_self _ 2) seed)

private theorem size_mono (h : request d n M ≤ R*n) :
    allowance d T j n M ≤ serviceBound R T j n := by
  unfold allowance serviceBound
  gcongr

private theorem factor_strip (d K R T j n D : ℕ) :
    linearCost d K R T j n + sampleBudget D n d (R*n) (R*n) ≤
      baseCost d K R T j n * (D+1)^2 := by
  rw [baseCost, add_mul]
  apply Nat.add_le_add
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · unfold sampleBudget
    exact le_of_eq (by ring)

theorem rate_time (hZ : 0 < Z) (hL : 1 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hr : Sufficient Z (L*L) γ ε)
    (ho : o.Model U γ T j) (K : ℕ) (seed : Tape L ⌈1/ε⌉₊) :
    let M := ⌈1/ε⌉₊
    let n := L*L
    let R := digitFactor d Z
    let D := stripDim L d (rows L K M)
    o.time K M seed ≤ baseCost d K R T j n * (D+1)^2 := by
  intro M n R D
  have hn : L ≤ n := by unfold n; nlinarith
  have hq : request d n M ≤ R*n :=
    request_linear d hZ (Nat.mul_pos hL hL) hε hε' hγ' hr
  have hw : bootWidth L d K M ≤ (R+d+K+17)*n := boot_linear d K hZ hL hε hε' hγ' hr
  have ha : allowance d T j n M ≤ serviceBound R T j n := size_mono hq
  have hb : bits n M ≤ R*n := (Nat.le_succ _).trans ((noise_request d n M).trans hq)
  have hg : gateBits L d M ≤ R*n :=
    (show gateBits L d M ≤ gateBits L d M+2 by omega).trans hq
  apply (time_split ho hγ hγ' K M seed).trans
  apply le_trans _ (factor_strip d K R T j n D)
  unfold linearCost randomBits replyBudget adaptCost adaptWidth opCost sampleBudget width
  dsimp only
  gcongr

theorem strip_exponent (L d w : ℕ) :
    (stripDim L d w+1)^2 ≤ 4*2^(4*(d+1)*(w+2*d+1)) := by
  have h : 1 ≤ stripDim L d w := by unfold stripDim; exact one_le_pow₀ (by decide)
  apply (Nat.pow_le_pow_left (show stripDim L d w+1 ≤ 2*stripDim L d w by omega) 2).trans
  rw [mul_pow,stripDim,← pow_mul]
  apply Nat.mul_le_mul_left
  rw [show (4:ℕ)=2^2 by decide,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 2*((d+1)*min L (w+2*d+1)*2) =
    4*(d+1)*min L (w+2*d+1) by ring]
  exact Nat.mul_le_mul_left _ (min_le_right _ _)

/-- Methods running time with the strip-dependent exponential isolated.
The powers and coefficients are chosen before the schedule, side
length, accuracy, rate, answers or random words. -/
theorem methods (d K T j : ℕ) (hZ : 0 < Z) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ) (U : Gates σ L d)
      (o : Service σ L d), 1 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      Sufficient Z (L*L) γ ε → o.Model U γ T j →
      let M := ⌈1/ε⌉₊
      let n := L*L
      let w := rows L K M
      request d n M ≤ digitFactor d Z * n ∧
      (w:ℝ) ≤ 4*K*(2+log ((n:ℝ)/ε)/log 2) ∧
      ∀ seed : Tape L M,
        o.time K M seed ≤ B*(n+1)^q*2^(4*(d+1)*(w+2*d+1)) := by
  obtain ⟨B,q,hcost⟩ := base_polynomial d K (digitFactor d Z) T j
  refine ⟨B*4,q,?_⟩
  intro σ L γ ε U o hL hε hε' hγ hγ' hr ho M n w
  refine ⟨request_linear d hZ (Nat.mul_pos hL hL) hε hε' hγ' hr,
    rows_log hL K hε hε',fun seed => ?_⟩
  apply (rate_time hZ hL hε hε' hγ hγ' hr ho K seed).trans
  have hp := hcost n 0
  rw [Nat.add_zero] at hp
  apply (Nat.mul_le_mul hp (strip_exponent L d w)).trans
  exact le_of_eq (by ring)

end Paper.OracleInput

namespace Paper.CyclePrecision
open Paper.OracleInput Paper.CycleColumns

/-- The extra binary digits in the fixed-size loss request, for the
mean and confidence versions together. -/
theorem fixed_scale (n k M J : ℕ) :
    scale n (fixedRequest n k M J) ≤ scale n M + ((n+1).log2+1)*(J+1) := by
  have hh : n * fixedRequest n k M J ≤ n*M * (n+1)^(J+1) := by
    apply (Nat.mul_le_mul_left n (increased_le n k (M*n^J))).trans
    rw [pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) J))
  have hc : (n+1)^(J+1) ≤ 2^(((n+1).log2+1)*(J+1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le _
  by_cases h0 : n * fixedRequest n k M J = 0
  · simp only [scale,h0,Nat.log2_zero]; omega
  apply Nat.succ_le_of_lt
  rw [Nat.log2_lt h0,pow_add]
  apply hh.trans_lt
  apply (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)).trans_le
  exact Nat.mul_le_mul_left _ hc

/-- Before the full-history cutoff, this bounds the increase in the
proposed history width by K additional binary lengths of n+1 when
J = 0. It bounds the additional gate and transition precision as well. -/
theorem fixed_overhead (n k M J d K : ℕ) :
    let m := fixedRequest n k M J
    let u := ((n+1).log2+1)*(J+1)
    K*scale n m ≤ K*scale n M + K*u ∧
    request d n m ≤ request d n M + u ∧ bits n m ≤ bits n M + u := by
  intro m u
  have hh : scale n m ≤ scale n M + u := fixed_scale n k M J
  refine ⟨by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hh,?_⟩
  unfold request precisionAt bits
  omega

end Paper.CyclePrecision
