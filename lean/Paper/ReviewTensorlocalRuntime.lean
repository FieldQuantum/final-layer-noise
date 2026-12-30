import Paper.ReviewTensorlocalWidth

/-!
# Methods running time at a supplied width

The access code of CyclePrecision prepares all requested precisions and
reads the rate. Here the final sampler receives the width as an integer
argument. The proof specializes to the literal ceiling, including both
branches, without assuming exact evaluation of a real logarithm on a
finite input. The standard sampler can compute a majorizing width.
-/
set_option autoImplicit false
namespace Paper.Methods
open Real FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CycleColumns
open Paper.ArticleWindow Paper.OracleInput Paper.CyclePrecision
open Paper.TensorCost (stripDim sampleBudget width)

variable {σ : ℕ → Fin 4} {n L d T j w : ℕ} {γ ε C c : ℝ}
  {U : Gates σ L d} {o : Service σ L d}

/-- The service computes every header field except the supplied width.
Its unused proposal has zero coefficient. -/
def invokeWidth (o : Service σ L d) (w M : ℕ) (seed : Tape L M) :
    (Site L → Bool) × ℕ :=
  let u := o.control 0 M
  let q := u.1
  bitFromInput q.r (o.gates q.r q.gateRequest) w u.2.1 q.fair seed

def timeWidth (o : Service σ L d) (w M : ℕ) (seed : Tape L M) : ℕ :=
  let u := o.control 0 M
  let q := u.1
  u.2.2.1 + randomBits (L*L) M + o.gateTime q.r q.gateRequest + u.2.2.2 +
    (invokeWidth o w M seed).2

theorem invokeWidth_eq (ho : o.Model U γ T j) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (w M : ℕ) (seed : Tape L M) :
    invokeWidth o w M seed =
      filled (allowance d T j (L*L) M) M w (o.transcript M) (o.scalar M) seed := by
  simp only [invokeWidth,Service.header_eq,header,ho.ticket hg hg',ho.gates_eq,filled]

private theorem budget_mono {R : ℕ} (h : request d (L*L) n ≤ R*(L*L)) (T j w : ℕ) :
    let m := L*L
    let D := stripDim L d w
    sampleBudget D L d (gateBits L d n) (bits m n) ≤
      baseCost d 0 R T j m * (D+1)^2 := by
  intro m D
  have hl : L ≤ m := by unfold m; nlinarith
  have hb : bits m n ≤ R*m := (Nat.le_succ _).trans ((noise_request d m n).trans h)
  have hg : gateBits L d n ≤ R*m :=
    (show gateBits L d n ≤ gateBits L d n+2 by omega).trans h
  rw [baseCost,add_mul]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [show sampleBudget 0 m d (R*m) (R*m) * (D+1)^2 =
    sampleBudget D m d (R*m) (R*m) by unfold sampleBudget; ring]
  unfold sampleBudget width
  gcongr

theorem timeWidth_rate (ho : o.Model U γ T j) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : log (4*C/ε)/c ≤ ↑(L*L)*γ) (hw : w ≤ L) (seed : Tape L ⌈1/ε⌉₊) :
    timeWidth o w ⌈1/ε⌉₊ seed ≤ 2 * baseCost d 0 (digitFactor d (1/c)) T j (L*L) *
      (stripDim L d w+1)^2 := by
  let M := ⌈1/ε⌉₊
  let R := digitFactor d (1/c)
  let B := baseCost d 0 R T j (L*L)
  let D := stripDim L d w
  have hZ : 0 < 1/c := by positivity
  have hs := sufficient_of_sharp hC hc he hr
  have hh := request_linear d hZ (Nat.mul_pos hL hL) he he' hg' hs
  have hi : (invokeWidth o w M seed).2 ≤ B*(D+1)^2 := by
    rw [invokeWidth_eq ho hg hg']
    exact (bitFromInput_cost (ho.supplied M).answers hw (clip_le _ _) (Nat.div_le_self _ 2)
      seed).trans (budget_mono hh T j w)
  have hz : rows L 0 M = 0 := by simp [rows]
  have ht : o.time 0 M seed ≤ B*(D+1)^2 := by
    refine (rate_time hZ hL he he' hg hg' hs ho 0 seed).trans ?_
    change B * (stripDim L d (rows L 0 M)+1)^2 ≤ B*(stripDim L d w+1)^2
    rw [hz]
    unfold stripDim
    gcongr <;> omega
  rw [Nat.mul_assoc, two_mul]
  exact (Nat.add_le_add (Nat.le_add_right _ (o.invoke 0 M seed).2) le_rfl).trans
    (Nat.add_le_add ht hi)

theorem depth_exponent (hd : 1 ≤ d) (w : ℕ) :
    4*(d+1)*(w+2*d+1) ≤ 24*d*(w+d) := by
  have h := Nat.mul_le_mul (show 4*(d+1) ≤ 8*d by omega)
    (show w+2*d+1 ≤ 3*(w+d) by omega)
  exact h.trans_eq (by ring)

/-- The polynomial prefactor is selected before the ensemble, geometry,
tolerance, gate values and random words. -/
theorem literal_time (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (d T j : ℕ) (hd : 1 ≤ d) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ) (U : Gates σ L d)
      (o : Service σ L d), 1 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      log (4*C/ε)/c ≤ ↑(L*L)*γ → o.Model U γ T j →
      let M := ⌈1/ε⌉₊
      let n := L*L
      let w := cutoff L C c ε
      request d n M ≤ digitFactor d (1/c) * n ∧
      ∀ seed : Tape L M, timeWidth o w M seed ≤ B*(n+1)^q*2^(24*d*(w+d)) := by
  obtain ⟨B,q,hcost⟩ := base_polynomial d 0 (digitFactor d (1/c)) T j
  refine ⟨8*B,q,?_⟩
  intro σ L γ ε U o hL he he' hg hg' hr ho M n w
  have hw : w ≤ L := (cutoff_width hL hC hc he he').2.1
  have hs := sufficient_of_sharp hC hc he hr
  refine ⟨request_linear d (by positivity) (Nat.mul_pos hL hL) he he' hg' hs,?_⟩
  intro seed
  have hb := hcost n 0
  rw [Nat.add_zero] at hb
  have hh := (strip_exponent L d w).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (depth_exponent hd w)))
  exact (timeWidth_rate ho hg hg' hL hC hc he he' hr hw seed).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hh).trans_eq (by ring))

theorem from_exp {x A : ℝ} (hx : 1 ≤ x) (hw : (w:ℝ) ≤ A * log x) (d : ℕ) :
    (2:ℝ)^(24*d*(w+d)) ≤
      exp (log 2*24*d*d) * x^⌈log 2*24*d*A⌉₊ := by
  have hh : (w:ℝ) + d ≤ A * log x + d := by linarith
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have he := exp_nat_mul (log 2) (24*d*(w+d))
  rw [exp_log (by norm_num : (0:ℝ) < 2)] at he
  rw [← he]
  apply le_trans _ ((polynomial_cost (a := log 2*24*d) (by positivity)
    (zero_lt_one.trans_le hx) hh).trans _)
  · push_cast
    exact le_of_eq (congrArg exp (by ring))
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)

/-- The second line of the Methods runtime formula. A one-site circuit
has full history for every nonnegative width and can be handled separately. -/
theorem literal_polynomial (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c)
    (d T j : ℕ) (hd : 1 ≤ d) :
    ∃ B q k : ℕ, ∀ (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ) (U : Gates σ L d)
      (o : Service σ L d), 2 ≤ L*L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      log (4*C/ε)/c ≤ ↑(L*L)*γ → o.Model U γ T j →
      let M := ⌈1/ε⌉₊
      let n : ℝ := ↑(L*L)
      let w := cutoff L C c ε
      ∀ seed : Tape L M, (timeWidth o w M seed : ℝ) ≤ B*(n+1)^q*(n/ε)^k := by
  obtain ⟨B,q,H⟩ := literal_time C c hC hc d T j hd
  refine ⟨⌈B*exp (log 2*24*d*d)⌉₊,q,⌈log 2*24*d*widthConstant C c⌉₊,?_⟩
  intro σ L γ ε U o hn he he' hg hg' hr ho M n w seed
  have hL : 1 ≤ L := by
    by_contra! hz
    have : L = 0 := by omega
    simp [this] at hn
  have hx : 1 ≤ n/ε := by
    rw [le_div_iff₀ he, one_mul]
    exact he'.trans (by unfold n; exact_mod_cast Nat.mul_pos hL hL)
  have ht := H σ L γ ε U o hL he he' hg hg' hr ho
  have heq : (timeWidth o w M seed : ℝ) ≤ B*(n+1)^q*(2:ℝ)^(24*d*(w+d)) := by
    unfold n
    exact_mod_cast ht.2 seed
  have hp := from_exp hx (cutoff_log hn hC hc he he') d
  apply heq.trans
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ B*(n+1)^q)).trans ?_
  rw [show ∀ x y z t : ℝ, x*y*(z*t) = x*z*y*t by intros; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (pow_nonneg (zero_le_one.trans hx) _)

end Paper.Methods
