import Paper.NewCostKept

/-!
# SM S2. Cost of the retained sampler at its supplied width

For a supplied retained set the sampler needs only the gate entry service.
The counter below includes setup, the retained random words, conversion of
gate replies, staging and the binary sweep. Its exponential factor uses
the actual integer width, clipped at the lattice side. The precision
condition is stated directly, allowing the same estimate even when
there is no physical readout channel.
-/
set_option autoImplicit false

namespace Paper.ReleaseCost
open Finset Real FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput Paper.TensorCost Paper.CycleColumns
open Paper.NewCost (keep)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K M R T j w : ℕ} {o : Service σ L d} {U : Gates σ L d}

private theorem kept_setup (hL : 1 ≤ L) (hp : request d (L*L) M ≤ R*(L*L))
    (ho : o.Entries U T j) (K : ℕ) (S : Finset (Site L)) :
    (configure L d K M).2 + S.card * bits (L*L) M +
      o.gateTime (gateBits L d M) (gateBits L d M + 2) ≤ linearCost d K R T j (L*L) := by
  let n := L*L
  have hw₀ : bootWidth L d K M ≤ (R+d+K+17)*n := by
    apply (boot_le_request d K hL M).trans
    unfold n
    nlinarith [Nat.mul_pos hL hL]
  have hb : bits n M ≤ R*n := (Nat.le_succ _).trans ((noise_request d n M).trans hp)
  have hr : gateBits L d M ≤ R*n :=
    (show gateBits L d M ≤ gateBits L d M + 2 by omega).trans hp
  have ha : allowance d T j n M ≤ serviceBound R T j n := by
    unfold allowance serviceBound
    gcongr
  have hs : S.card ≤ 2*n := by
    have : S.card ≤ n := by simpa [n,Site] using card_le_univ S
    omega
  apply (Nat.add_le_add (Nat.add_le_add (configure_spec L d K M).2
    (Nat.mul_le_mul hs hb)) (ho.gateTime_le M)).trans
  apply le_trans _ (Nat.le_add_right _ _)
  unfold replyBudget adaptCost adaptWidth opCost
  gcongr
  norm_num

private theorem kept_charge (hL : 1 ≤ L) (hp : request d (L*L) M ≤ R*(L*L))
    (ho : o.Entries U T j) (K : ℕ) (hw : w ≤ L) (S : Finset (Site L)) (s : KeptTape S M) :
    (keep o K M w S s).2 ≤ 3 * (baseCost d K R T j (L*L) * (stripDim L d w + 1)^2) := by
  let n := L*L
  let D := stripDim L d w
  have hn : L ≤ n := Nat.le_mul_of_pos_right _ hL
  have hb : bits n M ≤ R*n := (Nat.le_succ _).trans ((noise_request d n M).trans hp)
  have hr : gateBits L d M ≤ R*n :=
    (show gateBits L d M ≤ gateBits L d M + 2 by omega).trans hp
  have body : sampleBudget D L d (gateBits L d M) (bits n M) ≤
      sampleBudget 0 n d (R*n) (R*n) * (D+1)^2 := by
    apply le_trans (b := sampleBudget D n d (R*n) (R*n))
    · unfold sampleBudget width
      gcongr
    unfold sampleBudget
    exact le_of_eq (by ring)
  apply (NewCost.keep_simulates ho K M w S s).2.trans
  apply Nat.mul_le_mul_left
  rw [baseCost, add_mul]
  apply Nat.add_le_add
  · apply (kept_setup hL hp ho K S).trans
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos D) 2)
  · exact (stage_and_retain (ho.available M).answers S hw s).trans body

/-- Use the clipped height even when the requested strip reaches both
boundaries. The two powers of the dimension come from the transfer. -/
theorem clipped_exponent (L d w : ℕ) :
    (stripDim L d w + 1)^2 ≤ 4 * 2^(4*(d+1)*min L (w+2*d+1)) := by
  have h : 1 ≤ stripDim L d w := one_le_pow₀ (by decide : 1 ≤ (4:ℕ))
  apply (Nat.pow_le_pow_left (show stripDim L d w + 1 ≤ 2 * stripDim L d w by omega) 2).trans
  rw [mul_pow,stripDim,← pow_mul]
  apply Nat.mul_le_mul_left
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
  exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))

/-- The polynomial is fixed before the register, tolerance, circuit,
retained set, supplied width and random seed. -/
theorem retained_time (d K R T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L M : ℕ}, 1 ≤ L → request d (L*L) M ≤ R*(L*L) →
      ∀ (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
      ∀ w ≤ L, ∀ (S : Finset (Site L)) (s : KeptTape S M),
        (keep o K M w S s).2 ≤ B*(L*L+1)^q * 2^(4*(d+1)*min L (w+2*d+1)) := by
  obtain ⟨B,q,h⟩ := base_polynomial d K R T j
  refine ⟨12*B,q,?_⟩
  intro σ L M hL hp U o ho w hw S s
  have hh := h (L*L) 0
  rw [Nat.add_zero] at hh
  exact (kept_charge hL hp ho K hw S s).trans
    ((Nat.mul_le_mul_left 3 (Nat.mul_le_mul hh (clipped_exponent L d w))).trans_eq (by ring))

/-- The logarithmic-width calculation works for any supplied integer,
independently of how the width was selected. -/
private theorem log_exponent (L d k : ℕ) {x a : ℝ} (hx : 1 ≤ x) (hw : (w : ℝ) ≤ a * log x) :
    (2 : ℝ)^(k*min L (w+2*d+1)) ≤
      2^(k*(2*d+1)) * x^⌈(k : ℝ)*a*log 2⌉₊ := by
  have h₀ : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h : (2:ℝ)^(k*w) ≤ x^⌈(k : ℝ)*a*log 2⌉₊ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_mul]
    calc
      _ ≤ (k:ℝ) * (a * log x) * log 2 := by gcongr
      _ = (k:ℝ)*a*log 2 * log x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_nonneg hx)
  refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_left k (min_le_right _ _))) ?_
  rw [show k*(w+2*d+1) = k*(2*d+1) + k*w by ring,pow_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Main text, contraction at any width bounded by a fixed multiple of
log n. The bound covers both outcomes for every target and all histories.
No condition on noise, accuracy or the numerical service is needed. -/
theorem arithmetic_logarithmic (d : ℕ) (a : ℝ) :
    let k := 10*(d+1)
    ∀ {σ : ℕ → Fin 4} {L w : ℕ}, 1 ≤ L → (w : ℝ) ≤ a * log (↑(L*L)) →
      ∀ (U : Gates σ L d) (S : Finset (Site L)) records outcomes,
        let n := L*L
        let D := 2^(k*(2*d+1)) * n^⌈(k:ℝ)*a*log 2⌉₊
        exactWork U S w records outcomes ≤ n * (2*((n+2)*D)+2) := by
  intro k σ L w hL hw U S records outcomes n D
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.mul_pos hL hL
  have hd : 2^(k * min L (w+2*d+1)) ≤ D := by
    unfold D
    exact_mod_cast log_exponent L d k hn hw
  have h (i : Site L) : TensorChain.dim w d i ^ 5 ≤ D := by
    rw [TensorChain.dim_pow,show 2*(d+1)*TensorChain.height w d i*5 =
      k * TensorChain.height w d i by unfold k; ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left k (le_min (TensorChain.height_le_L _ _ _)
        (TensorChain.height_le _ _ _)))).trans hd
  have hl : L ≤ n := Nat.le_mul_of_pos_right _ hL
  apply (exactWork_bound U S w records outcomes h).trans
  gcongr

/-- For x = n this gives a polynomial in n, even for requested precision
linear in n. Taking x = n/ε covers the width used in Methods. -/
theorem retained_logarithmic (d K R T j : ℕ) (a : ℝ) :
    ∃ B q k : ℕ, ∀ {σ : ℕ → Fin 4} {L M w : ℕ} {x : ℝ},
      1 ≤ L → request d (L*L) M ≤ R*(L*L) → w ≤ L → 1 ≤ x → (w : ℝ) ≤ a * log x →
      ∀ (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
      ∀ (S : Finset (Site L)) (s : KeptTape S M),
        ((keep o K M w S s).2 : ℝ) ≤ B * (↑(L*L)+1)^q * x^k := by
  obtain ⟨B,q,h⟩ := retained_time d K R T j
  let k := 4*(d+1)
  refine ⟨B*2^(k*(2*d+1)),q,⌈(k:ℝ)*a*log 2⌉₊,?_⟩
  intro σ L M w x hL hp hw hx hxw U o ho S s
  apply (Nat.cast_le (α := ℝ) |>.mpr (h hL hp U o ho w hw S s)).trans
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (log_exponent L d k hx hxw) (by positivity)).trans_eq ?_
  push_cast
  ring

open Paper.Sampler
open Paper.NewMethods (printed)

private theorem printed_bound {Z ε : ℝ} (hZ : 0 < Z) (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) :
    let x : ℝ := 2 * ↑(L*L) / ε
    1 ≤ x ∧ printed L Z ε < 4 * ⌈Z * log x⌉₊ ∧
      (printed L Z ε : ℝ) ≤ 4 * (Z + 1 / log 2) * log x := by
  intro x
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  have hx : 2 ≤ x := (le_div_iff₀ he).mpr (by linarith)
  have h₀ : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ log x := log_le_log (by norm_num) hx
  have hz := mul_pos hZ (h₀.trans_le hl)
  refine ⟨by linarith,?_,(AdaptiveWindow.window_le L hz.le).trans ?_⟩
  · have h : 0 < ⌈Z * log (2 * ↑(L*L) / ε)⌉₊ := Nat.ceil_pos.mpr hz
    unfold printed AdaptiveWindow.window x
    split <;> omega
  · rw [mul_assoc, add_mul,one_div,← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((one_le_div h₀).mpr hl)) (by norm_num)

/-- SM S2 and the Methods cutoff. The numerical condition is implied
by Z log(2/ε) ≤ nγ and γ ≤ 1. The mask is supplied and no rate query is
made. On the full-history branch only the two rounding charges remain.
The cost uses a polynomial in n times a power of n/ε. -/
theorem printed_retained (d T j : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    ∃ B q k : ℕ, ∀ {σ : ℕ → Fin 4} {L : ℕ} {ε : ℝ},
      1 ≤ L → 0 < ε → ε ≤ 1 → Z * log (2/ε) ≤ ↑(L*L) →
      let n := L*L
      let M := ⌈1/ε⌉₊
      let w₀ := ⌈Z * log (2 * ↑n / ε)⌉₊
      let w := printed L Z ε
      request d n M ≤ digitFactor d Z * n ∧ w ≤ L ∧ w < 4*w₀ ∧
      ∀ (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
      ∀ S : Finset (Site L),
        let p := born σ L d U
        let P := marginalDist p S
        let Q := rowSampler p S w
        let run := keep o ⌈2*Z⌉₊ M w S
        let output := LabelWords.empirical (fun s => (run s).1)
        tv P output ≤ tv P Q + ε/4 + ε/8 ∧
        (L/4 < w₀ → w = L ∧ Q = P ∧ tv P output ≤ 3*ε/8) ∧
        ∀ s, ((run s).2 : ℝ) ≤ B*(↑n+1)^q*(↑n/ε)^k := by
  obtain ⟨B,q,k,hcost⟩ := retained_logarithmic d ⌈2*Z⌉₊ (digitFactor d Z) T j
    (4*(Z + 1/log 2))
  refine ⟨B*2^k,q,k,?_⟩
  intro σ L ε hL he he' hr n M w₀ w
  have hp : request d n M ≤ digitFactor d Z * n :=
    request_linear d hZ (Nat.mul_pos hL hL) he he' (le_refl (1:ℝ))
      (Or.inl (by simpa only [mul_one] using hr))
  have hm : 1 ≤ ε*M := (inverse_parameter he he').1
  have hw : w ≤ L := (NewCost.printed_le hZ hL he he' hm).trans (rows_le _ _ _)
  obtain ⟨hx,hw₀,hw'⟩ := printed_bound hZ hL he he'
  refine ⟨hp,hw,hw₀,?_⟩
  intro U o ho S p P Q run output
  have ha : tv P output ≤ tv P Q + ε/4 + ε/8 := NewCost.keep_accuracy ho _ hL he hm hw S
  refine ⟨ha,?_,?_⟩
  · intro hf
    have heq : w = L := if_neg (not_le.mpr hf)
    have hq : Q = P := AdaptiveWindow.full_history heq.ge (born_nonneg _ _ _ U)
      (born_sum _ _ _ U) S
    refine ⟨heq,hq,?_⟩
    have ht : tv P Q = 0 := by simp [hq,tv]
    linarith only [ha,ht]
  · intro s
    refine (hcost hL hp hw hx hw' U o ho S s).trans_eq ?_
    unfold n
    push_cast
    rw [mul_div_assoc,mul_pow]
    ring

end
end Paper.ReleaseCost
