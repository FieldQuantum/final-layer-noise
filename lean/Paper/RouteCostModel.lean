import Paper.RouteCostModelCalls

/-!
# Bit bounds for the two physical entry points

The supplied-mask program needs only the gate service. Its charged time
includes the configured integer width, one word per retained site, all
gate replies and conversions, cache construction and the binary sweep.
For the filled program the same bound also covers the rate lookup,
the simulated mask and the fair replacements. All three counters use a
common polynomial in the site count under the Methods loss condition.
-/

set_option autoImplicit false
namespace Paper.RouteCostModel
open Real Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput Paper.TensorCost Paper.CycleColumns

variable {σ : ℕ → Fin 4} {L d K M T j R : ℕ} {γ ε Z C c : ℝ}
  {o : Service σ L d} {U : Gates σ L d}

/-- Upper bound for a single dyadic call, including conversion to the working grid. -/
def readCost (R T j n : ℕ) :=
  let A := serviceBound R T j n
  A + adaptCost A (R*n)

theorem entry_cost (h : ∀ i, ReadBound o U γ M R T j (some i)) :
    (∑ i : Component σ L d, (read o M (some i)).2) ≤
      16*d*(L*L)*readCost R T j (L*L) := by
  apply (sum_le_sum (s := univ) fun i _ => (h i).2.2.2.2).trans
  rw [sum_const,card_univ,smul_eq_mul]
  apply Nat.mul_le_mul_right
  obtain ⟨h₁,h₂,h₃⟩ := call_count σ L d
  rw [h₂] at h₃
  exact h₁.le.trans (Nat.le_of_succ_le_succ h₃)

theorem full_cost (h : ∀ i, ReadBound o U γ M R T j i) :
    (∑ i : Call σ L d, (read o M i).2) ≤
      (16*d*(L*L)+1)*readCost R T j (L*L) := by
  apply (sum_le_sum (s := univ) fun i _ => (h i).2.2.2.2).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (call_count σ L d).2.2

private theorem read_le_budget (R T j n d : ℕ) :
    16*d*n*readCost R T j n ≤ replyBudget (serviceBound R T j n) (R*n) d n := by
  unfold replyBudget
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.le_add_right _ _)
  unfold readCost adaptCost adaptWidth
  dsimp only
  gcongr
  omega

private theorem retained_setup (ho : o.Entries U T j) (S : Finset (Site L))
    (hp : request d (L*L) M ≤ R*(L*L))
    (hw : bootWidth L d K M ≤ (R+d+K+17)*(L*L)) :
    (configure L d K M).2 + S.card * bits (L*L) M +
      (∑ i : Component σ L d, (read o M (some i)).2) ≤ linearCost d K R T j (L*L) := by
  let n := L*L
  have hb : bits n M ≤ R*n := (Nat.le_succ _).trans ((noise_request d n M).trans hp)
  have hs : S.card ≤ n := by simpa [Site,n] using card_le_univ S
  have hconfig : (configure L d K M).2 ≤ 22*opCost ((R+d+K+17)*n) :=
    (configure_spec L d K M).2.trans (Nat.mul_le_mul (by decide) (opCost_mono hw))
  have hbits : S.card * bits n M ≤ 2*n*(R*n) :=
    Nat.mul_le_mul (by omega) hb
  have hcalls := (entry_cost (gate_read_bound ho hp 0)).trans (read_le_budget R T j n d)
  exact (Nat.add_le_add (Nat.add_le_add hconfig hbits) hcalls).trans (Nat.le_add_right _ _)

private theorem retained_body (ho : o.Entries U T j) (S : Finset (Site L))
    (hp : request d (L*L) M ≤ R*(L*L)) (K : ℕ) (s : KeptTape S M) :
    let n := L*L
    let D := stripDim L d (rows L K M)
    (o.retained K M S s).2 ≤ sampleBudget 0 n d (R*n) (R*n) * (D+1)^2 := by
  intro n D
  have hn : L ≤ n := by unfold n; nlinarith
  have hb : bits n M ≤ R*n := (Nat.le_succ _).trans ((noise_request d n M).trans hp)
  have hgates : gateBits L d M ≤ R*n :=
    (show gateBits L d M ≤ gateBits L d M+2 by omega).trans hp
  rw [ho.retained_eq]
  apply (stage_and_retain (ho.available M).answers S (rows_le L K M) s).trans
  apply le_trans (b := sampleBudget D n d (R*n) (R*n))
  · unfold sampleBudget width
    gcongr
  unfold sampleBudget
  exact le_of_eq (by ring)

/-- The width-sensitive cost for a supplied set includes no rate call.
The assumption on γ only supplies the cap on numerical precision. -/
theorem retained_rate_time (hZ : 0 < Z) (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : γ ≤ 1) (hr : Sufficient Z (L*L) γ ε) (ho : o.Entries U T j)
    (K : ℕ) (S : Finset (Site L)) (s : KeptTape S ⌈1/ε⌉₊) :
    let M := ⌈1/ε⌉₊
    let n := L*L
    let R := digitFactor d Z
    let D := stripDim L d (rows L K M)
    o.timeRetained K M S s ≤ baseCost d K R T j n * (D+1)^2 := by
  intro M n R D
  have hp : request d n M ≤ R*n := request_linear d hZ (Nat.mul_pos hL hL) he he' hg hr
  have hlinear := retained_setup ho S hp (boot_linear d K hZ hL he he' hg hr)
  have hmul : 0 < (D+1)^2 := Nat.pow_pos (Nat.succ_pos D)
  rw [retained_time_eq,baseCost,add_mul]
  exact Nat.add_le_add (hlinear.trans (Nat.le_mul_of_pos_right _ hmul))
    (retained_body ho S hp K s)

def wordFactor (d R : ℕ) := 512 * (d+1) * (2*R+1)

/-- Quadratic word size and quartic cost per indexed arithmetic
operation once the rate has bounded the gate and coin precisions. -/
theorem arithmetic (hL : 1 ≤ L) (hp : request d (L*L) M ≤ R*(L*L)) :
    let n := L*L
    let W := width L d (gateBits L d M) (bits n M)
    W ≤ wordFactor d R * n^2 ∧ opCost W ≤ 16384 * (wordFactor d R+1)^2 * n^4 := by
  intro n W
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hs : (L+1)^2 ≤ 4*n := by unfold n; nlinarith
  have hg : gateBits L d M + 2 ≤ R*n := hp
  have hb : bits n M + 1 ≤ R*n := (noise_request d n M).trans hp
  have ht : gateBits L d M + bits n M + 1 ≤ (2*R+1)*n := by
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hw : W ≤ wordFactor d R * n^2 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left (128*(d+1)) hs) ht).trans_eq
    unfold wordFactor
    ring
  have hw' : W+1 ≤ (wordFactor d R+1)*n^2 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add hw (one_le_pow₀ hn)
  refine ⟨hw,(Nat.mul_le_mul_left 16384 (Nat.pow_le_pow_left hw' 2)).trans_eq ?_⟩
  ring

private theorem strip_price {w X B n q : ℕ} (hd : 1 ≤ d) (hx : X ≤ B*(n+1)^q) :
    X * (stripDim L d w+1)^2 ≤ 4*B*(n+1)^q*2^(24*d*(w+d)) := by
  have hh := (strip_exponent L d w).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Methods.depth_exponent hd w)))
  exact (Nat.mul_le_mul hx hh).trans_eq (by ring)

/-- Methods Eq. (12) for all three counters in the indexed bit model.
The choice of constants precedes the geometry, accuracy, mask, service
answers and random bits. Both the computed width and any supplied width
up to the full side are priced at the width actually used. -/
theorem service_budget (hC : 1 ≤ C) (hc : 0 < c) (hd : 1 ≤ d) (K T j : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ),
      1 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      log (4*C/ε)/c ≤ ↑(L*L)*γ →
      let M := ⌈1/ε⌉₊
      let n := L*L
      let R := digitFactor d (1/c)
      let w := rows L K M
      let W := width L d (gateBits L d M) (bits n M)
      Fintype.card (Call σ L d) ≤ 16*d*n + 1 ∧ request d n M ≤ R*n ∧
      randomBits n M ≤ 2 * digitFactor 0 (1/c) * n^2 ∧
      W ≤ wordFactor d R * n^2 ∧ opCost W ≤ 16384 * (wordFactor d R+1)^2 * n^4 ∧
      (∀ (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
        (∀ i, ReadBound o U γ M R T j (some i)) ∧
        (∑ i : Component σ L d, (read o M (some i)).2) ≤ 16*d*n*readCost R T j n ∧
        ∀ (S : Finset (Site L)) (s : KeptTape S M),
          o.timeRetained K M S s ≤ B*(n+1)^q*2^(24*d*(w+d))) ∧
      ∀ (U : Gates σ L d) (o : Service σ L d), o.Model U γ T j →
        (∀ i, ReadBound o U γ M R T j i) ∧
        (∑ i : Call σ L d, (read o M i).2) ≤ (16*d*n+1)*readCost R T j n ∧
        ∀ s : Tape L M, o.time K M s ≤ B*(n+1)^q*2^(24*d*(w+d)) ∧
          ∀ u ≤ L, Methods.timeWidth o u M s ≤ B*(n+1)^q*2^(24*d*(u+d)) := by
  let R := digitFactor d (1/c)
  have hZ : 0 < 1/c := by positivity
  obtain ⟨B,q,hcost⟩ := (base_polynomial d K R T j).add
    ((PolynomialIn.const 2).mul (base_polynomial d 0 R T j))
  refine ⟨4*B,q,?_⟩
  intro σ L γ ε hL he he' hg hg' hr M n R' w W
  have hs := Methods.sufficient_of_sharp hC hc he hr
  have hp := request_linear d hZ (Nat.mul_pos hL hL) he he' hg' hs
  have hsum := hcost n 0
  rw [Nat.add_zero] at hsum
  have h₁ : baseCost d K R T j n ≤ B*(n+1)^q := (Nat.le_add_right _ _).trans hsum
  have h₂ : 2 * baseCost d 0 R T j n ≤ B*(n+1)^q := (Nat.le_add_left _ _).trans hsum
  obtain ⟨hw,hop⟩ := arithmetic hL hp
  refine ⟨(call_count σ L d).2.2,hp,random_quadratic hZ (Nat.mul_pos hL hL) he he' hg' hs,
    hw,hop,?_,?_⟩
  · intro U o ho
    have ha := gate_read_bound ho hp γ
    exact ⟨ha,entry_cost ha,fun S s =>
      (retained_rate_time hZ hL he he' hg' hs ho K S s).trans (strip_price hd h₁)⟩
  · intro U o ho
    have ha := full_read_bound ho hp
    exact ⟨ha,full_cost ha,fun s => ⟨(rate_time hZ hL he he' hg hg' hs ho K s).trans
      (strip_price hd h₁),fun _ hu => (Methods.timeWidth_rate ho hg hg' hL hC hc he he' hr
        hu s).trans (strip_price hd h₂)⟩⟩

end Paper.RouteCostModel
