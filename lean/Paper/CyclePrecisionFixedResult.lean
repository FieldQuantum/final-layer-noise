import Paper.CyclePrecisionFixedMean

/-!
# Sampling guarantees for an arbitrary entry accessor

Each error uses the seed-count law of Service.drawFixed. Bounds hold
uniformly for every legal gate service, including services chosen after
the erased subset is supplied. Randomness in the outer tail event is
only that of the exact Haar circuit and the uniform fixed-size subset.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.OracleInput Paper.FixedCount Paper.LossCount
open Paper.SpecialUnitary (embed productHaar)
open Service (FixedTape RegularEntries)

variable {σ : ℕ → Fin 4} {L d K M k T j : ℕ} {ε C c Z a b : ℝ}

def FixedGuarantee (σ : ℕ → Fin 4) (d K : ℕ) (Z : ℝ) : Prop :=
  ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L k : ℕ) (ε : ℝ),
    1 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 → Z * log (2/ε) ≤ k →
    let n := L*L
    let M := ⌈1/ε⌉₊
    let μ := productHaar (Index σ L d)
    let W := worstKept σ L d K (increased n k M)
    (∀ S, Integrable (W S) μ) ∧
    uniformMean k (fun S => ∫ X, W S X ∂μ) ≤ ε ∧
    (∀ S : Finset (Site L), S.card = k →
      Fintype.card (FixedTape k M 0 S) = 2^((n-k)*bits n (increased n k M))) ∧
    (∀ (S : Finset (Site L)) (X : Ensemble σ L d) (o : Service σ L d),
      o.Entries (embed X) T j → o.fixedTV K k M 0 S X ≤ W S X ∧
      ∀ seed : FixedTape k M 0 S,
        (o.timeFixed K k M 0 S seed : ℝ) ≤ B*(↑n+2/ε+1)^q) ∧
    ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
      (∀ S, S.card = k → RegularEntries (o S)) →
      (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
      let F := fun S X => (o S X).fixedTV K k M 0 S X
      (∀ S, S.card = k → Integrable (F S) μ) ∧
      uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε

def LossConstant (C c Z : ℝ) : Prop :=
  ∀ n k : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Z * log (2/ε) ≤ k → log (4*C / (ε / factor n k)) / c ≤ k

theorem fixed_of_scale (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hz : LossConstant C c Z) : FixedGuarantee σ d K Z := by
  intro T j
  obtain ⟨B,q,hcost⟩ := Service.polynomial_fixed d K T j 0
  refine ⟨B,q,?_⟩
  intro L k ε hL hk hε hε' hr n M μ W
  obtain ⟨hM,hM'⟩ := inverse_parameter hε hε'
  have hx := hz n k ε hε hε' hr
  obtain ⟨hi,he⟩ := worstKept_mean h hK hL hk hε hM hx
  refine ⟨hi,he,?_,?_,fun _ ho hs => Service.fixed_mean h hK hL hk hε hM hx ho hs⟩
  · intro S hS
    simpa only [Service.fixedRequest_zero] using Service.fixed_seed hS M 0
  · intro S X o ho
    refine ⟨ho.fixed_le_worst hk K M S,?_⟩
    intro seed
    have hc := hcost σ L k M (embed X) o hk ho S seed
    have hb := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hb
    apply hb.trans
    unfold n
    rw [Nat.cast_mul]
    gcongr

def ConfidenceGuarantee (σ : ℕ → Fin 4) (d K : ℕ) (D a b : ℝ) : Prop :=
  ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L k : ℕ), 1 ≤ L*L → k ≤ L*L →
    D * log ↑(L*L) ≤ k →
    let n := L*L
    let J := ⌈a+b⌉₊
    let m := confidenceRequest n k J
    let μ := productHaar (Index σ L d)
    let bad := fun S => failure σ L d K m S ((n:ℝ)^(-a))
    (∀ S, MeasurableSet (bad S)) ∧
    uniformMean k (fun S => μ.real (bad S)) ≤ (n:ℝ)^(-b) ∧
    (∀ S : Finset (Site L), S.card = k →
      Fintype.card (FixedTape k 1 J S) = 2^((n-k)*bits n m)) ∧
    (∀ (S : Finset (Site L)) (X : Ensemble σ L d) (o : Service σ L d),
      o.Entries (embed X) T j →
      (X ∉ bad S → o.fixedTV K k 1 J S X < (n:ℝ)^(-a)) ∧
      ∀ seed : FixedTape k 1 J S, o.timeFixed K k 1 J S seed ≤ B*(n+1)^q) ∧
    ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
      (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
      uniformMean k (fun S => μ.real {X | (n:ℝ)^(-a) ≤
        (o S X).fixedTV K k 1 J S X}) ≤ (n:ℝ)^(-b)

private theorem uniform_confidence (h : GroupAssembly.Scale σ d C c)
    (hK : WidthConstant C c K) (hz : LossConstant C c Z) (hZ : 0 < Z)
    (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ L*L) (hk : k ≤ L*L) (hr : Z*(a+b+1)*log ↑(L*L) ≤ k) :
    let n := L*L
    let m := confidenceRequest n k ⌈a+b⌉₊
    let μ := productHaar (Index σ L d)
    uniformMean k (fun S => μ.real (failure σ L d K m S ((n:ℝ)^(-a)))) ≤ (n:ℝ)^(-b) := by
  intro n m μ
  -- For a one-site grid the confidence target is exactly zero and
  -- the required upper bound on the probability of failure is one.
  rcases Nat.eq_or_lt_of_le hn with ht | ht
  · have hn' : n = 1 := ht.symm
    rw [show (n : ℝ)^(-b) = 1 by simp [hn']]
    unfold uniformMean
    apply div_le_of_le_mul₀ (by positivity) zero_le_one
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => measureReal_le_one)).trans ?_
    simp [card_powersetCard]
  have hn : 2 ≤ L*L := ht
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

theorem high_of_scale (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hz : LossConstant C c Z) (hZ : 0 < Z) (ha : 0 < a) (hb : 0 < b) :
    ConfidenceGuarantee σ d K (Z*(a+b+1)) a b := by
  intro T j
  obtain ⟨B,q,hcost⟩ := Service.polynomial_fixed d K T j ⌈a+b⌉₊
  refine ⟨B*2^q,q,?_⟩
  intro L k hn hk hr n J m μ bad
  have ht := uniform_confidence h hK hz hZ ha hb hn hk hr
  refine ⟨fun _ => failure_measurable _ _ _ _ _ _ _,ht,?_,?_,?_⟩
  · intro S hS
    simpa only [Service.fixedRequest_one] using Service.fixed_seed hS 1 J
  · intro S X o ho
    constructor
    · exact fun hx => lt_of_not_ge fun hu => hx (ho.fixed_bad_confidence hk hu)
    · intro seed
      apply (hcost σ L k 1 (embed X) o hk ho S seed).trans
      rw [Nat.mul_assoc B, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold n; omega) _)
  · intro o ho
    apply le_trans _ ht
    unfold uniformMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun S hS => measureReal_mono ?_
    intro X hX
    exact (ho S (mem_powersetCard.mp hS).2 X).fixed_bad_confidence hk hX

end Paper.CyclePrecision
