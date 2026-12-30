import Paper.RouteQuantifiersWords
import Paper.RouteQuantifiersAdvice

/-!
# Charging the preparation of m before running the sampler

The program starts at side length L, computes n and its accuracy word,
then invokes the existing readout service. The target error e appears
only in the correctness test. The only advice word is the empty one.
The dyadic access hypothesis on the gate and channel data is unchanged.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers
open Paper.TensorCost

def fromSide (prepare : ℕ → ℕ × ℕ) (L : ℕ) : ℕ × ℕ :=
  let n := Bit.mul L L L
  let p := prepare n.1
  (p.1,n.2 + p.2 + 4*(L+1))

open Real Filter MeasureTheory FinalLayer
open Paper.DepthGeometry (Cyclic)
open Paper.CycleCircuit (Index state)
open Paper.ChannelsConcrete (QubitChannel noisyBorn)
open Paper.SpecialUnitary (embed productHaar)
open Paper.EffectSampler (Tape)
open Paper.ReviewS8square (Queries Access)
noncomputable section

variable {σ : ℕ → Fin 4} {d T j k M L : ℕ}
  {N : ℕ → QubitChannel} {o : ∀ L, Queries σ L d}
  {prepare : ℕ → ℕ × ℕ} {target : ℕ → ℝ}

theorem from_side (hL : 1 ≤ L)
    (h : ∀ n : ℕ, 1 ≤ n → (prepare n).1 = ⌈1/target n⌉₊ ∧ (prepare n).2 ≤ M*n^3) :
    (fromSide prepare L).1 = ⌈1/target (L*L)⌉₊ ∧
      (fromSide prepare L).2 ≤ (M+528)*(L*L)^3 := by
  have hsize : L < 2^L := Nat.lt_two_pow_self
  obtain ⟨hval,hcost⟩ := Bit.mul_spec hsize hsize
  obtain ⟨hp,ht⟩ := h (L*L) (Nat.mul_pos hL hL)
  have hsq : (L+1)^2 ≤ 4*(L*L)^3 := by
    have h₁ : L+1 ≤ 2*(L*L) := by nlinarith
    have h₂ := Nat.pow_le_pow_right (Nat.mul_pos hL hL) (by decide : 2 ≤ 3)
    exact (Nat.pow_le_pow_left h₁ 2).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left 4 h₂)
  simp only [fromSide,hval,hp,true_and]
  rw [add_mul]
  linarith [show L+1 ≤ (L+1)^2 by nlinarith]

/-- Success of the concrete sampler with both setup and service
operations charged. The output distribution uses the computed word. -/
def prepared (prepare : ℕ → ℕ × ℕ) (N : ℕ → QubitChannel) (o : ∀ L, Queries σ L d)
    (e : ℕ → ℝ) (K L : ℕ) (_ : Unit) (D : ℕ) : Prop :=
  let m := (fromSide prepare L).1
  let μ := productHaar (Index σ L d)
  let err := fun S =>
    tv (noisyBorn (N L) (state σ L d (embed S))) ((o L S).distribution K m)
  Fintype.card (Tape L m) = 2 ^ OracleInput.randomBits (L*L) (512*m) ∧
  OracleInput.randomBits (L*L) (512*m) ≤ D ∧
  (∀ S s, (fromSide prepare L).2 + (o L S).time K m s ≤ D) ∧
  Integrable err μ ∧ (∫ S, err S ∂μ) ≤ e L

theorem prepared_includes (N : ℕ → QubitChannel) (o : ∀ L, Queries σ L d)
    (h : ∀ n : ℕ, 1 ≤ n → (prepare n).1 = ⌈1/target n⌉₊ ∧ (prepare n).2 ≤ M*n^3) :
    let e := fun L : ℕ => target (L*L)
    IncludesWindow (prepared prepare N o e) (fun _ => ()) N o e := by
  intro e K _
  refine ⟨K,?_⟩
  intro B q
  refine ⟨M+528+B,max 3 q,?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL
  rintro ⟨hc,hr,ht,hi,hm⟩
  have hn : 1 ≤ L*L := Nat.mul_pos hL hL
  obtain ⟨hw,hb⟩ := from_side hL h
  have hp := Nat.pow_le_pow_right hn (le_max_left 3 q)
  have hq := Nat.pow_le_pow_right hn (le_max_right 3 q)
  have bound : (fromSide prepare L).2 + B*(L*L)^q ≤ (M+528+B)*(L*L)^max 3 q := by
    rw [add_mul]
    exact Nat.add_le_add (hb.trans (Nat.mul_le_mul_left _ hp)) (Nat.mul_le_mul_left _ hq)
  unfold prepared
  rw [hw]
  exact ⟨hc,hr.trans ((Nat.le_add_left _ _).trans bound),
    fun S s => (Nat.add_le_add_left (ht S s) _).trans bound,hi,hm⟩

private theorem input_bounds (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hp : prepare = powerWord k ∨ prepare = rootWord k) :
    (fromSide prepare L).1 ≤ (L*L)^k ∧
    (fromSide prepare L).2 ≤ (setupFactor k+528)*(L*L)^3 := by
  rcases hp with rfl|rfl
  · obtain ⟨he,ht⟩ := from_side (prepare := powerWord k)
      (target := fun n => (n:ℝ)^(-(k:ℝ))) (M := setupFactor k) hL (fun _ h => power_word h k)
    exact ⟨(he.trans (integer_parameter _ k)).le,ht⟩
  · obtain ⟨he,ht⟩ := from_side (prepare := rootWord k)
      (target := fun n => (n:ℝ)^(-(k:ℝ)⁻¹)) (M := setupFactor k) hL (fun _ h => root_word h hk)
    have hn := Nat.mul_pos hL hL
    have hh := root_parameter hn hk
    exact ⟨(he.trans hh.1).le.trans (hh.2.trans
      ((pow_one _).symm.le.trans (Nat.pow_le_pow_right hn hk))),ht⟩

/-- Both programs have a polynomial clock even at sizes where the
loss test fails. The polynomial is uniform over all admissible input
services in the same charge class, all channels and all cyclic schedules.
No integrability or mean accuracy premise is used for this clock. -/
theorem all_channels_cost (hd : 4 ≤ d) (hk : 1 ≤ k) (K T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
      ∀ (N : QubitChannel) (o : Queries σ L d),
      (∀ S, (o S).Model (embed S) (fun _ => N) T j) →
      ∀ f, f = powerWord k ∨ f = rootWord k →
      let m := (fromSide f L).1
      Fintype.card (Tape L m) = 2 ^ OracleInput.randomBits (L*L) (512*m) ∧
      OracleInput.randomBits (L*L) (512*m) ≤ B*(L*L)^q ∧
      ∀ S s, (fromSide f L).2 + (o S).time K m s ≤ B*(L*L)^q := by
  obtain ⟨C,t,H⟩ := EffectSampler.Service.polynomial d K T j hd
  obtain ⟨D,u,G⟩ := OracleInput.randomBits_polynomial
  let q := max 3 (max (k*t) (k*u))
  refine ⟨(setupFactor k+528+C*3^t)+D*514^u,q,?_⟩
  intro σ hσ L hL N o ho f hf m
  let n := L*L
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hnk : n ≤ n^k := (pow_one _).symm.le.trans (Nat.pow_le_pow_right hn hk)
  have hm : m ≤ n^k := (input_bounds hk hL hf).1
  have hs : (fromSide f L).2 ≤ (setupFactor k+528)*n^q :=
    (input_bounds hk hL hf).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
      (le_max_left _ _)))
  have hr : OracleInput.randomBits n (512*m) ≤ D*514^u*n^q := by
    refine (G _ _).trans ((Nat.mul_le_mul_left D (Nat.pow_le_pow_left
      (by omega : n + 512*m + 1 ≤ 514*n^k) u)).trans ?_)
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
      ((le_max_right _ _).trans (le_max_right _ _)))
  rw [add_mul]
  refine ⟨OracleInput.seed_size L (512*m),hr.trans (Nat.le_add_left _ _),?_⟩
  intro S s
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [add_mul]
  refine Nat.add_le_add hs ((H σ hσ L m hL _ _ _ (ho S) s).trans
    ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : n+m+1 ≤ 3*n^k) t)).trans ?_))
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    ((le_max_left _ _).trans (le_max_right _ _)))

/-- A fixed integral exponent needs no auxiliary accuracy input. -/
theorem integer_program (hd : 550 ≤ d) (hσ : Cyclic σ) (hk : 1 ≤ k)
    (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) (size L ^ (-(k:ℝ)))) :
    ∃ A : ℝ, 0 < A ∧ RateConsequences
      (prepared (powerWord k) N o (fun L => size L ^ (-(k:ℝ)))) (fun _ => ()) N logScale A :=
  inverse_budget hd hσ (Nat.cast_pos.mpr hk) ho
    (prepared_includes (target := fun n => (n:ℝ)^(-(k:ℝ))) (prepare := powerWord k)
      (M := setupFactor k) N o (fun _ hn => power_word hn k))

/-- The required reciprocal accuracy input for every positive
logarithmic loss coefficient is computed from the side length alone.
The polynomial includes this extra computation. -/
theorem root_program (hd : 550 ≤ d) (hσ : Cyclic σ)
    (ho : ∀ r : ℕ, 1 ≤ r → ∀ᶠ L in atTop, Access T j (N L) (o L) (rootError r L)) :
    ∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧ RateConsequences
      (prepared (rootWord r) N o (rootError r)) (fun _ => ()) N logScale c :=
  any_inverse_budget (test := fun r => prepared (rootWord r) N o (rootError r))
    (empty := fun _ => ()) hd hσ ho fun r hr =>
    prepared_includes (target := fun n => (n:ℝ)^(-(r:ℝ)⁻¹)) (prepare := rootWord r)
      (M := setupFactor r) N o (fun _ hn => root_word hn hr)

end
end Paper.RouteQuantifiers
