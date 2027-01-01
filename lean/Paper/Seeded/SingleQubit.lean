import Paper.Seeded.ProductEffects
import Paper.Seeded.Readout
import Paper.Seeded.SpecialHaar

/-!
# Direct one-qubit sampling

ArXiv SM S5 and S7, L = 1. There are no two-qubit gates. An arbitrary
single-site output effect, including a change of measurement basis,
requires only its (0,0) entry and a single uniform binary word.
-/

set_option autoImplicit false
namespace Paper.Seeded.SingleQubit

open Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete Paper.Seeded.ProductEffects Paper.Seeded.FinitePrecision
open Paper.Seeded.SpecialHaar Paper.Seeded.IntegerQuery

local instance : Unique (Site 1) := ⟨⟨(0,0)⟩, fun _ => Subsingleton.elim _ _⟩

/-- False if the word is below k, true otherwise. -/
def draw {b : ℕ} (k : ℕ) (u : Fin (2^b)) : Site 1 → Bool :=
  fun _ => decide (k ≤ u.val)

noncomputable section

def law (b k : ℕ) (x : Site 1 → Bool) : ℝ :=
  ((univ.filter fun u : Fin (2^b) => draw k u = x).card : ℝ) / 2^b

def prob (N : QubitChannel) : ℝ := (effect0 N 0 0).re

theorem prob_bounds (N : QubitChannel) : 0 ≤ prob N ∧ prob N ≤ 1 := by
  simpa [prob, quadForm, Fin.sum_univ_two] using
    quadForm_effect0_bounds N (fun i => if i = 0 then 1 else 0)

theorem edges_empty (d : ℕ) : circuitEdges 1 d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun _ he => (circuitEdges_proper he).1 (Subsingleton.elim _ _)

variable {d : ℕ}

theorem state_zero (U : Gates 1 d) :
    circuitState 1 d U = ketZero (Site 1) := by
  have he : zipGates (circuitEdges 1 d) U = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [zipGates, List.length_map, List.length_finRange, edges_empty, List.length_nil]
  rw [circuitState, he]
  rfl

/-- The n-qubit formula reduces to just one diagonal matrix element. -/
theorem born (N : QubitChannel) (U : Gates 1 d) (x : Site 1 → Bool) :
    noisyBorn N (circuitState 1 d U) x = bit (prob N) (x (0,0)) := by
  rw [state_zero, noisyBorn]
  let z : Config (Site 1) := fun _ => 0
  rw [sum_eq_single z]
  · rw [sum_eq_single z]
    · have he : (effect0 N 0 0).re + (effect1 N 0 0).re = 1 := by
        have h := congrArg (fun M => (M 0 0).re) (effect0_add_effect1 N)
        simpa using h
      rw [Fintype.prod_unique]
      change (star (ketZero _ z) *
        (if x (0,0) then effect1 N else effect0 N) 0 0 * ketZero _ z).re = _
      cases h : x (0,0) <;> simp [ketZero, z, prob, bit]
      linarith
    · intro y _ hy
      simp [ketZero, show y ≠ (fun _ => 0) from hy]
    · simp
  · intro y _ hy
    simp [ketZero, show y ≠ (fun _ => 0) from hy]
  · simp

theorem word_law {b k : ℕ} (hk : k ≤ 2^b) (x : Site 1 → Bool) :
    law b k x = bit (k / (2:ℝ)^b) (x (0,0)) := by
  have hx (u : Fin (2^b)) : draw k u = x ↔ decide (k ≤ u.val) = x (0,0) := by
    constructor
    · exact fun h => congrFun h (0,0)
    · intro h
      funext i
      rw [Subsingleton.elim i (0,0)]
      exact h
  unfold law
  simp_rw [hx]
  cases h : x (0,0)
  · simp [bit, word_count hk]
  · have ht := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun u : Fin (2^b) => u.val < k)
    simp only [not_lt, card_univ, Fintype.card_fin, word_count hk] at ht
    simp only [bit, ↓reduceIte, decide_eq_true_eq]
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, ht,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

theorem tv_eq (N : QubitChannel) {b k : ℕ} (hk : k ≤ 2^b) (U : Gates 1 d) :
    tv (noisyBorn N (circuitState 1 d U)) (law b k) =
      |prob N - k / (2:ℝ)^b| := by
  have h := Equiv.sum_comp (Equiv.funUnique (Site 1) Bool)
    (fun y => |bit (prob N) y - bit (k / (2:ℝ)^b) y|)
  unfold tv
  simp_rw [born, word_law hk]
  refine (congrArg (fun t => t / 2) h).trans ((tv_bit (prob N) (k / (2:ℝ)^b)).trans ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

def threshold (b : ℕ) (r : ℝ) : ℕ := ⌊r * 2^b⌋₊

theorem threshold_le (b : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    threshold b r ≤ 2^b := by
  have h : (threshold b r : ℝ) ≤ 2^b :=
    (Nat.floor_le (mul_nonneg hr (by positivity))).trans
      (mul_le_of_le_one_left (by positivity) hr')
  exact_mod_cast h

/-- A supplied approximation in [0,1] suffices. Computing the exact
floor of an unknown real probability is unnecessary. -/
theorem approximate (d : ℕ) (N : QubitChannel) {ε r : ℝ} (he : 0 < ε)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : |prob N - r| ≤ ε/2) :
    let b := coinBits 1 ε
    let k := threshold b r
    let F := fun U : Gates 1 d => tv (noisyBorn N (circuitState 1 d U)) (law b k)
    let μ := circuitSU (Fin (circuitEdges 1 d).length)
    (∀ U, F U ≤ ε) ∧ Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε := by
  intro b k F μ
  have hk : k ≤ 2^b := threshold_le b hr hr'
  have hf : F = fun _ => |prob N - down b r| := funext fun U => tv_eq N hk U
  have hb : 1 / (2:ℝ)^b ≤ ε/2 := by
    have h := dyadic_budget (show 0 < 1 by decide) he
    change (↑(1:ℕ):ℝ) * ((2:ℝ)^1 * (1 / 2^(1+b)) + 1 / 2^b) ≤ ε/2 at h
    rw [Nat.cast_one, one_mul] at h
    exact (le_add_of_nonneg_left (by positivity)).trans h
  have ht := (abs_sub_le (prob N) r (down b r)).trans
    (add_le_add ha ((down_bounds b hr).2.2.trans hb))
  rw [add_halves] at ht
  rw [hf]
  exact ⟨fun _ => ht, integrable_const _, by simpa using ht⟩

/-- Direct sampling in the computational basis using the exact effect entry. -/
theorem sample (d : ℕ) (N : QubitChannel) {ε : ℝ} (he : 0 < ε) :
    let b := coinBits 1 ε
    let k := threshold b (prob N)
    let F := fun U : Gates 1 d => tv (noisyBorn N (circuitState 1 d U)) (law b k)
    let μ := circuitSU (Fin (circuitEdges 1 d).length)
    (∀ U, F U ≤ ε) ∧ Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε :=
  approximate d N he (prob_bounds N).1 (prob_bounds N).2 (by simpa using (half_pos he).le)

/-- A change of basis is included in the effect before taking its (0,0) entry. -/
theorem rotated (d : ℕ) (N : QubitChannel) (W : Gate Qubit) {ε : ℝ} (he : 0 < ε) :
    let b := coinBits 1 ε
    let k := threshold b (adjointChannel N (star W.val * proj0 * W.val) 0 0).re
    let F := fun U : Gates 1 d =>
      tv (hybridNoisyBorn (fun _ => postRotate N W) (circuitState 1 d U)) (law b k)
    let μ := circuitSU (Fin (circuitEdges 1 d).length)
    (∀ U, F U ≤ ε) ∧ Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε := by
  rw [← effect0_postRotate N W]
  exact sample d (postRotate N W) he

/-- The ideal retained sample needs no randomness. Return zero on each
supplied retained site, including when the retained set is empty. -/
theorem retained (U : Gates 1 d) (T : Finset (Site 1)) (x : ↥T → Bool) :
    Sampler.marginalDist (circuitBorn 1 d U) T x =
      if x = (fun _ => false) then 1 else 0 := by
  let y : Site 1 → Bool := fun _ => false
  have hb (z : Site 1 → Bool) :
      circuitBorn 1 d U z = if z = y then 1 else 0 := by
    have he : configBoolEquiv (Site 1) z = (fun _ => 0) ↔ z = y := by
      change configBoolEquiv (Site 1) z = configBoolEquiv (Site 1) y ↔ _
      exact (configBoolEquiv (Site 1)).injective.eq_iff
    rw [circuitBorn, state_zero, bornProb, ketZero, if_congr he rfl rfl]
    split <;> simp
  have hx : Sampler.agreeOn T (Sampler.pad T x) y ↔ x = (fun _ => false) := by
    constructor
    · intro h
      funext i
      simpa [Sampler.pad, i.2, y] using (h i i.2).symm
    · intro h i hi
      simp [h, Sampler.pad, hi, y]
  rw [Sampler.marginalDist, Sampler.marginalOn, sum_filter, sum_eq_single y]
  · simp [hb, hx]
  · intro z _ hz
    simp [hb, hz]
  · simp

end
end Paper.Seeded.SingleQubit
