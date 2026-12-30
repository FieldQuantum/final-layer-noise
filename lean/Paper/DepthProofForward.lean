import Paper.DepthProofWires
import Paper.DepthCountOrder

/-!
# From the tilted one-layer estimate to the full S11 forward schedule

All sums are finite. Interpolation is proved by normalizing both moments
and applying convexity of the exponential pointwise. No logarithm of zero
is needed even when a restricted family of histories has zero weight.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthNumbers Paper.DepthCount Real Finset
noncomputable section

def temperatures : List ℚ := [867/1000, 954/1000, 1040/1000, 1127/1000, 1214/1000, 1300/1000]

def eta (t : Step) (θ : ℝ) := (κ:ℝ) / (θ + (t.b:ℝ) * (κ:ℝ))
def mix (t : Step) (θ y Q : ℝ) := (1 - eta t θ) * y + eta t θ * Q

theorem eta_pos (t : Step) {θ : ℝ} (hθ : 0 < θ) : 0 < eta t θ := by
  have := Paper.DepthProof.kappa_pos
  unfold eta
  positivity

theorem eta_le_one (t : Step) {θ : ℝ} (hθ : 0 < θ) : eta t θ ≤ 1 := by
  have := Paper.DepthProof.kappa_pos
  apply (div_le_one (by positivity)).mpr
  cases t <;> norm_num [Step.b] <;> linarith

theorem eta_ge (t : Step) {θ φ : ℝ} (hθ : 0 < θ) (hle : θ ≤ φ) :
    alpha φ ≤ eta t θ := by
  have hk := Paper.DepthProof.kappa_pos
  apply div_le_div_of_nonneg_left hk.le (by positivity)
  cases t <;> norm_num [Step.b] <;> linarith

theorem exponent_interpolation (t : Step) {θ Φ u : ℝ} (hθ : 0 < θ)
    (hΦ : Φ ≤ (t.b:ℝ)*u) :
    (κ:ℝ) * (Φ-u) ≤ mix t θ ((κ:ℝ)*Φ) (-θ*u) := by
  have hk := Paper.DepthProof.kappa_pos
  have he := eta_pos t hθ
  have hsum : eta t θ * (θ + (t.b:ℝ)*(κ:ℝ)) = (κ:ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  unfold mix
  have hmul := mul_nonneg (mul_nonneg he.le hk.le) (sub_nonneg.mpr hΦ)
  have ht := congrArg (fun z => z*u) hsum
  dsimp at ht
  linarith only [hmul,ht]

private theorem normalized_exp {Ω : Type*} {s : Finset Ω}
    {a f : Ω → ℝ} {A : ℝ} (hf : ∑ i ∈ s, a i * exp (f i) ≤ exp A) :
    ∑ i ∈ s, a i * exp (f i - A) ≤ 1 := by
  simpa only [exp_sub, div_eq_mul_inv, ← mul_assoc, ← sum_mul] using
    (div_le_one (exp_pos _)).mpr hf


theorem interpolate {Ω : Type*} {s : Finset Ω} {a f g : Ω → ℝ} {F G θ : ℝ}
    (t : Step) (hθ : 0 < θ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hf : ∑ i ∈ s, a i * exp (f i) ≤ exp F)
    (hg : ∑ i ∈ s, a i * exp (g i) ≤ exp G) :
    ∑ i ∈ s, a i * exp (mix t θ (f i) (g i)) ≤ exp (mix t θ F G) := by
  have he := (eta_pos t hθ).le
  have he' := sub_nonneg.mpr (eta_le_one t hθ)
  have h₁ := mul_le_mul_of_nonneg_left (normalized_exp hf) he'
  have h₂ := mul_le_mul_of_nonneg_left (normalized_exp hg) he
  apply (div_le_one (exp_pos _)).mp
  apply le_trans _ (show (1-eta t θ) * (∑ i ∈ s, a i * exp (f i-F)) +
    eta t θ * (∑ i ∈ s, a i * exp (g i-G)) ≤ 1 by linarith only [h₁,h₂])
  rw [div_eq_mul_inv, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hc := convexOn_exp.2 (Set.mem_univ (f i-F)) (Set.mem_univ (g i-G))
    he' he (by ring)
  simp only [smul_eq_mul] at hc
  rw [mul_assoc, ← exp_neg, ← exp_add, show mix t θ (f i) (g i) + -mix t θ F G =
    (1-eta t θ)*(f i-F) + eta t θ*(g i-G) by unfold mix; ring]
  apply (mul_le_mul_of_nonneg_left hc (ha i hi)).trans
  exact le_of_eq (by ring)

/-- One application of the tilt and the contour pressure. The index set is
the collection of old aligned label sets in a growing slice. -/
theorem forward_step {Ω : Type*} {s : Finset Ω} {a Φ u : Ω → ℝ}
    {Y Y' Q θ g : ℝ} (t : Step) (hθ : 0 < θ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hΦ : ∀ i ∈ s, Φ i ≤ (t.b:ℝ) * u i)
    (hpot : ∑ i ∈ s, a i * exp ((κ:ℝ) * Φ i) ≤ exp Y)
    (hpress : ∑ i ∈ s, a i * exp (-θ * u i) ≤ exp Q)
    (htilt : Y' ≤ ∑ i ∈ s, a i * exp ((κ:ℝ) * (Φ i-u i) + 364/1000*g)) :
    Y' ≤ exp (mix t θ Y Q + 364/1000*g) := by
  rw [exp_add]
  apply htilt.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (interpolate t hθ ha hpot hpress) (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (exponent_interpolation t hθ (hΦ i hi))) (exp_pos _).le) (ha i hi)


theorem pair_compression {θ : ℝ} (hθ : 0 < θ) (t : Step) :
    (1 - eta t θ) * (1 - eta t.shift θ) ≤ pairRatio θ := by
  have hk := Paper.DepthProof.kappa_pos
  have hf : (1 - eta .first θ) * (1 - eta .second θ) = pairRatio θ := by
    norm_num [eta, Step.b, pairRatio]
    field_simp
    ring
  cases t with
  | alternating =>
    rw [← hf]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (eta_ge .alternating hθ le_rfl) _)
      (sub_nonneg.mpr (eta_le_one .first hθ))
  | first => exact hf.le
  | second => rw [mul_comm]; exact hf.le

theorem mix_pair {θ y Q : ℝ} (hθ : 0 < θ) (t : Step) (hy : Q ≤ y) :
    mix t.shift θ (mix t θ y Q) Q ≤ Q + (y-Q)*pairRatio θ := by
  have h := mul_le_mul_of_nonneg_left (pair_compression hθ t) (sub_nonneg.mpr hy)
  unfold mix
  linarith only [h]

theorem mix_overhead {θ φ d : ℝ} (hθ : 0 < θ) (hle : θ ≤ φ) (hd : 0 ≤ d)
    (t : Step) (Y Q C : ℝ) :
    mix t θ (Y+C+d) (Q+C) ≤ mix t θ Y Q + C + discount φ * d := by
  have h := mul_le_mul_of_nonneg_right (eta_ge t hθ hle) hd
  unfold mix discount
  linarith only [h]

/-- The cut after the first gate layer has index 0. There are n
interpolations. The final unweighted layer has its own estimate. -/
structure Recurrence (x : ℝ) (τ n : ℕ) (M g : ℕ → ℝ) (C : ℝ) (t : ℕ → Step) : Prop where
  depth : 1 ≤ x
  boundary : 0 ≤ C
  fresh : ∀ i, 0 ≤ g i
  base : M 0 ≤ exp (startCost x)
  pair : ∀ i, t (i+1) = (t i).shift
  step : ∀ i < n, ∀ θ ∈ temperatures, ∀ Y, M i ≤ exp Y →
    M (i+1) ≤ exp (mix (t i) ((θ:ℝ)+shift x) Y ((pressure θ:ℝ)+C) + 364/1000*g (n-i))


def Eligible (τ : ℕ) (θ : ℚ) : Prop :=
  θ ∈ temperatures ∧ 0 < θ ∧ θ ≤ lastTheta τ ∧ pressure (lastTheta τ) ≤ pressure θ

instance (τ : ℕ) (θ : ℚ) : Decidable (Eligible τ θ) := by unfold Eligible; infer_instance

theorem Eligible.aux {τ : ℕ} {θ : ℚ} (h : Eligible τ θ) :
    θ ∈ temperatures ∧ 0 < (θ:ℝ) ∧ (θ:ℝ) ≤ lastTheta τ ∧
      (pressure (lastTheta τ):ℝ) ≤ pressure θ := by
  exact ⟨h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2⟩

theorem eligible_schedule {τ : ℕ} (hτ : Admissible τ) :
    let n := (τ-2)/2
    Eligible τ (867/1000) ∧ Eligible τ (954/1000) ∧ Eligible τ (1040/1000) ∧
    (Eligible τ (1127/1000) ∨ min (n-136) 36 = 0) ∧
    (Eligible τ (1214/1000) ∨ min (n-172) 44 = 0) ∧
    (Eligible τ (1300/1000) ∨ min (n-216) 26 = 0) ∧
    Eligible τ (lastTheta τ) := by
  rcases hτ with rfl | ⟨b, rfl⟩
  · decide +kernel
  cases b <;> decide +kernel

/-- Strip out the additive boundary corrections at every prefix. -/
def After (x : ℝ) (τ n : ℕ) (M g : ℕ → ℝ) (C : ℝ) (i : ℕ) (Y : ℝ) :=
  M i ≤ exp (Y + C + wireAccum (lastDiscount x τ) g n i)


namespace Recurrence
variable {x C : ℝ} {τ n : ℕ} {M g : ℕ → ℝ} {t : ℕ → Step}

theorem adjust (h : Recurrence x τ n M g C t) {i : ℕ} (hi : i < n)
    {θ : ℚ} (hθ : Eligible τ θ) {Y : ℝ} (hY : After x τ n M g C i Y) :
    After x τ n M g C (i+1) (mix (t i) ((θ:ℝ)+shift x) Y (pressure θ)) := by
  obtain ⟨hmem,ht,hle,_⟩ := hθ.aux
  have hs := shift_nonneg h.depth
  have ht' := add_pos_of_pos_of_nonneg ht hs
  have hle' := add_le_add_right hle (shift x)
  have hr := discount_pos (ht'.trans_le hle')
  have hw := wireAccum_nonneg hr.le h.fresh n i
  apply (h.step i hi θ hmem _ hY).trans
  apply exp_le_exp.mpr
  rw [wireAccum_succ hi, ← add_assoc]
  exact add_le_add_right (mix_overhead ht' hle' hw _ _ _ _) _

theorem step_pair (h : Recurrence x τ n M g C t) {i : ℕ} (hi : i+2 ≤ n)
    {θ : ℚ} (hθ : Eligible τ θ) {Y : ℝ}
    (hY : After x τ n M g C i Y) (hq : (pressure θ:ℝ) ≤ Y) :
    After x τ n M g C (i+2)
      ((pressure θ:ℝ) + (Y - pressure θ)*pairRatio ((θ:ℝ)+shift x)) := by
  have h₁ := h.adjust (by omega : i < n) hθ hY
  have h₂ := h.adjust (by omega : i+1 < n) hθ h₁
  rw [h.pair] at h₂
  apply LE.le.trans h₂
  apply exp_le_exp.mpr
  exact add_le_add_right (add_le_add_right
    (mix_pair (add_pos_of_pos_of_nonneg hθ.aux.2.1 (shift_nonneg h.depth)) (t i) hq) _) _


theorem many (h : Recurrence x τ n M g C t) {i m : ℕ} (hi : 2*(i+m) ≤ n)
    {θ : ℚ} (hθ : Eligible τ θ) {Y : ℝ}
    (hY : After x τ n M g C (2*i) Y) (hq : (pressure θ:ℝ) ≤ Y) :
    After x τ n M g C (2*(i+m)) (shiftedPhase x θ m Y) := by
  induction m with
  | zero => simpa only [Nat.add_zero, shiftedPhase_zero] using hY
  | succ m ih =>
    rw [shiftedPhase_succ, show 2*(i+(m+1)) = 2*(i+m)+2 by omega]
    exact h.step_pair (by omega) hθ (ih (by omega))
      (shiftedPhase_ge _ h.depth hθ.aux.2.1 hq)

structure Stage (x : ℝ) (τ n : ℕ) (M g : ℕ → ℝ) (C : ℝ)
    (i : ℕ) (θ : ℚ) (Y : ℝ) : Prop where
  mass : After x τ n M g C (2*i) Y
  lower : (pressure θ:ℝ) ≤ Y
  last : (pressure (lastTheta τ):ℝ) ≤ Y

theorem next (h : Recurrence x τ n M g C t) {i m : ℕ} {θ φ : ℚ} {Y : ℝ}
    (prev : Stage x τ n M g C i θ Y) (hi : 2*(i+m) ≤ n)
    (hφ : Eligible τ φ ∨ m = 0) (hle : pressure φ ≤ pressure θ) :
    Stage x τ n M g C (i+m) φ (shiftedPhase x φ m Y) := by
  have hq := ((Rat.cast_le (K := ℝ)).mpr hle).trans prev.lower
  rcases hφ with hφ | rfl
  · have hlow := shiftedPhase_ge m h.depth hφ.aux.2.1 hq
    exact ⟨h.many hi hφ prev.mass hq, hlow, hφ.aux.2.2.2.trans hlow⟩
  · rw [Nat.add_zero, shiftedPhase_zero]
    exact ⟨prev.mass, hq, prev.last⟩

theorem start (h : Recurrence x τ n M g C t) (hτ : Admissible τ) :
    Stage x τ n M g C 0 (867/1000) (startCost x) := by
  have hx := h.depth
  have h₀ : pressure (867/1000) ≤ 361/1000 * 487872000^2 := by decide +kernel
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h₀
  push_cast at h₁
  have hl : (pressure (867/1000):ℝ) ≤ startCost x :=
    h₁.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
  refine ⟨?_, hl, (eligible_schedule hτ).1.aux.2.2.2.trans hl⟩
  unfold After
  rw [Nat.mul_zero, wireAccum_zero, add_zero]
  exact h.base.trans (exp_le_exp.mpr (le_add_of_nonneg_right h.boundary))


private theorem prefix_length {a b n : ℕ} (h : 2*(a+b) ≤ n) : 2*a ≤ n := by omega

theorem base_schedule (h : Recurrence x τ n M g C t) (hτ : Admissible τ)
    (hn : 2*((τ-2)/2) ≤ n) :
    Stage x τ n M g C ((τ-2)/2) (1300/1000) (shiftedBase x τ) := by
  let k := (τ-2)/2
  have hk : k ≤ 242 := by unfold k; have := hτ.range; omega
  have hlen := schedule_length hk
  have l₆ := (Nat.mul_le_mul_left 2 hlen.le).trans hn
  have l₅ := prefix_length l₆
  have l₄ := prefix_length l₅
  have l₃ := prefix_length l₄
  have l₂ := prefix_length l₃
  have l₁ := prefix_length l₂
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := eligible_schedule hτ
  have s₀ := h.start hτ
  have s₁ := h.next s₀ l₁ (.inl h₁) le_rfl
  have s₂ := h.next s₁ l₂ (.inl h₂) (by decide +kernel)
  have s₃ := h.next s₂ l₃ (.inl h₃) (by decide +kernel)
  have s₄ := h.next s₃ l₄ h₄ (by decide +kernel)
  have s₅ := h.next s₄ l₅ h₅ (by decide +kernel)
  have s₆ := h.next s₅ l₆ h₆ (by decide +kernel)
  rw [hlen] at s₆
  exact s₆

theorem full_schedule (h : Recurrence x τ n M g C t) (hτ : Admissible τ)
    (m : ℕ) (hn : n = 2*((τ-2)/2+m)) (hm : (τ:ℝ) * (x-1) ≤ 2 * (m:ℝ)) :
    M n ≤ exp ((baseline τ:ℝ) + C + wireAccum (lastDiscount x τ) g n n) := by
  have hs := h.base_schedule hτ (by omega)
  have hend := h.many hn.ge (eligible_schedule hτ).2.2.2.2.2.2 hs.mass hs.last
  rw [← hn] at hend
  apply LE.le.trans hend
  exact exp_le_exp.mpr (add_le_add_right
    (add_le_add_right (shifted_schedule_bound h.depth hτ m hm) _) _)

end Recurrence


def scale (d : ℕ) : ℝ := (d:ℝ) / 550
def outputLayers (d τ : ℕ) : ℕ := 2 * ⌈scale d * τ / 2⌉₊
def interpLayers (d τ : ℕ) : ℕ := outputLayers d τ - 2
def inputLayers (d τ : ℕ) : ℕ := d - outputLayers d τ

theorem scale_ge {d : ℕ} (hd : 550 ≤ d) : 1 ≤ scale d := by
  have h : (550:ℝ) ≤ d := by exact_mod_cast hd
  unfold scale
  linarith

theorem rate_pos {τ : ℕ} (hτ : Admissible τ) : (0:ℝ) < rate τ := by
  have ht : (τ:ℝ) ≤ 486 := by exact_mod_cast hτ.range.2.1
  unfold rate
  push_cast
  exact mul_pos Paper.DepthProof.kappa_pos (by linarith)

theorem output_ge {d : ℕ} (hd : 550 ≤ d) (τ : ℕ) : τ ≤ outputLayers d τ := by
  have h : (τ:ℝ) ≤ outputLayers d τ := (le_mul_of_one_le_left
    (Nat.cast_nonneg τ) (scale_ge hd)).trans (depth_rate d τ hd).1
  exact_mod_cast h

theorem split_valid {d τ : ℕ} (hd : 550 ≤ d) (hτ : Admissible τ) :
    inputLayers d τ + outputLayers d τ = d ∧ 7 < inputLayers d τ ∧
    interpLayers d τ + 2 = outputLayers d τ ∧
    scale d * (rate τ:ℝ) ≤ (κ:ℝ) * ((inputLayers d τ:ℝ)-7) := by
  have hr : scale d * (rate τ:ℝ) ≤ (κ:ℝ) * ((d:ℝ) - outputLayers d τ - 7) :=
    (depth_rate d τ hd).2.2
  have hp := mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (scale_ge hd)) (rate_pos hτ)
  have he := pos_of_mul_pos_right (hp.trans_le hr) Paper.DepthProof.kappa_pos.le
  have hreal : (outputLayers d τ:ℝ)+7 < d := by linarith
  have hnat : outputLayers d τ + 7 < d := by exact_mod_cast hreal
  have hl := output_ge hd τ
  have ht := hτ.range
  unfold inputLayers interpLayers
  rw [Nat.cast_sub (by omega : outputLayers d τ ≤ d)]
  exact ⟨by omega, by omega, by omega, hr⟩


theorem extra_pairs {d τ : ℕ} (hd : 550 ≤ d) (hτ : Admissible τ) :
    ∃ m : ℕ, interpLayers d τ = 2*((τ-2)/2+m) ∧
      (τ:ℝ) * (scale d-1) ≤ 2 * (m:ℝ) := by
  have ht := hτ.range
  have hl := output_ge hd τ
  have heven : outputLayers d τ % 2 = 0 := by unfold outputLayers; omega
  let m := (outputLayers d τ - τ)/2
  have hm : outputLayers d τ = τ + 2*m := by unfold m; omega
  refine ⟨m, by unfold interpLayers; omega, ?_⟩
  have hu : scale d * τ ≤ (outputLayers d τ:ℝ) := (depth_rate d τ hd).1
  rw [hm] at hu
  push_cast at hu
  linarith

/-- The mass bound at the split with the corrections for the untouched sites
and the record sum included in the exponent on the left. -/
theorem split_mass {d τ : ℕ} (hd : 550 ≤ d) (hτ : Admissible τ)
    {M g : ℕ → ℝ} {t : ℕ → Step} {B ℓ Z : ℝ}
    (hB : 0 ≤ B) (hℓ : 1320 * scale d ≤ ℓ)
    (h : Recurrence (scale d) τ (interpLayers d τ) M g (35/100*B*ℓ) t)
    (hw : WireBudget g ℓ B (interpLayers d τ))
    (hZ : Z ≤ M (interpLayers d τ) * exp (364/1000 * g 0)) :
    Z * exp ((3/1000 + 5/100)*B*ℓ) ≤
      exp ((baseline τ:ℝ) + (wire τ:ℝ) * √(scale d) * B * ℓ) := by
  obtain ⟨m, hn, hm⟩ := extra_pairs hd hτ
  have hsum := h.full_schedule hτ m hn hm
  have hc := hw.bound h.depth hℓ hB τ
  apply (mul_le_mul_of_nonneg_right
    (hZ.trans (mul_le_mul_of_nonneg_right hsum (exp_pos _).le)) (exp_pos _).le).trans
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [hc]

end
end Paper.DepthProof
