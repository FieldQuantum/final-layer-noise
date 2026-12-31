import Paper.Seeded.ChannelsConcrete

/-!
# Site-dependent readout at a common loss rate

SM S7, "sm:obsprop", first part. We split each binary classical readout
after the local change of basis. A common Bernoulli mask is followed by a
product of independent kernels conditioned on the retained string. The
initial distribution on full strings can have arbitrary correlations.
-/

set_option autoImplicit false
namespace Paper.Seeded.ProductKernel

open Finset FinalLayer Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete
noncomputable section

/-- Replacement probability conditional on surviving the common mask.
At g=1, the retained branch has zero mass and the quotient is defined as 0. -/
def extra (N : QubitChannel) (g : ℝ) : ℝ := (gammaEff N - g) / (1-g)

theorem extra_spec (N : QubitChannel) {g : ℝ} (hg' : g ≤ 1) (hle : g ≤ gammaEff N) :
    0 ≤ extra N g ∧ extra N g ≤ 1 ∧ g + (1-g) * extra N g = gammaEff N := by
  obtain ⟨hl,hm,hh⟩ := lam_bounds N
  have hγ : gammaEff N ≤ 1 := (rate_bounds hl hm hh).2.1
  refine ⟨div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hg'), ?_⟩
  unfold extra
  rcases hg'.eq_or_lt with h | h
  · subst g
    rw [sub_self, div_zero, zero_mul, add_zero]
    exact ⟨zero_le_one, le_antisymm hle hγ⟩
  · have hpos := sub_pos.mpr h
    rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel, div_le_one hpos]
    exact ⟨sub_le_sub_right hγ _, rfl⟩

/-- On a retained site we either return the sampled bit or replace it. -/
def kept (N : QubitChannel) (g : ℝ) (y x : Bool) : ℝ :=
  (1 - extra N g) * (if y = x then 1 else 0) + extra N g * bit (fillBias N) x

/-- The two decisions reproduce the single-site kernel exactly. -/
theorem site_kernel (N : QubitChannel) {g : ℝ} (_hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : g ≤ gammaEff N) (y x : Bool) :
    readout (lamHi N) (lamLo N) y x =
      g * bit (fillBias N) x + (1-g) * kept N g y x := by
  obtain ⟨hl,hm,hh⟩ := lam_bounds N
  rw [readout_decomposition hl hm hh]
  change gammaEff N * bit (fillBias N) x + (1-gammaEff N) * (if y = x then 1 else 0) = _
  rw [← (extra_spec N hg' hle).2.2, kept]
  ring

/-- If every site is erased the output law cannot depend on the ideal bit. -/
theorem site_all_lost (N : QubitChannel) (hle : 1 ≤ gammaEff N) (y x : Bool) :
    readout (lamHi N) (lamLo N) y x = bit (fillBias N) x := by
  rw [site_kernel N zero_le_one le_rfl hle, sub_self, zero_mul, add_zero, one_mul]

variable {V : Type} [DecidableEq V] [Fintype V]

/-- A single output bit conditioned on the common mask and retained string. -/
def localLaw (M : V → QubitChannel) (g : ℝ) (S : Finset V) (z : ↥(univ \ S) → Bool)
    (i : V) (x : Bool) : ℝ :=
  if i ∈ S then bit (fillBias (M i)) x else kept (M i) g (pad (univ \ S) z i) x

theorem local_probability (M : V → QubitChannel) {g : ℝ} (_hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (S : Finset V) (z : ↥(univ \ S) → Bool) (i : V) :
    (∀ x, 0 ≤ localLaw M g S z i x) ∧ ∑ x, localLaw M g S z i x = 1 := by
  obtain ⟨hl,hm,hh⟩ := lam_bounds (M i)
  obtain ⟨_,_,hq,hq',_⟩ := rate_bounds hl hm hh
  have hbit (x : Bool) : 0 ≤ bit (fillBias (M i)) x := by
    cases x
    · exact hq
    · exact sub_nonneg.mpr hq'
  obtain ⟨hr,hr',_⟩ := extra_spec (M i) hg' (hle i)
  by_cases hi : i ∈ S
  · simp only [localLaw, hi, ↓reduceIte]
    exact ⟨hbit, by simp [Fintype.sum_bool, bit]⟩
  · simp only [localLaw, hi, ↓reduceIte]
    constructor
    · intro x
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr') (by split <;> norm_num))
        (mul_nonneg hr (hbit x))
    · cases h : pad (univ \ S) z i <;> simp [Fintype.sum_bool, kept, bit] <;> ring

/-- Independent postprocessing, with input type restricted to the complement
of the erased set. -/
def kernel (M : V → QubitChannel) (g : ℝ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (x : V → Bool) : ℝ :=
  ∏ i, localLaw M g S z i (x i)

theorem stochastic (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (S : Finset V) :
    Stochastic (kernel M g S) := by
  constructor
  · exact fun z x => prod_nonneg fun i _ => (local_probability M hg hg' hle S z i).1 (x i)
  · intro z
    unfold kernel
    rw [← Fintype.prod_sum (localLaw M g S z)]
    exact prod_eq_one fun i _ => (local_probability M hg hg' hle S z i).2

/-- Group the full strings by their restriction before applying an
arbitrary kernel on the retained coordinates. -/
theorem push_marginal (p : (V → Bool) → ℝ) (T : Finset V)
    (K : (↥T → Bool) → (V → Bool) → ℝ) (x : V → Bool) :
    push (marginalDist p T) K x = ∑ y, p y * K (Paper.Seeded.Sampler.restrict T y) x := by
  rw [← sum_fiberwise_of_maps_to (g := Paper.Seeded.Sampler.restrict T)
    (fun _ _ => mem_univ _)]
  unfold push marginalDist marginalOn
  apply sum_congr rfl
  intro z _
  have hf : univ.filter (agreeOn T (pad T z)) =
      univ.filter (fun y => Paper.Seeded.Sampler.restrict T y = z) := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      funext i
      simpa [Paper.Seeded.Sampler.restrict, pad, i.2] using h i i.2
    · intro h i hi
      simpa [Paper.Seeded.Sampler.restrict, pad, hi] using congrFun h ⟨i,hi⟩
  rw [sum_mul, hf]
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.mp hy).2]

/-- The two factors for an ideal input restricted to the retained sites. -/
theorem kernel_restrict (M : V → QubitChannel) (g : ℝ) (S : Finset V) (y x : V → Bool) :
    kernel M g S (Paper.Seeded.Sampler.restrict (univ \ S) y) x =
      (∏ i ∈ S, bit (fillBias (M i)) (x i)) *
      ∏ i ∈ univ \ S, kept (M i) g (y i) (x i) := by
  unfold kernel localLaw
  rw [prod_ite, filter_mem_eq_inter, univ_inter,
    show univ.filter (fun i => i ∉ S) = univ \ S by ext i; simp]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro i hi
  simp only [pad, hi, ↓reduceDIte, Paper.Seeded.Sampler.restrict]

/-- The mask is independent of the initial string. Expanding the product
of local mixtures gives an exact postprocessing of each retained marginal. -/
theorem expansion (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (p : (V → Bool) → ℝ) (x : V → Bool) :
    (∑ y : V → Bool, p y * ∏ i : V, readout (lamHi (M i)) (lamLo (M i)) (y i) (x i)) =
      push (fun S : Finset V => maskWeight g S)
        (fun S => push (marginalDist p (univ \ S)) (kernel M g S)) x := by
  have hsite (i : V) := site_kernel (M i) hg hg' (hle i)
  simp_rw [hsite, prod_add, powerset_univ, mul_sum]
  rw [sum_comm, push]
  apply sum_congr rfl
  intro S _
  rw [push_marginal, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [kernel_restrict, maskWeight, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  ring

end
end Paper.Seeded.ProductKernel
