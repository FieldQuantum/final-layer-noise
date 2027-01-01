import Paper.CycleCircuitDeterminant
import Paper.EmpiricalFrame
import Paper.EmpiricalSuffixRank

/-!
# The two numerical conditional covariance tests

The Haar test tabulates four masses after tracing each missing outcome.
The Clifford test checks equality of two nonzero classes modulo the
observed rows. Both give the same Born-weighted absolute covariance
of the output bits, including at masks giving zero-mass records.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Covariance
open Finset Paper.Empirical Paper.Empirical.Binary Paper.Empirical.Suffix
open Paper.CycleCircuit.Reveal
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V]
variable {p : (V → Bool) → ℝ}

def value (p : (V → Bool) → ℝ) (A : Finset V) (i j : V) : ℝ :=
  ∑ x, p x * |bitCov p A i j x|

theorem scale (hp : ∀ x, 0 ≤ p x) (A : Finset V) (i j : V) :
    value p A i j = averageCov p A i j / 4 := by
  simp only [value, averageCov, bit_covariance hp, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4),
    ← mul_div_assoc, sum_div]

/-- The joint masses in this formula are unnormalized. The denominator
has just one factor of the record mass because of the Born weight. -/
theorem table (hp : ∀ x, 0 ≤ p x) (A : Finset V) (i j : V) :
    value p A i j = ∑ z : ↥A → Bool, |determinant (record p A i j z)| /
      total (record p A i j z) := by
  rw [scale hp, averageCov_det hp, sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Dropping tiny records costs at most their total mass divided by four.
The coarser displayed bound only needs the number of possible records.
It covers the denominator cutoff in the floating-point covariance replay
when applied to the exact masses. -/
theorem cutoff (hp : ∀ x, 0 ≤ p x) (A : Finset V) (i j : V)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ z : ↥A → Bool, if total (record p A i j z) ≤ t then
        |determinant (record p A i j z)| / total (record p A i j z) else 0) ≤
      (2:ℝ)^A.card * (t/4) := by
  have hb (z : ↥A → Bool) : (if total (record p A i j z) ≤ t then
        |determinant (record p A i j z)| / total (record p A i j z) else 0) ≤ t/4 := by
    let x := Paper.Sampler.pad A z
    let J := record p A i j z
    have hc := covariance_le_one hp A i j x
    rw [covariance] at hc
    change |4 * determinant J / (total J)^2| ≤ 1 at hc
    have hm : 0 ≤ total J := by
      rw [show total J = _ from total_joint p A i j x]
      exact Paper.Sampler.marginalOn_nonneg hp A x
    split
    · rename_i h
      change total J ≤ t at h
      change |determinant J| / total J ≤ t/4
      rcases hm.eq_or_lt with hz | hpos
      · rw [← hz,div_zero]
        positivity
      rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num),
        abs_of_nonneg (sq_nonneg (total J)),div_le_iff₀ (by positivity)] at hc
      rw [div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_right h hpos.le]
    · positivity
  have hsum := sum_le_sum (s:=univ) (fun z _ => hb z)
  simpa only [sum_const, nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat] using hsum

theorem discrete (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hd : DiscreteSpectrum p)
    (A : Finset V) (i j : V) :
    value p A i j = rankError (directions p) (insert j A) A i / 2 := by
  rw [scale hp, averageCov_eq_delta hp, delta, rank_error hp sp hd (subset_insert j A)]
  ring

omit [Fintype V] in
/-- The two endpoint vectors determine the same nonzero quotient vector
exactly when the second observation resolves the previously free first bit.
Only the two possible coefficients of the new binary row are used here. -/
theorem quotient (M : I → V → F) (A : Finset V) (i j : V) :
    (coordRow M i ∈ rowSpan M (insert j A) ∧ coordRow M i ∉ rowSpan M A) ↔
      (coordRow M i ∉ rowSpan M A ∧ coordRow M i + coordRow M j ∈ rowSpan M A) := by
  have addrow : rowSpan M (insert j A) =
      Submodule.span F (insert (coordRow M j) (coordRow M '' (A : Set V))) := by
    simp [rowSpan,Set.image_insert_eq]
  rw [addrow,Submodule.mem_span_insert']
  constructor
  · rintro ⟨⟨a,ha⟩,hi⟩
    rcases binary a with e | e
    · exact (hi (by simpa only [e,zero_smul,add_zero,rowSpan] using ha)).elim
    · exact ⟨hi,by simpa only [e,one_smul,rowSpan] using ha⟩
  · rintro ⟨hi,hs⟩
    exact ⟨⟨1,by simpa only [one_smul,rowSpan] using hs⟩,hi⟩

open scoped Classical
variable [Fintype I]

theorem rows (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hd : DiscreteSpectrum p)
    (M : I → V → F) (hm : directions p = Submodule.span F (Set.range M))
    (A : Finset V) (i j : V) :
    value p A i j = if coordRow M i ∉ rowSpan M A ∧
      coordRow M i + coordRow M j ∈ rowSpan M A then 1/4 else 0 := by
  rw [discrete hp sp hd,hm,rankError]
  simp only [Ne,observed_dependent,quotient]
  split <;> norm_num

/-- Directly specialize the binary row test to a Clifford circuit on
the physical wires and any injection selecting the observed outputs. -/
theorem frame [DecidableEq I] (f : V ↪ I) (gs : Gates I) (hg : CliffordList gs)
    (A : Finset V) (i j : V) :
    let M := fun t => frameBits gs t ∘ f
    value (observed f (out gs)) A i j = if coordRow M i ∉ rowSpan M A ∧
      coordRow M i + coordRow M j ∈ rowSpan M A then 1/4 else 0 := by
  intro M
  exact rows (observed_nonneg f (out_nonneg gs)) (observed_sum f (out_sum gs hg))
    (observed_spectrum f (clifford_spectrum gs hg)) M (frame_observed f gs hg) A i j

end
end Paper.ReviewIterate.Covariance
