import FinalLayer.Averaging

/-! From affine functions of independent axes to actual sums over bit
records. Pairing each record with the record differing in one bit counts
each deleted output twice, so the pair sum is divided by two. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}

abbrev Bits (m : ℕ) := Fin m → Bool

def toggle (i : Fin m) (s : Bits m) := Function.update s i (!s i)

theorem toggle_twice (i : Fin m) (s : Bits m) : toggle i (toggle i s) = s := by
  funext j
  by_cases h : j = i
  · subst j; simp [toggle]
  · simp [toggle,h]

def toggleEquiv (i : Fin m) : Bits m ≃ Bits m :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

def orient (A : AxisLaw μ) (s : Bits m) (x : Cube m α) : Cube m α :=
  fun i => if s i then A.flip (x i) else x i

def score (A : AxisLaw μ) (g : Cube m α → ℝ) (x : Cube m α) (s : Bits m) :=
  g (orient A s x) / 2^m

def tableNorm (p : Bits m → ℝ) := ∑ s, |p s|

def eraseOne (p : Bits m → ℝ) (i : Fin m) :=
  ∑ s, |(p s + p (toggle i s))/2|

def eraseAll (p : Bits m → ℝ) := |∑ s, p s|

variable {A : AxisLaw μ} {g : Cube m α → ℝ}

theorem toggle_score (H : AffineAxes A g) (x : Cube m α) (s : Bits m) (i : Fin m) :
    (score A g x s + score A g x (toggle i s))/2 =
      score A (midpoint A g i) x s := by
  have he : orient A (toggle i s) x =
      Function.update (orient A s x) i (if s i then x i else A.flip (x i)) := by
    funext j
    by_cases h : j = i
    · subst j; cases hs : s i <;> simp [orient,toggle,hs]
    · simp [orient,toggle,h]
  obtain ⟨a,b,h⟩ := H.affine i (orient A s x)
  have hsum : g (orient A (toggle i s) x) = g (flipAt A i (orient A s x)) := by
    rw [he,flipAt,h,h,A.antipodal]
    cases hs : s i <;> simp [orient,hs,A.antipodal]
  unfold score midpoint
  rw [hsum]
  ring

theorem sum_midpoint (H : AffineAxes A g) (x : Cube m α) (i : Fin m) :
    (∑ s, score A (midpoint A g i) x s) = ∑ s, score A g x s := by
  simp_rw [← toggle_score H]
  have hp : (∑ s, score A g x (toggle i s)) = ∑ s, score A g x s :=
    Equiv.sum_comp (toggleEquiv i) _
  rw [← sum_div,sum_add_distrib,hp]
  ring

theorem sum_update (H : AffineAxes A g) (x : Cube m α) (i : Fin m) (v : α) :
    (∑ s, score A g (Function.update x i v) s) = ∑ s, score A g x s := by
  rw [← sum_midpoint H _ i, ← sum_midpoint H x i]
  apply sum_congr rfl
  intro s _
  have he : orient A s (Function.update x i v) =
      Function.update (orient A s x) i (if s i then A.flip v else v) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [orient]
    · simp [orient,hj]
  rw [score,score,he,midpoint_update H]

theorem sum_constant (H : AffineAxes A g) (x y : Cube m α) :
    (∑ s, score A g x s) = ∑ s, score A g y s := by
  have hs : ∀ k ≤ m, (∑ s, score A g (splice k x y) s) = ∑ s, score A g x s := by
    intro k
    induction k with
    | zero => intro _; simp only [splice_zero]
    | succ k ih =>
      intro hk
      let i : Fin m := ⟨k,hk⟩
      have he := (splice_update i x y (y i)).2
      rw [Function.update_eq_self] at he
      change (∑ s, score A g (splice (i.val+1) x y) s) = _
      rw [he,sum_update H]
      exact ih (by omega)
  simpa only [splice_end] using (hs m le_rfl).symm

variable [IsProbabilityMeasure μ]

theorem orientation_law (A : AxisLaw μ) (s : Bits m) :
    MeasurePreserving (orient A s) (axes μ m) (axes μ m) := by
  let h := fun i v => if s i then A.flip v else v
  have hs : ∀ i, MeasurePreserving (h i) μ μ := by
    intro i
    cases e : s i
    · simp only [h,e,Bool.false_eq_true,ite_false]
      exact ⟨measurable_id,Measure.map_id⟩
    · simpa only [h,e,ite_true] using A.symmetric
  exact measurePreserving_pi _ _ hs

theorem score_integrable (A : AxisLaw μ) (hi : Integrable g (axes μ m)) (s : Bits m) :
    Integrable (fun x => score A g x s) (axes μ m) :=
  (((orientation_law A s).integrable_comp hi.aestronglyMeasurable).mpr hi).div_const _

theorem orbit_mean (A : AxisLaw μ) (hm : Measurable g) (hi : Integrable g (axes μ m)) :
    (∫ x, ∑ s, score A g x s ∂axes μ m) = ∫ x, g x ∂axes μ m := by
  have hs : ∀ s ∈ (univ : Finset (Bits m)), Integrable (fun x => score A g x s) (axes μ m) :=
    fun s _ => score_integrable A hi s
  rw [integral_finset_sum _ hs]
  have hh : ∀ s : Bits m, (∫ x, score A g x s ∂axes μ m) = (∫ x, g x ∂axes μ m)/2^m := by
    intro s
    unfold score
    rw [integral_div,map_mean (orientation_law A s) hm]
  simp_rw [hh]
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel₀ _ (by positivity)

theorem all_deleted (H : AffineAxes A g) (x : Cube m α) :
    eraseAll (score A g x) = |∫ y, g y ∂axes μ m| := by
  unfold eraseAll
  rw [← orbit_mean A H.meas (affine_integrable H)]
  simp_rw [fun y => sum_constant H y x]
  simp

theorem all_records (A : AxisLaw μ) (hm : Measurable g) (hi : Integrable g (axes μ m)) :
    (∫ x, tableNorm (score A g x) ∂axes μ m) = normMean μ g := by
  have he : ∀ x, tableNorm (score A g x) = ∑ s, score A (fun y => |g y|) x s := by
    intro x
    unfold tableNorm score
    simp_rw [abs_div,abs_of_pos (show 0 < (2:ℝ)^m by positivity)]
  simp_rw [he]
  exact orbit_mean A (meas_abs hm) hi.abs

theorem one_deleted (H : AffineAxes A g) (i : Fin m) :
    (∫ x, eraseOne (score A g x) i ∂axes μ m) = normMean μ (midpoint A g i) := by
  have he : ∀ x, eraseOne (score A g x) i = tableNorm (score A (midpoint A g i) x) := by
    intro x
    unfold eraseOne tableNorm
    simp_rw [toggle_score H]
  simp_rw [he]
  have hi := affine_integrable H
  exact all_records A (midpoint_meas H i) ((hi.add
    (((flip_law A i).integrable_comp hi.aestronglyMeasurable).mpr hi)).div_const 2)

/-- One block with one fixed exterior record, in the signed Born table. -/
theorem block_record (H : AffineAxes A g) (hm : 0 < m)
    {r η : ℝ} (hr : 0 < r) (hr' : r < 1) (hη : 0 ≤ η) (hu : η ≤ lossRate m r) :
    (∑ i, ∫ x, eraseOne (score A g x) i ∂axes μ m) / (m:ℝ) ≤
      (1-η)*(∫ x, tableNorm (score A g x) ∂axes μ m) +
      η/r * (∫ x, eraseAll (score A g x) ∂axes μ m) := by
  simp_rw [one_deleted H, all_records A H.meas (affine_integrable H), all_deleted H]
  have h := affine_average H hm hr hr' hη hu
  simpa using h

end
end FinalLayer
