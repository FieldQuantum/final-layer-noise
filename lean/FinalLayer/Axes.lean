import FinalLayer.Layers

/-! Independent spherical axes. The one-site probability law is specified
by antipodal invariance, support and the uniform-projection cap bound.
The sharp slice argument used in the manuscript follows by integrating
the cap estimate and exploiting the antipodal map. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}

def dot3 (b u : Fin 3 → ℝ) := ∑ k, b k * u k
def radius (b : Fin 3 → ℝ) := Real.sqrt (∑ k, b k ^ 2)

/-- For a uniform unit vector, any interval of length 2t in a projection
of radius s carries mass at most t/s. The inequality includes s = 0. -/
structure AxisLaw (μ : Measure α) where
  dir : α → Fin 3 → ℝ
  flip : α → α
  symmetric : MeasurePreserving flip μ μ
  antipodal : ∀ b v, dot3 b (dir (flip v)) = -dot3 b (dir v)
  support : ∀ b v, |dot3 b (dir v)| ≤ radius b
  cap : ∀ (b : Fin 3 → ℝ) (a t : ℝ), 0 ≤ t →
    radius b * (∫ v, small t (a + dot3 b (dir v)) ∂μ) ≤ t

structure AffineAxes (A : AxisLaw μ) (g : Cube m α → ℝ) : Prop where
  meas : Measurable g
  bound : ∃ B, ∀ x, |g x| ≤ B
  affine : ∀ (i : Fin m) (x : Cube m α), ∃ (a : ℝ) (b : Fin 3 → ℝ),
    ∀ v, g (Function.update x i v) = a + dot3 b (A.dir v)

variable {A : AxisLaw μ} {g : Cube m α → ℝ}

theorem affine_div (H : AffineAxes A g) (c : ℝ) :
    AffineAxes A (fun x => g x / c) := by
  obtain ⟨B,hB⟩ := H.bound
  refine ⟨H.meas.div_const c, ⟨B/|c|, ?_⟩, ?_⟩
  · intro x
    rw [abs_div]
    exact div_le_div_of_nonneg_right (hB x) (abs_nonneg _)
  · intro i x
    obtain ⟨a,b,h⟩ := H.affine i x
    refine ⟨a/c, fun j => b j/c, ?_⟩
    intro v
    rw [h, add_div]
    unfold dot3
    rw [div_eq_mul_inv (∑ j, _), sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

/-- The absolute decrease event on any fixed affine slice. If the
event is nonempty, comparing its witness with the old point forces
a lower bound on the radius of the projection. -/
theorem affine_drop (H : AffineAxes A g) (x : Cube m α) (i : Fin m)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) :
    (∫ v, small (δ*|g x|) (g (Function.update x i v)) ∂μ) ≤ 4*δ := by
  obtain ⟨a,b,h⟩ := H.affine i x
  by_cases he : ∃ v, |g (Function.update x i v)| < δ*|g x|
  · obtain ⟨v,hv⟩ := he
    have hbase := h (x i)
    rw [Function.update_eq_self] at hbase
    have hx := abs_le.mp (A.support b (x i))
    have hy := abs_le.mp (A.support b v)
    have hdiff : |g x - g (Function.update x i v)| ≤ 2*radius b := by
      rw [hbase,h]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hi := abs_sub_abs_le_abs_sub (g x) (g (Function.update x i v))
    have hb : (1-δ)*|g x| < 2*radius b := by linarith
    have hp : 0 < radius b := by
      have hh := mul_nonneg (show 0 ≤ 1-δ by linarith) (abs_nonneg (g x))
      linarith
    apply slice_drop hd hd' (abs_nonneg (g x))
    right
    refine ⟨hp,hb.le,?_⟩
    rw [le_div_iff₀ hp, mul_comm _ (radius b)]
    simp_rw [h]
    exact A.cap b a _ (by positivity)
  · push_neg at he
    have hz : ∀ v, small (δ * |g x|) (g (Function.update x i v)) = 0 :=
      fun v => if_neg (not_lt.mpr (he v))
    simp_rw [hz, integral_zero]
    positivity

variable [IsProbabilityMeasure μ]

theorem slice_sup (H : AffineAxes A g) (x : Cube m α) (i : Fin m) :
    |g x| ≤ 3 * ∫ v, |g (Function.update x i v)| ∂μ := by
  let f := fun v => g (Function.update x i v)
  have hf : Measurable f := H.meas.comp (update_meas i x)
  obtain ⟨B,hB⟩ := H.bound
  have hi : Integrable f μ := bounded_int hf fun v => hB _
  obtain ⟨a,b,h⟩ := H.affine i x
  have hr : radius b ≤ 2 * ∫ v, |f v| ∂μ := by
    apply cap_moment hf hi (Real.sqrt_nonneg _)
    intro t ht
    simpa only [f,h] using A.cap b a t ht
  have hv : ∀ v, 2 * |a| ≤ |f v| + |f (A.flip v)| := by
    intro v
    have he : f v + f (A.flip v) = 2*a := by
      simp only [f,h,A.antipodal]
      ring
    have ht := abs_add_le (f v) (f (A.flip v))
    rwa [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  have hf' : Integrable (fun v => |f (A.flip v)|) μ :=
    (A.symmetric.integrable_comp hi.abs.aestronglyMeasurable).mpr hi.abs
  have hi' : Integrable (fun v => |f v| + |f (A.flip v)|) μ := hi.abs.add hf'
  have hu := integral_mono (integrable_const _) hi' hv
  rw [integral_add hi.abs hf', map_mean A.symmetric (meas_abs hf),
    integral_const, show μ.real Set.univ = 1 by simp, one_smul] at hu
  have hx := h (x i)
  rw [Function.update_eq_self] at hx
  change |g x| ≤ 3 * ∫ v, |f v| ∂μ
  rw [hx]
  linarith [A.support b (x i),abs_add_le a (dot3 b (A.dir (x i)))]

/-- S43 for the actual product measure. The starting witness is a
deterministic point and the intermediate laws need not be stationary. -/
theorem product_small_ball (H : AffineAxes A g) {x : Cube m α} (hx : 1 ≤ |g x|)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) :
    (∫ y, small (δ^m) (g y) ∂axes μ m) ≤ 4*m*δ := by
  let u := fun k y => g (splice k x y)
  have hu : ∀ k, Measurable (u k) := fun k => H.meas.comp (fixed_splice_meas k x)
  have hi : ∀ k, Integrable (fun y => small (δ * |u k y|) (u (k+1) y)) (axes μ m) :=
    fun k => int_small ((meas_abs (hu k)).const_mul δ) (hu _)
  have hdrop : ∀ k < m, (∫ y, small (δ * |u k y|) (u (k+1) y) ∂axes μ m) ≤ 4*δ := by
    intro k hk
    let i : Fin m := ⟨k,hk⟩
    have hf := meas_small ((meas_abs (hu k)).const_mul δ) (hu (k+1))
    have h := integrate_refresh μ i hf (hi k)
    rw [h]
    have hk' : ∀ y, (∫ v, small (δ*|u k (Function.update y i v)|)
        (u (k+1) (Function.update y i v)) ∂μ) ≤ 4*δ := by
      intro y
      dsimp only [u]
      simp_rw [show k = i.val from rfl, (splice_update i x y _).1, (splice_update i x y _).2]
      exact affine_drop H _ _ hd hd'
    apply le_trans _ (show (∫ _ : Cube m α, 4*δ ∂axes μ m) ≤ 4*δ by simp)
    apply integral_mono_of_nonneg _ (integrable_const _) (Filter.Eventually.of_forall hk')
    apply Filter.Eventually.of_forall
    intro y
    apply integral_nonneg
    intro v
    dsimp only [small]
    split <;> norm_num
  have hs := small_ball hd u (by intro y; simpa [u, splice_zero] using hx)
    (int_small measurable_const (hu m)) (fun j _ => hi j) hdrop
  simpa only [u, splice_end] using hs

theorem product_sup (H : AffineAxes A g) (x : Cube m α) :
    |g x| ≤ 3^m * ∫ y, |g y| ∂axes μ m := by
  let f := fun k y => |g (splice k x y)|
  have hf : ∀ k, Measurable (f k) := fun k => meas_abs (H.meas.comp (fixed_splice_meas k x))
  obtain ⟨B,hB⟩ := H.bound
  have hi : ∀ k, Integrable (f k) (axes μ m) := by
    intro k
    apply bounded_int (hf k) (B := B)
    intro y
    simp only [f, abs_abs]
    exact hB _
  have step : ∀ k < m, (∫ y, f k y ∂axes μ m) ≤ 3 * ∫ y, f (k+1) y ∂axes μ m := by
    intro k hk
    let i : Fin m := ⟨k,hk⟩
    have hi' := ((refresh_law μ i).integrable_comp
      (hi (k+1)).aestronglyMeasurable).mpr (hi (k+1))
    have he : ∀ y, (∫ z, f (k+1) (Function.update y i (z i)) ∂axes μ m) =
        ∫ v, f (k+1) (Function.update y i v) ∂μ :=
      fun y => map_mean (eval_law μ i) ((hf (k+1)).comp (update_meas i y))
    have hint := hi'.integral_prod_left
    simp only [Function.comp_def, he] at hint
    rw [integrate_refresh μ i (hf (k+1)) (hi (k+1)), ← integral_const_mul]
    apply integral_mono (hi k) (hint.const_mul 3)
    intro y
    dsimp only [f]
    simp_rw [show k = i.val from rfl, (splice_update i x y _).2]
    exact slice_sup H _ i
  have chain : ∀ k ≤ m, |g x| ≤ 3^k * ∫ y, f k y ∂axes μ m := by
    intro k
    induction k with
    | zero => intro _; simp [f, splice_zero]
    | succ k ih =>
      intro hk
      apply (ih (by omega)).trans
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (step k hk) (by positivity)
  simpa only [f, splice_end] using chain m le_rfl

end
end FinalLayer
