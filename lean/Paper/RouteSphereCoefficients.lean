import Paper.RouteSpherePlane

/-!
# S4. Extracting the four coefficients of the last axis

Opposite coordinate directions recover the constant term and each
slope. Hence the coefficients are separately affine functions of the
remaining axes, including when a slice vanishes identically.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open MeasureTheory FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ} {f : Cube (m+1) Sphere → ℝ}

def pole (i : Fin 3) (negative : Bool) : Sphere :=
  ⟨EuclideanSpace.single i (if negative then -1 else 1), by
    rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_single]
    cases negative <;> simp⟩

theorem dot_pole (b : Fin 3 → ℝ) (i : Fin 3) (s : Bool) :
    dot3 b (pole i s).val = if s then -b i else b i := by
  cases s <;> simp [pole,dot3,mul_ite]

def constantTerm (f : Cube (m+1) Sphere → ℝ) (x : Cube m Sphere) :=
  (f (Fin.snoc x (pole 0 false)) + f (Fin.snoc x (pole 0 true))) / 2

def linearTerm (f : Cube (m+1) Sphere → ℝ) (x : Cube m Sphere) (i : Fin 3) :=
  (f (Fin.snoc x (pole i false)) - f (Fin.snoc x (pole i true))) / 2

theorem recover_coefficients {a : ℝ} {b : Fin 3 → ℝ} {x : Cube m Sphere}
    (h : ∀ u : Sphere, f (Fin.snoc x u) = a + dot3 b u.val) :
    constantTerm f x = a ∧ linearTerm f x = b := by
  constructor
  · simp only [constantTerm,h,dot_pole,Bool.false_eq_true,↓reduceIte]
    ring
  · funext i
    simp only [linearTerm,h,dot_pole,Bool.false_eq_true,↓reduceIte]
    ring

theorem last_expansion (hf : SeparatelyAffine f) (x : Cube m Sphere) (u : Sphere) :
    f (Fin.snoc x u) = constantTerm f x + dot3 (linearTerm f x) u.val := by
  obtain ⟨a,b,h⟩ := hf (Fin.last m) (Fin.snoc x u)
  simp only [Fin.update_snoc_last] at h
  obtain ⟨hc,hl⟩ := recover_coefficients h
  rw [hc,hl,h]

theorem fixed_last (hf : SeparatelyAffine f) (u : Sphere) :
    SeparatelyAffine (fun x : Cube m Sphere => f (Fin.snoc x u)) := by
  intro i x
  obtain ⟨a,b,h⟩ := hf i.castSucc (Fin.snoc x u)
  refine ⟨a,b,fun v => ?_⟩
  change f (Fin.snoc (Function.update x i v) u) = _
  rw [Fin.snoc_update]
  exact h v

theorem affine_combine {g h : Cube m Sphere → ℝ}
    (hg : SeparatelyAffine g) (hh : SeparatelyAffine h) (r : ℝ) :
    SeparatelyAffine (fun x => (g x + r*h x)/2) := by
  intro i x
  obtain ⟨a,b,h₁⟩ := hg i x
  obtain ⟨c,d,h₂⟩ := hh i x
  refine ⟨(a+r*c)/2,fun j => (b j + r*d j)/2, fun u => ?_⟩
  simp only [h₁,h₂,dot3,Fin.sum_univ_three]
  ring

theorem coefficients_affine (hf : SeparatelyAffine f) :
    SeparatelyAffine (constantTerm f) ∧
      ∀ i, SeparatelyAffine (fun x => linearTerm f x i) := by
  constructor
  · simpa only [one_mul] using
      affine_combine (fixed_last hf (pole 0 false)) (fixed_last hf (pole 0 true)) 1
  intro i
  simpa only [neg_one_mul,sub_eq_add_neg,linearTerm] using
    affine_combine (fixed_last hf (pole i false)) (fixed_last hf (pole i true)) (-1)

theorem nonzero_coefficient (hf : SeparatelyAffine f) (hne : f ≠ 0) :
    constantTerm f ≠ 0 ∨ ∃ i, (fun x => linearTerm f x i) ≠ 0 := by
  by_contra! hz
  apply hne
  funext z
  have hlin (x : Cube m Sphere) : linearTerm f x = 0 := funext fun i => congrFun (hz.2 i) x
  have h := last_expansion hf (Fin.init z) (z (Fin.last m))
  simpa only [Fin.snoc_init_self,hz.1,hlin,Pi.zero_apply,dot3,zero_mul,
    Finset.sum_const_zero,add_zero] using h

/-- Choose a single coefficient before drawing any of the other axes. -/
theorem choose_coefficient (hf : SeparatelyAffine f) (hne : f ≠ 0) :
    ∃ c : Cube m Sphere → ℝ, (c = constantTerm f ∨ ∃ i, c = fun x => linearTerm f x i) ∧
      SeparatelyAffine c ∧ c ≠ 0 ∧
      ∀ x, c x ≠ 0 → (constantTerm f x ≠ 0 ∨ linearTerm f x ≠ 0) := by
  obtain ⟨ha,hb⟩ := coefficients_affine hf
  rcases nonzero_coefficient hf hne with h|⟨i,h⟩
  · exact ⟨_,Or.inl rfl,ha,h,fun _ hx => Or.inl hx⟩
  exact ⟨_,Or.inr ⟨i,rfl⟩,hb i,h,fun _ hx => Or.inr fun he => hx (congrFun he i)⟩

theorem slice_nonzero (x : Cube m Sphere)
    (hx : constantTerm f x ≠ 0 ∨ linearTerm f x ≠ 0) :
    (fun u => f (Fin.snoc x u)) ≠ 0 := by
  intro h
  have hzero (u : Sphere) : f (Fin.snoc x u) = 0 + dot3 0 u.val := by
    simp only [congrFun h u,dot3,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  exact hx.elim (fun ha => ha (recover_coefficients hzero).1)
    (fun hb => hb (recover_coefficients hzero).2)

end
end Paper.RouteSphere
