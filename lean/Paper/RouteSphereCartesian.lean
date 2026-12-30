import Paper.RouteSphereCoefficients

/-!
# S4. Cartesian products for separately affine functions

The optional coordinate is either the constant one or one Cartesian
coordinate. Iterating the four coefficient functionals gives the
coefficients of products indexed by these choices at every site.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open Finset FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ}

abbrev Word (m : ℕ) := Fin m → Option (Fin 3)

def factor : Option (Fin 3) → Sphere → ℝ
  | none, _ => 1
  | some i, u => u.val i

def monomial (s : Word m) (x : Cube m Sphere) : ℝ :=
  ∏ j, factor (s j) (x j)

def synthesis (c : Word m → ℝ) (x : Cube m Sphere) : ℝ :=
  ∑ s, c s * monomial s x

def component (f : Cube (m+1) Sphere → ℝ) : Option (Fin 3) → Cube m Sphere → ℝ
  | none => constantTerm f
  | some i => fun x => linearTerm f x i

def coefficients : (m : ℕ) → (Cube m Sphere → ℝ) → Word m → ℝ
  | 0, f, _ => f Fin.elim0
  | m+1, f, s => coefficients m (component f (s (Fin.last m))) (Fin.init s)

theorem word_count (m : ℕ) : Fintype.card (Word m) = 4^m := by
  simp [Word,Fintype.card_fun]

theorem monomial_snoc (s : Word m) (x : Cube m Sphere) (t : Option (Fin 3)) (u : Sphere) :
    monomial (Fin.snoc s t) (Fin.snoc x u) = monomial s x * factor t u := by
  simp [monomial,Fin.prod_univ_castSucc]

theorem coefficients_snoc (f : Cube (m+1) Sphere → ℝ) (t : Option (Fin 3)) (s : Word m) :
    coefficients (m+1) f (Fin.snoc s t) = coefficients m (component f t) s := by
  simp [coefficients]

theorem sum_words (g : Word (m+1) → ℝ) :
    (∑ t, g t) = ∑ a : Option (Fin 3), ∑ s : Word m, g (Fin.snoc s a) := by
  rw [← Fintype.sum_prod_type']
  exact ((Fin.snocEquiv (fun _ : Fin (m+1) => Option (Fin 3))).sum_comp g).symm

theorem synthesis_snoc (c : Word (m+1) → ℝ) (x : Cube m Sphere) (u : Sphere) :
    synthesis c (Fin.snoc x u) =
      synthesis (fun s => c (Fin.snoc s none)) x +
      dot3 (fun i => synthesis (fun s => c (Fin.snoc s (some i))) x) u.val := by
  unfold synthesis
  rw [sum_words,Fintype.sum_option]
  simp only [monomial_snoc,factor,mul_one,dot3,sum_mul,mul_assoc]

theorem synthesis_coefficients (m : ℕ) (f : Cube m Sphere → ℝ) (hf : SeparatelyAffine f) :
    synthesis (coefficients m f) = f := by
  induction m with
  | zero =>
    funext x
    rw [Subsingleton.elim x Fin.elim0]
    simp [synthesis,coefficients,monomial,Word]
  | succ m ih =>
    funext y
    refine Fin.snocCases (fun x u => ?_) y
    rw [synthesis_snoc,last_expansion hf]
    have hc := ih _ (coefficients_affine hf).1
    have hl := fun i => ih _ ((coefficients_affine hf).2 i)
    simp only [coefficients_snoc,component,hc,hl]

theorem component_synthesis (c : Word (m+1) → ℝ) (t : Option (Fin 3)) :
    component (synthesis c) t = synthesis (fun s => c (Fin.snoc s t)) := by
  funext x
  have h := recover_coefficients (synthesis_snoc c x)
  cases t with
  | none => exact h.1
  | some i => exact congrFun h.2 i

theorem coefficients_synthesis (m : ℕ) (c : Word m → ℝ) :
    coefficients m (synthesis c) = c := by
  induction m with
  | zero =>
    funext s
    simp [coefficients,synthesis,monomial,Word]
    exact congrArg c (Subsingleton.elim _ _)
  | succ m ih =>
    funext s
    refine Fin.snocCases (fun s t => ?_) s
    rw [coefficients_snoc,component_synthesis,ih]

end
end Paper.RouteSphere
