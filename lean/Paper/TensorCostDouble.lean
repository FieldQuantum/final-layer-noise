import Paper.TensorCostLayer

/-! Double the layer update with its complex conjugate. The output trace
identifies the two terminal configurations, with one copy of the constraints. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery

variable {L d : ℕ}

abbrev Twin (L : ℕ) := StateBits L × StateBits L

def density (gs : List (WordGate L)) (z : Twin L) : GaussianInt :=
  asGI (run gs z.1) * star (asGI (run gs z.2))

def transition (l : List (WordGate L)) (z y : Twin L) : GaussianInt :=
  matrix l z.1 y.1 * star (matrix l z.2 y.2)

def finish (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (y : Twin L) : GaussianInt :=
  if ∀ v, accept A i x s v (y.1 v, y.2 v) then 1 else 0

theorem density_layer (gs l : List (WordGate L)) (hm : Matching l) (y : Twin L) :
    density (gs ++ l) y = ∑ z, density gs z * transition l z y := by
  rw [density, run_layer gs l hm, run_layer gs l hm, star_sum, sum_mul,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [density, transition, star_mul]
  ac_rfl

theorem density_initial (z : Twin L) :
    density [] z = if ∀ v, (z.1 v, z.2 v) = (0 : Qubit × Qubit) then 1 else 0 := by
  have he : (∀ v, (z.1 v, z.2 v) = (0 : Qubit × Qubit)) ↔
      z.1 = (fun _ => 0) ∧ z.2 = (fun _ => 0) :=
    ⟨fun h => ⟨funext fun v => congrArg Prod.fst (h v), funext fun v => congrArg Prod.snd (h v)⟩,
     fun h v => Prod.ext (congrFun h.1 v) (congrFun h.2 v)⟩
  have h₀ : asGI (0,0) = 0 := rfl
  have h₁ : asGI (1,0) = 1 := rfl
  simp only [density, run, List.foldl_nil, he]
  split_ifs <;> simp_all only [h₀, h₁, star_zero, star_one, mul_zero, zero_mul, mul_one,
    and_self, not_true_eq_false, false_and, and_false]

private theorem accept_all (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (z y : StateBits L) :
    (∀ v, accept A i x s v (z v, y v)) ↔
      z = y ∧ (∀ v ∈ A, (configBoolEquiv _).symm z v = x v) ∧ (configBoolEquiv _).symm z i = s :=
  ⟨fun h => ⟨funext fun v => (h v).1, fun v => (h v).2.1, (h i).2.2 rfl⟩,
   fun h v => ⟨congrFun h.1 v, h.2.1 v, fun hvi => hvi.symm ▸ h.2.2⟩⟩

theorem density_trace (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (∑ y, density gs y * finish A i x s y) = (numerator gs A i x s : GaussianInt) := by
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (configBoolEquiv (Site L)),
    numerator, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (configBoolEquiv _ z)]
  · simp only [finish, accept_all, Equiv.symm_apply_apply, true_and, density]
    split
    · rw [mul_one]
      exact asGI_square _
    · exact mul_zero _
  · intro y _ hy
    simp only [finish, accept_all, Ne.symm hy, false_and, if_false, mul_zero]
  · simp

/-- Sum over all time slices with an arbitrary diagonal boundary function. -/
theorem density_paths (ls : Fin d → List (WordGate L)) (hls : ∀ t, Matching (ls t))
    (f : Twin L → GaussianInt) :
    (∑ p : Fin (d+1) → Twin L, density [] (p 0) *
      (∏ t : Fin d, transition (ls t) (p t.castSucc) (p t.succ)) *
      f (p (Fin.last d))) = ∑ y, density (List.ofFn ls).flatten y * f y := by
  induction d generalizing f with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Twin L)).symm]
    simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+2) => Twin L)), Fintype.sum_prod_type,
      List.ofFn_succ' ls, List.concat_eq_append, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    refine sum_congr rfl fun y _ => ?_
    rw [density_layer _ _ (hls _), sum_mul]
    let g := fun z => transition (ls (Fin.last n)) z y * f y
    have hh := ih (fun t => ls t.castSucc) (fun t => hls t.castSucc) g
    refine Eq.trans ?_ (hh.trans ?_)
    · refine sum_congr rfl fun p _ => ?_
      have h₀ : Fin.snoc (α := fun _ => Twin L) p y 0 = p 0 :=
        Fin.snoc_castSucc (α := fun _ : Fin (n+2) => Twin L) y p 0
      simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
        Fin.snoc_castSucc, Fin.snoc_last, h₀, g]
      simp only [mul_assoc]
    · exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end Paper.TensorCost
