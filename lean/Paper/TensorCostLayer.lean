import Paper.TensorCostPath

/-! Derive the layer transfer matrix from the serial gate evaluator. The argument
uses only integer addition, multiplication and the matching property of a layer. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery

variable {L : ℕ}

theorem asGI_mul (x y : Pair) : asGI (IntegerQuery.mul x y) = asGI x * asGI y := by
  apply Zsqrtd.ext <;> simp [asGI, IntegerQuery.mul, sub_eq_add_neg]

theorem asGI_sum {α : Type} [Fintype α] (f : α → Pair) :
    asGI (∑ a, f a) = ∑ a, asGI (f a) := by
  let F : Pair →+ GaussianInt :=
    { toFun := asGI, map_add' := fun _ _ => rfl, map_zero' := rfl }
  exact map_sum F f univ

theorem asGI_square (a : Pair) :
    asGI a * star (asGI a) = (IntegerQuery.square a : GaussianInt) := by
  apply Zsqrtd.ext
  · rw [Zsqrtd.mul_re, Zsqrtd.natCast_re]
    simp only [IntegerQuery.square,
      Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
    change a.1 * a.1 + -1 * a.2 * -a.2 = _
    ring
  · rw [Zsqrtd.mul_im, Zsqrtd.natCast_im]
    change a.1 * -a.2 + a.2 * a.1 = 0
    ring

abbrev StateBits (L : ℕ) := Config (Site L)

def edgeBits (g : WordGate L) (z : StateBits L) : EdgeSpace :=
  (z g.1, z g.2.1)

def overwrite (g : WordGate L) (y : StateBits L) (a : EdgeSpace) : StateBits L :=
  Function.update (Function.update y g.2.1 a.2) g.1 a.1

def element (g : WordGate L) (z y : StateBits L) : GaussianInt :=
  asGI (g.2.2 (edgeBits g y) (edgeBits g z))

/-- Input and output on a layer must agree on its idle sites. -/
def matrix (l : List (WordGate L)) (z y : StateBits L) : GaussianInt :=
  if ∀ v, idle l v → z v = y v then
    (l.map (fun g => element g z y)).prod
  else 0

private theorem agree_overwrite {l : List (WordGate L)} {g : WordGate L}
    (hg : g.1 ≠ g.2.1) (hd : ∀ h ∈ l, Apart h g) (z y : StateBits L) (a : EdgeSpace) :
    (∀ v, idle l v → z v = overwrite g y a v) ↔
      a = edgeBits g z ∧ ∀ v, idle (l ++ [g]) v → z v = y v := by
  have hid (v : Site L) :
      idle (l ++ [g]) v ↔ idle l v ∧ g.1 ≠ v ∧ g.2.1 ≠ v := by
    simp [idle, List.all_append]
  constructor
  · intro h
    have h₁ := h g.1 ((idle_iff _ _).mpr fun x hx => ⟨(hd x hx).1, (hd x hx).2.2.1⟩)
    have h₂ := h g.2.1 ((idle_iff _ _).mpr fun x hx => ⟨(hd x hx).2.1, (hd x hx).2.2.2⟩)
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simpa [edgeBits, overwrite] using h₁.symm
    · simpa [edgeBits, overwrite, hg.symm] using h₂.symm
    · intro v hv
      obtain ⟨hi, ha, hb⟩ := (hid v).mp hv
      simpa [overwrite, Ne.symm ha, Ne.symm hb] using h v hi
  · rintro ⟨rfl, h⟩ v hv
    by_cases ha : g.1 = v
    · subst v
      simp [overwrite, edgeBits]
    by_cases hb : g.2.1 = v
    · subst v
      simp [overwrite, edgeBits, Ne.symm ha]
    simpa [overwrite, Ne.symm ha, Ne.symm hb] using h v ((hid v).mpr ⟨hv, ha, hb⟩)

theorem matrix_append {l : List (WordGate L)} {g : WordGate L}
    (hg : g.1 ≠ g.2.1) (hd : ∀ h ∈ l, Apart h g) (z y : StateBits L) :
    (∑ a : EdgeSpace, asGI (g.2.2 (edgeBits g y) a) * matrix l z (overwrite g y a)) =
      matrix (l ++ [g]) z y := by
  have hinv (a : EdgeSpace) :
      l.map (fun h => element h z (overwrite g y a)) = l.map (fun h => element h z y) := by
    apply List.map_congr_left
    intro h hh
    obtain ⟨ha, hb, hc, hd'⟩ := hd h hh
    simp [element, edgeBits, overwrite, ha, hb, hc, hd']
  simp only [matrix, agree_overwrite hg hd, hinv]
  rw [sum_eq_single (edgeBits g z)]
  · simp only [true_and, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]
    split
    · exact mul_comm _ _
    · exact mul_zero _
  · intro a _ ha
    simp [ha]
  · simp

/-- The matrix acts on the amplitudes of *any* already evaluated prefix. -/
theorem run_layer (gs l : List (WordGate L)) (hm : Matching l) (y : StateBits L) :
    asGI (run (gs ++ l) y) = ∑ z, matrix l z y * asGI (run gs z) := by
  induction l using List.reverseRecOn generalizing y with
  | nil =>
    have h : ∀ z : StateBits L, (∀ v, idle ([] : List (WordGate L)) v → z v = y v) ↔ z = y :=
      fun z => by simp [idle, funext_iff]
    simp only [matrix, h]
    simp
  | append_singleton l g ih =>
    have hg : g.1 ≠ g.2.1 := hm.1 g (by simp)
    have hl : Matching l := ⟨fun k hk => hm.1 k (by simp [hk]), (List.pairwise_append.mp hm.2).1⟩
    have hd : ∀ k ∈ l, Apart k g :=
      fun k hk => (List.pairwise_append.mp hm.2).2.2 k hk g (by simp)
    rw [← List.append_assoc]
    have he : run (gs ++ l ++ [g]) = advance (run (gs ++ l)) g := by
      simp [run]
    rw [he, advance, asGI_sum]
    change (∑ a : EdgeSpace, asGI (IntegerQuery.mul (g.2.2 (edgeBits g y) a)
      (run (gs ++ l) (overwrite g y a)))) = _
    simp only [asGI_mul, ih hl, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← matrix_append hg hd, sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end Paper.TensorCost
