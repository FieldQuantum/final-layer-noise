import Paper.TensorChainComplex

/-!
# Normalization from integer to complex transfer

A single denominator works for every history. Each gate contributes two
factors of the entry scale, and the boundary indicators are unchanged.
In particular the normalized complex sum of the rounded histories is real
and nonnegative without clipping.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Exact
open Finset FinalLayer Paper.Circuit Paper.Strip Paper.TensorCost
open Paper.IntegerQuery (exponent numerator)
open Paper.GatePrecision (entry encode coeff approxRun)
open scoped ComplexConjugate
noncomputable section

variable {L d : ℕ}

private theorem entry_scale (r : ℕ) (U : Gate EdgeSpace) (a b : EdgeSpace) :
    GaussianInt.toComplex (asGI (encode r U a b)) =
      rounded r U a b * (2:ℂ)^(r+1) := by
  rw [GaussianInt.toComplex_def₂, ← show ((2:ℝ) : ℂ) = 2 by norm_num, ← Complex.ofReal_pow]
  apply Complex.ext <;> simp only [asGI, rounded, coeff, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] <;> field_simp

theorem gate_scale (r : ℕ) (g : Occ L) (t : Fin d) (u v : Hist d) :
    GaussianInt.toComplex (gate t (entry r g) u v) =
      doubled (rounded r) t g.2.2 u v * ((2:ℂ)^(r+1))^2 := by
  simp only [gate, GatePrecision.entry, map_mul, GaussianInt.toComplex_star, entry_scale,
    map_pow, map_ofNat, doubled, Complex.star_def]
  ring

variable (ls : Physical L d) (A : Finset (Site L)) (i : Site L)
  (x : Site L → Bool) (s : Bool)

theorem boundary_scale (r : ℕ) (v : Site L) (u : Hist d) :
    GaussianInt.toComplex (wire (encoded ls r) A i x s v u) =
      boundary ls A i x s v u := by
  have he (t : Fin d) : idle (encoded ls r t) v = idle (layout ls t) v := by
    rw [encoded, layout, idle, idle, List.all_map, List.all_map]
    rfl
  simp only [boundary, wire, he]

private theorem prod_scalar {α : Type} (l : List α) (f : α → ℂ) (a : ℂ) :
    (l.map fun u => f u * a).prod = (l.map f).prod * a ^ l.length := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ]
    ring

theorem layer_scale (r : ℕ) (h : Site L → Hist d) (t : Fin d) :
    GaussianInt.toComplex
      (((encoded ls r t).map fun g => gate t g (h g.1) (h g.2.1)).prod) =
      ((ls t).map fun g => doubled (rounded r) t g.2.2 (h g.1) (h g.2.1)).prod *
        (((2:ℂ)^(r+1))^2) ^ (ls t).length := by
  simp only [map_list_prod, encoded, List.map_map, Function.comp_def, gate_scale]
  exact prod_scalar (ls t) (fun g => doubled (rounded r) t g.2.2 (h g.1) (h g.2.1)) _

theorem path_scale (r : ℕ) (h : Site L → Hist d) :
    GaussianInt.toComplex (path (encoded ls r) A i x s h) =
      pathValue ls (rounded r) A i x s h *
        ((2:ℂ)^exponent r (List.ofFn ls).flatten.length)^2 := by
  simp only [path, map_mul, map_prod, boundary_scale, layer_scale, pathValue]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc]
  rw [exponent, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  rw [pow_mul (2:ℂ) (r+1), ← pow_mul ((2:ℂ)^(r+1)) 2, Nat.mul_comm 2,
    pow_mul ((2:ℂ)^(r+1)) _ 2]
  rfl

theorem encoded_flatten (r : ℕ) :
    (List.ofFn (encoded ls r)).flatten = (List.ofFn ls).flatten.map (entry r) := by
  rw [List.map_flatten, List.map_ofFn]
  rfl

theorem rounded_sum (r : ℕ) (hm : ∀ t, Matching (layout ls t)) :
    ∑ h, pathValue ls (rounded r) A i x s h =
      (FinitePrecision.joint (bornProb (approxRun r (List.ofFn ls).flatten)) A i x s : ℂ) := by
  have hc : ∀ t, Matching (encoded ls r t) := fun t => (matching_iff ls r t).mpr (hm t)
  have he := congrArg GaussianInt.toComplex
    (paths_eq_numerator (encoded ls r) hc A i x s)
  rw [map_sum, map_natCast, encoded_flatten] at he
  simp_rw [path_scale] at he
  rw [← sum_mul] at he
  have ha := congrArg Complex.ofReal
    (IntegerQuery.numerator_eq (List.ofFn ls).flatten r A i x s)
  push_cast at ha
  rw [ha] at he
  exact mul_right_cancel₀
    (show ((2:ℂ)^exponent r (List.ofFn ls).flatten.length)^2 ≠ 0 by norm_num) he

end
end Paper.TensorChain.Exact
