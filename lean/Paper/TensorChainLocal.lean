import Paper.TensorChainCommon

/-!
# Common denominator inside a column

Take any sublist of the wire occurrences and independently any sublist of
gates in each layer. This includes every suffix used by the recursive
products, as well as prefixes and products in between. Every such complex
product has the same fixed-denominator representation as the vectors.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Dyadic
open Finset FinalLayer Paper.Circuit Paper.TensorCost
open Paper.IntegerQuery (WordGate)
noncomputable section

variable {L d : ℕ}

private theorem fin_product (f : Fin d → GaussianInt) (K : Fin d → ℕ)
    (h : ∀ t, mag (f t) ≤ 2^K t) :
    mag (∏ t, f t) ≤ 2^(d + ∑ t, K t) := by
  have he : (List.ofFn f).Sublist ((List.ofFn (id : Fin d → Fin d)).map f) := by
    simp only [List.map_ofFn, Function.comp_id, List.Sublist.refl]
  have hh := product_mag _ _ K (fun t _ => h t) he
  simpa only [List.map_ofFn, Function.comp_id, List.sum_ofFn, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm, List.prod_ofFn] using hh

variable (ls : Layers L d) (r : ℕ) (A : Finset (Site L))
  (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool)
  (hm : WordsBounded ls r) (hc : (List.ofFn ls).flatten.length ≤ d*(L*L))

include hc in
theorem column_count_le {j : ℕ} (hj : j < L) : columnCount ls j ≤ d*(L*L) :=
  (single_le_sum (f := columnCount ls) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hj)).trans ((sum_columnCount ls).le.trans hc)

variable {j : ℕ} (a b : Fin (dim w d i))
  {u : List GaussianInt} {gs : Fin d → List (WordGate L)}

def gateProduct (t : Fin d) (l : List (WordGate L)) : GaussianInt :=
  (l.map fun g => gate t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1)).prod

def coefficientProduct (t : Fin d) (l : List (WordGate L)) : ℂ :=
  (l.map fun g => gateValue r t g (adjacent w d i j a b g.1)
    (adjacent w d i j a b g.2.1)).prod

include hm hc in
theorem chunk_mag (hj : j < L) (hu : u.Sublist (wireTerms ls A w i x s j a))
    (hg : ∀ t, (gs t).Sublist (slice ls j t)) :
    mag (u.prod * ∏ t, gateProduct w i (j := j) a b t (gs t)) ≤ 2^eventBits L d r := by
  let K (t : Fin d) := (2*(r+2)+2)*(slice ls j t).length
  have hf (t : Fin d) : mag (gateProduct w i (j := j) a b t (gs t)) ≤ 2^K t :=
    gate_partial_mag ls w i j a b hm t ((hg t).map _)
  have hp := fin_product _ K hf
  have he : (∑ t, K t) = (2*(r+2)+2) * columnCount ls j := by
    simp only [K, columnCount, mul_sum]
  rw [he] at hp
  apply (mag_mul _ _).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (wire_partial_mag ls A w i x s j a hu)) hp).trans
  rw [← pow_succ', ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (colBits_le ls hc hj)
  unfold colBits
  omega

include hm hc in
theorem chunk_denominator (hj : j < L) (hu : u.Sublist (wireTerms ls A w i x s j a))
    (hg : ∀ t, (gs t).Sublist (slice ls j t)) :
    Representable L d r ((u.map GaussianInt.toComplex).prod *
      ∏ t, coefficientProduct r w i (j := j) a b t (gs t)) := by
  have hk : (∑ t, (gs t).length) ≤ d*(L*L) :=
    (sum_le_sum (fun t _ => (hg t).length_le)).trans (column_count_le ls hc hj)
  refine of_gates hk (chunk_mag ls r A w i x s hm hc a b hj hu hg) ?_
  rw [map_mul, map_list_prod, map_prod]
  have he (t : Fin d) :
      GaussianInt.toComplex (gateProduct w i (j := j) a b t (gs t)) =
        coefficientProduct r w i (j := j) a b t (gs t) * unitScale r ^ (gs t).length :=
    product_scale r t (gs t) (adjacent w d i j a b)
  simp_rw [he]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc]

include hm hc in
theorem entry_denominator (hj : j < L) :
    Representable L d r (decoded ls r A w i x s j a b) := by
  apply of_gates (column_count_le ls hc hj) _ (column_scale ls r A w i x s j a b)
  rw [chargedKernel_value]
  exact (kernel_mag ls A w i x s j a b hm).trans
    (Nat.pow_le_pow_right (by decide) (colBits_le ls hc hj))

theorem idle_denominator (v : Site L) (h : Hist d) (hu : u.Sublist (idleTerms ls v h)) :
    Representable L d r (u.map GaussianInt.toComplex).prod := by
  refine of_gates (k := 0) (Nat.zero_le _) ?_ (z := u.prod) ?_
  · exact (idle_partial_mag _ _ _ hu).trans (Nat.one_le_pow _ _ (by decide))
  · rw [map_list_prod, pow_zero, mul_one]

end
end Paper.TensorChain.Dyadic
