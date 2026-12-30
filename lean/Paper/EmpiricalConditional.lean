import Paper.EmpiricalPatchEstimate

/-!
# SM S9. Nonempty noise records and reuse across circuit depths

A draw conditioned on at least one fault in the longest circuit can have
a fault-free prefix. The formulas account for that mass exactly and allow
arbitrary finite outcome types at each location.
-/

set_option autoImplicit false
namespace Paper.Empirical.Conditional
open Finset FinalLayer Paper.ObservableMean
noncomputable section

section Single
variable {X : Type} [DecidableEq X] [Fintype X] {q : X → ℝ}

def except (q : X → ℝ) (z x : X) : ℝ := if x = z then 0 else q x / (1-q z)

omit [Fintype X] in
theorem except_nonneg (h : ∀ x, 0 ≤ q x) {z : X} (hz : q z ≤ 1) (x : X) :
    0 ≤ except q z x := by
  unfold except
  split
  · exact le_rfl
  · exact div_nonneg (h x) (sub_nonneg.mpr hz)

theorem except_sum (s : ∑ x, q x = 1) {z : X} (hz : q z < 1) :
    ∑ x, except q z x = 1 := by
  rw [← sum_erase_add _ _ (mem_univ z),show except q z z = 0 from if_pos rfl,add_zero]
  have h : ∑ x ∈ univ.erase z, except q z x = ∑ x ∈ univ.erase z, q x / (1-q z) :=
    sum_congr rfl fun _ hx => if_neg (mem_erase.mp hx).1
  rw [h,← sum_div,sum_erase_eq_sub (mem_univ z),s,div_self (sub_pos.mpr hz).ne']

theorem split (h : ∀ x, 0 ≤ q x) (s : ∑ x, q x = 1) (z : X) (f : X → ℝ) :
    mean q f = q z * f z + (1-q z) * mean (except q z) f := by
  have e := stratified_mean h s {z} f (f z) (fun _ hx => by rw [mem_singleton.mp hx])
  simp only [sum_singleton] at e
  rw [e]
  congr 2
  unfold mean
  rw [← sum_add_sum_compl ({z} : Finset X)]
  simp only [sum_singleton,show except q z z = 0 from if_pos rfl,zero_mul,zero_add]
  refine sum_congr rfl fun x hx => ?_
  rw [except,if_neg (fun g => mem_compl.mp hx (mem_singleton.mpr g)),div_mul_eq_mul_div]

theorem weighted_batch {M : ℕ} (h : ∀ x, 0 ≤ q x) (s : ∑ x, q x = 1)
    (z : X) (hz : q z < 1) (f : X → ℝ) (hm : 0 < M) :
    mean (iid (except q z)) (fun xs : Fin M → X =>
      q z * f z + (1-q z) * empirical f xs) = mean q f := by
  have he := empirical_mean (except_sum s hz) f hm
  have hs := iid_sum (except_sum s hz) M
  rw [split h s z f]
  unfold mean at he ⊢
  simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
  rw [← he,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Single

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def product (w : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ := ∏ i, w i (x i)

def portion {B : I → Type} (T : Finset I) (x : ∀ i, B i) (i : ↥T) := x i

def join (T : Finset I) :
    ((∀ i : ↥T, A i) × (∀ i : ↥(Tᶜ), A i)) ≃ (∀ i, A i) where
  toFun y i := if h : i ∈ T then y.1 ⟨i,h⟩ else y.2 ⟨i,mem_compl.mpr h⟩
  invFun x := (portion T x,portion Tᶜ x)
  left_inv y := by
    apply Prod.ext
    · funext i
      simp [portion,i.property]
    · funext i
      simp [portion,mem_compl.mp i.property]
  right_inv x := by
    funext i
    by_cases hi : i ∈ T <;> simp [portion,hi]

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem product_split (w : ∀ i, A i → ℝ) (T : Finset I) (x : ∀ i, A i) :
    product w x = product (portion T w) (portion T x) *
      product (portion Tᶜ w) (portion Tᶜ x) := by
  unfold product portion
  rw [prod_coe_sort T (fun i => w i (x i)),
    prod_coe_sort Tᶜ (fun i => w i (x i)),prod_mul_prod_compl]

omit [∀ i, DecidableEq (A i)] in
theorem prefix_mean (w : ∀ i, A i → ℝ) (s : ∀ i, ∑ y, w i y = 1)
    (T : Finset I) (f : (∀ i : ↥T, A i) → ℝ) :
    mean (product w) (fun x => f (portion T x)) = mean (product (portion T w)) f := by
  have h (z) : portion T (join (A := A) T z) = z.1 :=
    congrArg Prod.fst ((join T).symm_apply_apply z)
  have h' (z) : portion Tᶜ (join (A := A) T z) = z.2 :=
    congrArg Prod.snd ((join T).symm_apply_apply z)
  have hs : ∑ y, product (portion Tᶜ w) y = 1 :=
    patch_normalized _ (fun i => s i)
  unfold mean
  rw [← Equiv.sum_comp (join (A := A) T),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [product_split w T,h,h',← sum_mul,← mul_sum,hs,mul_one]

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [DecidableEq I] in
theorem no_fault (w : ∀ i, A i → ℝ) (z : ∀ i, A i) (p : I → ℝ)
    (h : ∀ i, w i (z i) = 1-p i) : product w z = ∏ i, (1 - p i) :=
  prod_congr rfl fun i _ => h i

theorem weighted_prefix (w : ∀ i, A i → ℝ) (h : ∀ i y, 0 ≤ w i y)
    (s : ∀ i, ∑ y, w i y = 1) (z : ∀ i, A i) (T : Finset I) (f : (∀ i : ↥T, A i) → ℝ) :
    mean (product (portion T w)) f =
      product w z * f (portion T z) +
        (1 - product w z) * mean (except (product w) z) (fun x => f (portion T x)) := by
  rw [← prefix_mean w s T]
  exact split (fun _ => prod_nonneg fun i _ => h i _) (patch_normalized w s) z _

theorem prefix_correction (w : ∀ i, A i → ℝ) (h : ∀ i y, 0 ≤ w i y)
    (s : ∀ i, ∑ y, w i y = 1) (z : ∀ i, A i) (T : Finset I) (f : (∀ i : ↥T, A i) → ℝ) :
    let a := product w z
    let b := product (portion T w) (portion T z)
    (1-a) * mean (except (product w) z) (fun x => f (portion T x)) =
      (b-a) * f (portion T z) +
        (1-b) * mean (except (product (portion T w)) (portion T z)) f := by
  intro a b
  have e := weighted_prefix w h s z T f
  have he := split (q := product (portion T w)) (fun _ => prod_nonneg fun i _ => h i _)
    (patch_normalized _ (fun i => s i)) (portion T z) f
  unfold a b
  linear_combination he - e

end
end Paper.Empirical.Conditional
