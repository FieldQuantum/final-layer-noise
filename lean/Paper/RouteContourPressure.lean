import Paper.RouteContourCounts
import Paper.ReviewDepthCountMatrix

/-!
# S11. Pressure using only the printed deletions

We group positive terms by the exact surviving family and the remaining
labels. The sum at each fixed pair is bounded by the entire one-label
fiber. These fibers use the same parity flip as the geometric construction.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape
open FinalLayer (Point)
open DepthGeometry (Box Incidence active disagreements Aligned)
open scoped Classical

noncomputable section

variable {W S Y : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ : ℕ} {θ θ' : ℝ} {m : Fin 4} {α : Finset Point → ℝ}

def fiber (W : Finset Point) (θ : ℝ) (Y : Finset Point) :=
  W.powerset.filter fun S => clean W θ S = Y

/-- The two inequalities on the printed fiber, with the true deleted length. -/
theorem deletion_fiber (h : Slice ℓ V I a) (ht : θ ≤ θ')
    (ha : ∀ S ∈ (active V I a).powerset, 0 ≤ α S)
    (hp : (∑ S ∈ (active V I a).powerset, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    let W := active V I a
    (∑ S ∈ fiber W θ Y, α S * Real.exp (-θ' * deleted W θ S)) ≤
      (∑ S ∈ fiber W θ Y, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ∧
    (∑ S ∈ fiber W θ Y, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1 := by
  intro W
  refine fiber_cost ht α (deleted W θ) (filter_subset _ _) ha ?_ hp
  intro S hs
  rw [← (mem_filter.mp hs).2]
  exact (cleaned h θ S).2.2

theorem clean_unique (h : Slice ℓ V I a) {S T : Finset Point}
    (hs : S ⊆ active V I a) (ht : T ⊆ active V I a)
    (hk : keep (active V I a) θ S = keep (active V I a) θ T)
    {r : Point} (hr : r ∈ active V I a)
    (hb : r ∈ clean (active V I a) θ S ↔ r ∈ clean (active V I a) θ T) :
    clean (active V I a) θ S = clean (active V I a) θ T := by
  apply reference_unique h.island (clean_mem hs θ) (clean_mem ht θ) _ hr hb
  rw [(cleaned h θ S).1,(cleaned h θ T).1,hk]

def charge (W : Finset Point) (θ' : ℝ) (α : Finset Point → ℝ) (S : Finset Point) :=
  α S * Real.exp (-θ' * disagreements W S)

def branch (W : Finset Point) (θ : ℝ) (K : Finset (Finset Edge)) (Y : Finset Point) :=
  (fiber W θ Y).filter fun S => keep W θ S = K

theorem branch_bound (h : Slice ℓ V I a) (ht : θ ≤ θ')
    (ha : ∀ S ∈ (active V I a).powerset, 0 ≤ α S)
    (hp : (∑ S ∈ (active V I a).powerset, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1)
    (K : Finset (Finset Edge)) :
    let W := active V I a
    (∑ S ∈ branch W θ K Y, charge W θ' α S) ≤
      ∏ C ∈ K, Real.exp (-θ' * C.card) := by
  intro W
  obtain ⟨hd,he⟩ := deletion_fiber h ht ha hp
  have hle : (∑ S ∈ branch W θ K Y, α S * Real.exp (-θ' * deleted W θ S)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hs _ =>
      mul_nonneg (ha S (mem_filter.mp hs).1) (Real.exp_pos _).le).trans (hd.trans he)
  rw [← Real.exp_sum,← mul_sum,← Nat.cast_sum]
  refine le_trans ?_ (mul_le_of_le_one_left (Real.exp_pos _).le hle)
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl ?_)
  intro S hs
  rw [charge,← (cleaned h θ S).2.1,(mem_filter.mp hs).2,
    Nat.cast_add,mul_add,Real.exp_add,mul_assoc]

/-- Reorder by the complete label fiber and then the survivor family.
Zero-weight unaligned configurations contribute zero to both sides. -/
theorem regroup (h : Slice ℓ V I a) (θ θ' : ℝ)
    (ha : ∀ S ∈ (active V I a).powerset, 0 ≤ α S)
    (hal : ∀ S ∈ (active V I a).powerset, 0 < α S → Aligned (active V I a) S m) :
    let W := active V I a
    (∑ S ∈ W.powerset, charge W θ' α S) =
      ∑ K ∈ (survivors W m θ).powerset, ∑ Y ∈ residual W K,
        ∑ S ∈ branch W θ K Y, charge W θ' α S := by
  intro W
  simp only [branch,fiber,sum_filter]
  rw [show (∑ K ∈ (survivors W m θ).powerset, ∑ Y ∈ residual W K, ∑ S ∈ W.powerset,
        if clean W θ S = Y then (if keep W θ S = K then charge W θ' α S else 0) else 0) =
      ∑ K ∈ (survivors W m θ).powerset, ∑ S ∈ W.powerset, ∑ Y ∈ residual W K,
        if clean W θ S = Y then (if keep W θ S = K then charge W θ' α S else 0) else 0
      from sum_congr rfl (fun _ _ => sum_comm)]
  rw [sum_comm (s := (survivors W m θ).powerset)]
  apply sum_congr rfl
  intro S hs
  rcases (ha S hs).eq_or_lt with hz|hp
  · simp [charge,← hz]
  have hk := mem_powerset.mpr (kept_subset (mem_powerset.mp hs) (hal S hs hp) θ)
  have hy : clean W θ S ∈ residual W (keep W θ S) :=
    mem_filter.mpr ⟨mem_powerset.mpr (clean_mem (mem_powerset.mp hs) θ),(cleaned h θ S).1⟩
  rw [sum_eq_single_of_mem _ hk]
  · simp [hy]
  · intro K _ hn
    simp [Ne.symm hn]

theorem pressure_product (h : Slice ℓ V I a) (ht : θ ≤ θ')
    (ha : ∀ S ∈ (active V I a).powerset, 0 ≤ α S)
    (hal : ∀ S ∈ (active V I a).powerset, 0 < α S → Aligned (active V I a) S m)
    (hp : ∀ Y ∈ (active V I a).powerset,
      (∑ S ∈ (active V I a).powerset, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    let W := active V I a
    (∑ S ∈ W.powerset, α S * Real.exp (-θ' * disagreements W S)) ≤
      2 * ∏ C ∈ survivors W m θ, (1 + Real.exp (-θ' * C.card)) := by
  intro W
  refine le_trans (regroup h θ θ' ha hal).le ?_
  rw [prod_one_add,mul_sum]
  refine sum_le_sum fun K _ => ?_
  apply (sum_le_sum (s := residual W K) fun Y hy =>
    branch_bound h ht ha (hp Y (mem_filter.mp hy).1) K).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_residual h.island K)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem pressure_exp (h : Slice ℓ V I a) (ht : θ ≤ θ')
    (ha : ∀ S ∈ (active V I a).powerset, 0 ≤ α S)
    (hal : ∀ S ∈ (active V I a).powerset, 0 < α S → Aligned (active V I a) S m)
    (hp : ∀ Y ∈ (active V I a).powerset,
      (∑ S ∈ (active V I a).powerset, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    let W := active V I a
    (∑ S ∈ W.powerset, α S * Real.exp (-θ' * disagreements W S)) ≤
      Real.exp (Real.log 2 + ∑ C ∈ survivors W m θ, Real.exp (-θ' * C.card)) := by
  intro W
  apply (pressure_product h ht ha hal hp).trans
  rw [Real.exp_add,Real.exp_log (by norm_num),Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply prod_le_prod (fun _ _ => by positivity)
  intro C _
  rw [add_comm]
  exact Real.add_one_le_exp _

end
end Paper.RouteContour
