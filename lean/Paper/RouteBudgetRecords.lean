import Paper.ReviewTensorBudget
import Paper.CyclePrecisionTV

/-!
# Separate numerical errors at the true window records

Keep the normalized transition of the contracted joint masses as an
intermediate Bernoulli law. The two conditional distances below share the
true record weights, including records on which the computed mass vanishes.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.OracleInput (bits gateBits rule estimate rule_prob)
open Paper.FinitePrecision (joint joint_split joint_congr normalize normalize_spec)
open Paper.ReadoutSeeds (Table)

variable {L d m w : ℕ} {σ : ℕ → Fin 4} {U : Gates σ L d}
  {ls : Table L} {ε : ℝ} {p : (Site L → Bool) → ℝ}

/-- The normalized pair before truncating to a finite random word. -/
def transition (ls : Table L) (r : ℕ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) : ℝ :=
  normalize (estimate ls r A i x false) (estimate ls r A i x true)

/-- First part of the true-record comparison, caused by contraction. -/
def contraction (p : (Site L → Bool) → ℝ) (ls : Table L) (r w : ℕ)
    (T : Finset (Site L)) : ℝ :=
  ∑ i ∈ T, ∑ x, p x * tv (bit (condFalseOn p (retainedWindow T w i) i x))
    (bit (transition ls r (retainedWindow T w i) i x))

/-- Second part, caused by replacing the normalized coin by the integer draw. -/
def truncation (p : (Site L → Bool) → ℝ) (ls : Table L) (r b w : ℕ)
    (T : Finset (Site L)) : ℝ :=
  ∑ i ∈ T, ∑ x, p x * tv (bit (transition ls r (retainedWindow T w i) i x))
    (bit ((rule ls b).prob (retainedWindow T w i) i x))

theorem retained_split (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (ls : Table L) (r b w : ℕ) (T : Finset (Site L)) :
    tv (marginalDist p T) ((rule ls b).law T w) ≤
      tv (marginalDist p T) (rowSampler p T w) +
        contraction p ls r w T + truncation p ls r b w T := by
  refine (RoundingBridge.tv_additive hp hs (rule ls b) T w).trans ?_
  rw [add_assoc,contraction,truncation,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp x)
  have ht (a b : ℝ) : tv (bit a) (bit b) = |a-b| := by
    rw [tv_bit,show 2*a-1-(2*b-1) = 2*(a-b) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  rw [← ht]
  exact tv_triangle _ _ _

theorem contraction_record (ha : CyclePrecision.Accurate U (gateBits L d m) ls)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :
    let q := born σ L d U
    marginalOn q A x * tv (bit (condFalseOn q A i x))
      (bit (transition ls (gateBits L d m) A i x)) ≤
      1 / (2:ℝ)^(L*L + bits (L*L) m) := by
  intro q
  have hj (s : Bool) : 0 ≤ joint q A i x s :=
    sum_nonneg fun y _ => born_nonneg _ _ _ U y
  have hr : (joint q A i x false + joint q A i x true) * condFalseOn q A i x =
      joint q A i x false := by
    rw [joint_split]
    unfold condFalseOn
    dsimp only
    split
    · rename_i h
      rw [h,zero_mul]
      linarith [joint_split q A i x,hj false,hj true]
    · rename_i h
      exact mul_div_cancel₀ _ h
  have he := CyclePrecision.estimate_error (m := L*L + bits (L*L) m) ha A i x
  obtain ⟨hp,hu,hq⟩ := normalize_spec (estimate ls (gateBits L d m) A i x false)
    (estimate ls (gateBits L d m) A i x true)
  rw [← joint_split]
  exact transition_precision (hj false) (hj true) (he false) (he true) hr hq hp hu

/-- Group the true-law sum by the window record. Each fiber has the
mass that appears on the left side of the conditional estimate. -/
theorem contraction_window (ha : CyclePrecision.Accurate U (gateBits L d m) ls)
    (A : Finset (Site L)) (i : Site L) :
    let q := born σ L d U
    (∑ x, q x * tv (bit (condFalseOn q A i x))
      (bit (transition ls (gateBits L d m) A i x))) ≤
      (2:ℝ)^A.card * (1 / (2:ℝ)^(L*L + bits (L*L) m)) := by
  intro q
  rw [← sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict A) (fun _ _ => mem_univ _)]
  refine le_trans (b := ∑ _ : ↥A → Bool, 1 / (2:ℝ)^(L*L + bits (L*L) m)) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    have hf : univ.filter (fun x => Paper.Sampler.restrict A x = z) =
        univ.filter (agreeOn A (pad A z)) := by
      ext x
      simp only [mem_filter, funext_iff, agreeOn_pad_iff Subset.rfl, Paper.Sampler.restrict]
    rw [hf]
    refine le_trans ?_ (contraction_record ha A i (pad A z))
    rw [marginalOn,sum_mul]
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    have h := (mem_filter.mp hx).2
    rw [← condFalseOn_congr h]
    unfold transition estimate
    rw [← joint_congr h,← joint_congr h]
  · simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,le_refl]


theorem contraction_bound (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (ha : CyclePrecision.Accurate U (gateBits L d m) ls) (T : Finset (Site L)) (w : ℕ) :
    contraction (born σ L d U) ls (gateBits L d m) w T ≤ ε/4 := by
  refine le_trans ?_ (ReviewTensor.record_budget hL he.le T w)
  refine sum_le_sum fun i _ => (contraction_window ha (retainedWindow T w i) i).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (ReviewTensor.joint_grid (Nat.mul_pos hL hL) he hm).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem truncation_bound (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (ls : Table L) (r w : ℕ) (T : Finset (Site L)) :
    truncation p ls r (bits (L*L) m) w T ≤ ε/8 := by
  refine le_trans ?_ (ReviewTensor.transition_budget hL he.le T)
  refine sum_le_sum fun i _ => ?_
  refine le_trans (b := ∑ x, p x * (ε / (8*↑(L*L)))) ?_ ?_
  · refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
    rw [rule_prob _ _ r]
    exact (ReviewTensor.transition_grid (Nat.mul_pos hL hL) he hm _ _).2.2
  · rw [← sum_mul,hs,one_mul]

/-- Averages over independent masks always use the exact rate. -/
def average (g : ℝ) (f : Finset (Site L) → ℝ) : ℝ :=
  ∑ S, maskWeight g S * f (univ \ S)

theorem average_mono {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1)
    {f k : Finset (Site L) → ℝ} (h : ∀ T, f T ≤ k T) :
    average g f ≤ average g k :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _)
    (mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg (sub_nonneg.mpr hg.2) _))

theorem average_le {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1)
    {f : Finset (Site L) → ℝ} {c : ℝ} (h : ∀ T, f T ≤ c) :
    average g f ≤ c := by
  refine (average_mono hg (k := fun _ => c) h).trans_eq ?_
  have hn : (∑ S : Finset (Site L), maskWeight g S) = 1 := by
    rw [← powerset_univ]
    exact mask_normalized g
  rw [average,← sum_mul,hn,one_mul]

/-- The two allowances are separately valid at each retained set before
averaging. The window TV on the right uses the ideal, exact circuit. -/
theorem retained_average {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1)
    (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (ha : CyclePrecision.Accurate U (gateBits L d m) ls) (w : ℕ) :
    let p := born σ L d U
    let r := gateBits L d m
    let b := bits (L*L) m
    let C := average g (contraction p ls r w)
    let D := average g (truncation p ls r b w)
    average g (fun T => tv (marginalDist p T) ((rule ls b).law T w)) ≤
      retainedTV σ L d w g U + C + D ∧ C ≤ ε/4 ∧ D ≤ ε/8 := by
  intro p r b C D
  have hp := born_nonneg σ L d U
  have hs := born_sum σ L d U
  refine ⟨?_,average_le hg (fun T => contraction_bound hL he hm ha T w),
    average_le hg (truncation_bound hL he hm hp hs ls r w)⟩
  refine (average_mono hg (fun T => retained_split hp hs ls r b w T)).trans_eq ?_
  simp only [average,mul_add,sum_add_distrib]
  rfl

end
end Paper.RouteBudget
