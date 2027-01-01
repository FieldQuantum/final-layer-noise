import Paper.RouteEstimatesLast
import Paper.RouteEstimatesCovariance
import Paper.ReviewIterateMasks

/-!
# SM S10. Normalized circuit, mask and record averages

The default mask is uniform among sets of the given cardinality.
A Bernoulli mask and arbitrary circuit-dependent mask distributions
are also allowed. Circuit weights can be uniform or explicitly supplied.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.ObservableMean Paper.Empirical
open FinalLayer (maskWeight mask_normalized)
noncomputable section

variable {r c k N : ℕ}

abbrev Masks (r c : ℕ) := Finset (Cell r c)

def fixed (k : ℕ) (S : Masks r c) : ℝ :=
  if S ∈ (univ : Masks r c).powersetCard k then 1 / ((r*c).choose k : ℝ) else 0

theorem fixed_nonneg (k : ℕ) (S : Masks r c) : 0 ≤ fixed k S := by
  unfold fixed
  split <;> positivity

theorem fixed_mean (k : ℕ) (f : Masks r c → ℝ) :
    mean (fixed k) f =
      (∑ S ∈ (univ : Masks r c).powersetCard k, f S) / (r*c).choose k := by
  unfold mean fixed
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum,one_div,inv_mul_eq_div,← sum_div]

theorem fixed_sum (hk : k ≤ r*c) : ∑ S : Masks r c, fixed k S = 1 := by
  have h : 0 < (((r*c).choose k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have he := fixed_mean k (fun _ : Masks r c => 1)
  simpa only [mean,mul_one,sum_const,card_powersetCard,card_univ,nsmul_eq_mul,
    Cell,Fintype.card_prod,Fintype.card_fin,div_self h.ne'] using he

theorem bernoulli_sum (γ : ℝ) : ∑ S : Masks r c, maskWeight γ S = 1 := by
  simpa only [powerset_univ] using mask_normalized (I := Cell r c) γ

theorem bernoulli_nonneg {γ : ℝ} (h : γ ∈ Set.Icc (0:ℝ) 1) (S : Masks r c) :
    0 ≤ maskWeight γ S :=
  mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)

theorem conditioned {γ : ℝ}
    (h : 0 < ∑ S ∈ (univ : Masks r c).powersetCard k, maskWeight γ S)
    (f : Masks r c → ℝ) :
    (∑ S ∈ (univ : Masks r c).powersetCard k, maskWeight γ S * f S) /
        (∑ S ∈ (univ : Masks r c).powersetCard k, maskWeight γ S) =
      mean (fixed k) f := by
  rw [Paper.ReviewIterate.Masks.uniform h f,fixed_mean]
  simp [Cell]

abbrev Trial (U : Type) (r c : ℕ) := U × Masks r c × (Cell r c → Bool)

variable {U : Type} [Fintype U]
  {p : U → ℝ} {q : U → Masks r c → ℝ} {P : U → Law r c}

def trial (p : U → ℝ) (q : U → Masks r c → ℝ) (P : U → Law r c) : Trial U r c → ℝ :=
  joint p fun u => joint (q u) (fun _ => P u)

def result (P : U → Law r c) (w : ℕ) (t : Trial U r c) :=
  rowChange (P t.1) t.2.1 w t.2.2

omit [Fintype U] in
theorem trial_nonneg (hp : ∀ u, 0 ≤ p u) (hq : ∀ u S, 0 ≤ q u S)
    (hP : ∀ u x, 0 ≤ P u x) (t : Trial U r c) : 0 ≤ trial p q P t :=
  joint_nonneg hp (fun u => joint_nonneg (hq u) (fun _ => hP u)) t

theorem trial_sum (sp : ∑ u, p u = 1) (sq : ∀ u, ∑ S, q u S = 1)
    (sP : ∀ u, ∑ x, P u x = 1) : ∑ t, trial p q P t = 1 :=
  joint_sum sp fun u => joint_sum (sq u) (fun _ => sP u)

theorem trial_display (p : U → ℝ) (q : U → Masks r c → ℝ) (P : U → Law r c) (w : ℕ) :
    mean (trial p q P) (result P w) =
      (1/(c:ℝ)) * ∑ i ∈ bottom r c, mean p (fun u => mean (q u) (fun S => delta (P u) S w i)) := by
  unfold trial result
  rw [joint_mean _ _ (fun u (t : Masks r c × (Cell r c → Bool)) => rowChange (P u) t.1 w t.2)]
  simp_rw [fun u => joint_mean (q u) (fun _ => P u) (fun S => rowChange (P u) S w)]
  exact finite_display p P q w

theorem uniform_circuits (hN : 0 < N) : ∑ _ : Fin N, 1 / (N:ℝ) = 1 := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity)]

/-- The left side averages records and masks per circuit. The right side
gives the manuscript's sum of expected site errors divided by the width. -/
theorem fixed_display (hN : 0 < N) (hk : k ≤ r*c) (P : Fin N → Law r c)
    (hP : ∀ u x, 0 ≤ P u x) (sP : ∀ u, ∑ x, P u x = 1) (w : ℕ) :
    let law := trial (fun _ => 1 / (N:ℝ)) (fun _ => fixed k) P
    (∀ t, 0 ≤ law t) ∧ (∑ t, law t) = 1 ∧
    mean law (result P w) = (1/(c:ℝ)) * ∑ i ∈ bottom r c,
      ((∑ u : Fin N, (∑ S ∈ (univ : Masks r c).powersetCard k, delta (P u) S w i) /
          (r*c).choose k) / N) := by
  intro law
  refine ⟨trial_nonneg (fun _ => by positivity) (fun _ => fixed_nonneg k) hP,
    trial_sum (uniform_circuits hN) (fun _ => fixed_sum hk) sP,?_⟩
  unfold law
  rw [trial_display]
  refine congrArg (fun a : ℝ => 1 / (c:ℝ) * a) (sum_congr rfl fun i _ => ?_)
  simp_rw [fixed_mean]
  rw [mean,← mul_sum,one_div,inv_mul_eq_div]

end
end Paper.RouteEstimates.Rectangle
