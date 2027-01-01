import Paper.ReleasePatchGates
import Paper.ReleasePatchReset
import Paper.ReleasePatchScores
import Paper.EmpiricalCalibration

/-!
# SM S10. What even exact agreement of patch scores cannot certify

Both records are deterministic but the ideal probability evaluator is
a unitary circuit. Its two-qubit patches give the prescribed scores for
every positive shot count. At one endpoint of the assignment model the
sampler is exact, yet a comparison law with disjoint support gives all
the same scores. In particular the conclusion persists through products,
averaging over twenty instances, standard errors, and the log-linear fit.
This is a test of an inference from the statistic alone. It makes no
claim that a particular experimental record has these parameters.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Patch
open Paper.ObservableMean Paper.Empirical.Calibration
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {L M : ℕ}

/-- Each patch has its prescribed empirical score on either record. -/
theorem patch_score (t : R → ℝ) (ht : ∀ r, t r ∈ Set.Icc (-1 : ℝ) 1)
    (r : R) (hm : 0 < M) (b : Bool) :
    xeb 2 (bornProb (patchState (program t ht) r))
      (fun _ : Fin M => output R b r) = t r := by
  have hn : (M : ℝ) ≠ 0 := by positivity
  rw [xeb]
  simp only [program_prob,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- Vary a single patch and set all other scores to one. -/
def benchmark (r₀ : R) (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    List (Instruction (fun _ : R => Bool)) :=
  program (fun r => if r = r₀ then v else 1) (by
    intro r
    by_cases h : r = r₀
    · simpa [h] using hv
    · norm_num [h])

theorem product_score (r₀ : R) (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hm : 0 < M) (b : Bool) :
    scores (benchmark r₀ v hv) (fun _ : Fin M => output R b) = v := by
  simp only [scores,benchmark,Fintype.card_bool,patch_score _ _ _ hm b]
  rw [Fintype.prod_eq_single r₀ (fun r hr => if_neg hr),if_pos rfl]

/-- SM 2968–3000. Even zero conditional distance and exact agreement
of the product on all supported batches do not imply positive overlap
with an external law. Both batches have the stated normalized point laws.
The reference circuit may itself be used as the sole fault trajectory. -/
theorem disjoint_records {Ω : Type} [Fintype Ω] {u : Ω → ℝ} (su : ∑ a, u a = 1)
    (gs : Ω → List (Instruction (fun _ : R => Bool))) (loc : ∀ _ : R, Bool ↪ Site L)
    (w : ℕ) (r₀ : R) (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    {N : ℕ} (hm : 0 < M) (hn : 0 < N) :
    let γ : Rates (fun _ : R => Bool) := fun _ _ => 1
    let q := resetBias (output R false)
    let P := push u (fun a => target (gs a) γ q)
    let Q := push u (fun a => sample (gs a) loc γ q w)
    let H := point (output R true)
    P = Q ∧ mean u (fun a => estimate (gs a) loc γ w) = 0 ∧ tv Q H = 1 ∧
    (iid Q : (Fin M → Outcome (fun _ : R => Bool)) → ℝ) =
      point (fun _ => output R false) ∧
    (iid H : (Fin N → Outcome (fun _ : R => Bool)) → ℝ) =
      point (fun _ => output R true) ∧
    ∀ (xs : Fin M → Outcome (fun _ : R => Bool)) (ys : Fin N → Outcome (fun _ : R => Bool)),
      iid Q xs ≠ 0 → iid H ys ≠ 0 →
      scores (benchmark r₀ v hv) xs = v ∧ scores (benchmark r₀ v hv) ys = v := by
  intro γ q P Q H
  obtain ⟨hP,hQ,hE⟩ := reset_mixture su gs loc w (output R false)
  have hd : output R false ≠ output R true :=
    fun he => Bool.false_ne_true (congrFun (congrFun he r₀) true)
  change Q = _ at hQ
  rw [hQ]
  refine ⟨hP,hE,point_tv hd,iid_point _,iid_point _,?_⟩
  intro xs ys hx hy
  simp only [H,iid_point,point,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hx hy
  subst xs
  subst ys
  exact ⟨product_score r₀ v hv hm false, product_score r₀ v hv hn true⟩

variable {D : Type}

/-- Each depth and each instance can have a different ideal circuit and
a different positive number of shots. -/
def series (r₀ : R) (v : D → Fin 20 → ℝ)
    (hv : ∀ d i, v d i ∈ Set.Icc (-1 : ℝ) 1)
    (m : D → Fin 20 → ℕ) (b : Bool) (d : D) (i : Fin 20) : ℝ :=
  scores (benchmark r₀ (v d i) (hv d i)) (fun _ : Fin (m d i) => output R b)

/-- SM 2904–2925 and 3001–3014. Either family of supported records
realizes any prescribed table within the stated range, including positive,
nonconstant means. The fit is applied to the means, after forming products.
The rate is also the fractional drop of the fitted exponential. -/
theorem reported_curve [Fintype D] [Nonempty D] (r₀ : R) (v : D → Fin 20 → ℝ)
    (hv : ∀ d i, v d i ∈ Set.Icc (-1 : ℝ) 1) (hp : ∀ d, 0 < twenty (v d))
    (m : D → Fin 20 → ℕ) (hm : ∀ d i, 0 < m d i) (b : Bool)
    (x : D → ℝ) (hx : 0 < Fit.spread x) (t : ℝ) :
    let s := series r₀ v hv m b
    let μ := fun d => twenty (s d)
    s = v ∧ (∀ d, μ d = twenty (v d) ∧ circuitSE id (s d) = circuitSE id (v d)) ∧
    1 - Fit.exponential x μ (t + 1) / Fit.exponential x μ t =
      Fit.decay x (fun d => twenty (v d)) := by
  intro s μ
  have he : s = v := funext fun d => funext fun i =>
    product_score r₀ (v d i) (hv d i) (hm d i) b
  unfold μ
  rw [he]
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,(Fit.log_fit x _ hx hp 0 0 t).2⟩

end
end Paper.ReleasePatch
