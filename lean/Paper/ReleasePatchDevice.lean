import Paper.ReleasePatchModel
import Paper.ProtocolWeightCommon

/-!
# SM S10. Expected product reported by the shared-trajectory protocol

At each requested depth the noise-averaged sampler law factors into the
prefix laws of the individual patches. For the product of empirical XEB
scores, the weighted, cached experiment has the same expectation as
fresh joint samples from that law. Equality of the batch laws is not
used. In particular this calculation does not transfer variances.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch.Report

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Patch
open Paper.Empirical.Conditional Paper.ObservableMean Paper.ProtocolWeight
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore Paper.RouteEstimates.Distance
noncomputable section

variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V)

/-- Original independent fault law up to the requested depth. -/
def faults (d : Fin 41) :=
  product fun r => product (portion (ProtocolWeight.sites M d r) (M r).p)

/-- The reference circuit is evaluated at the identity fault record. -/
def reference (d : Fin 41) := atCut M G d (fun r => (M r).z)

/-- The exact noisy output, after averaging over fault trajectories. -/
def exactOutput (d : Fin 41) :=
  push (faults M d) fun x => Patch.target (programs M G d x) γ q

/-- The sliding-window output with the same noise and reference gates. -/
def sampledOutput (d : Fin 41) :=
  push (faults M d) fun x => sample (programs M G d x) loc γ q w

/-- One patch marginal, including faults, masks and replacement bits. -/
def marginal (d : Fin 41) (r : R) :=
  push (product (portion (ProtocolWeight.sites M d r) (M r).p))
    ((M r).observed (G r) (loc r) w (γ r) (q r) d)

omit [∀ r i, DecidableEq (A r i)] in
theorem faults_normalized (d : Fin 41) : Normalized (faults M d) :=
  ⟨nonneg_product (fun r => nonneg_product fun i => (M r).nonneg i),
   RouteEstimates.sum_product (fun r => RouteEstimates.sum_product fun i => (M r).total i)⟩

omit [Fintype R] [DecidableEq R] [∀ r i, DecidableEq (A r i)] in
theorem marginal_sum (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (d : Fin 41) (r : R) : ∑ y, marginal M G loc w γ q d r y = 1 := by
  have h (u) : ∑ y, (M r).observed (G r) (loc r) w (γ r) (q r) d u y = 1 :=
    output_sum (bornProb_nonneg _) (born_sum (G r) d u) (hq r) (loc r) w (γ r)
  unfold marginal push
  rw [sum_comm]
  simp only [← mul_sum,h,mul_one]
  exact RouteEstimates.sum_product fun i => (M r).total i

private theorem sample_product (gs : List (Instruction V)) (y : Outcome V) :
    sample gs loc γ q w y = ∏ r,
      ProtocolWeight.output (bornProb (patchState gs r)) (loc r) w (γ r) (q r) (y r) := by
  rw [← Coupled.record_bits,Fintype.sum_sigma]
  simp only [sample,push,draw,mul_sum,mul_assoc]

omit [∀ r i, DecidableEq (A r i)] in
/-- Independence of the prefix fault records and patch-local kernels
gives factorization after averaging. A common random trajectory mixing
different patches would require a different argument. -/
theorem sampled_product (d : Fin 41) :
    sampledOutput M G loc w γ q d = product (marginal M G loc w γ q d) := by
  funext y
  rw [sampledOutput,push,product]
  simp only [marginal,push]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,sample_product]
  refine congrArg (faults M d x * ·) (prod_congr rfl fun r _ => ?_)
  rw [ProtocolWeight.programs,patch_assemble]
  rfl

/-- SM 2904–2925. The cache is reused across many shots and depths.
Only the expectation of the specified product is identified with the
fresh-sample expectation. -/
theorem report_mean (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    mean (Coupled.run M G loc w γ q B m) (Coupled.xebReport M G B m d) =
      mean (iid (sampledOutput M G loc w γ q d)) (scores (M := m d) (reference M G d)) := by
  rw [Coupled.xeb_mean M G loc w γ q hq hG hd hB hm,sampled_product]
  symm
  refine (Coupled.iid_product (marginal M G loc w γ q d)
    (fun r => xeb (M := m d) (Fintype.card (V r))
      (bornProb (patchState (reference M G d) r)))).trans ?_
  refine prod_congr rfl fun r _ => ?_
  rw [xeb_iid _ _ (marginal_sum M G loc w γ q hq d r) hm,reference,patch_atCut]
  rfl

/-- SM 2968–3000. The mean reported conditional TV controls the two
noise-averaged model laws. It therefore controls this expected product
in the forward direction, with a dimension-dependent constant. For an
external law H, even the bound on the expected score of an independent
batch needs the discrepancy between H and the exact noisy model. -/
theorem transfer (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    let P := exactOutput M G γ q d
    let Q := sampledOutput M G loc w γ q d
    let experiment := Coupled.run M G loc w γ q B m
    let ε := mean experiment (Coupled.tvReport M G loc w B m d)
    let F := mean experiment (Coupled.xebReport M G B m d)
    let statistic := scores (M := m d) (reference M G d)
    Normalized P ∧ Normalized Q ∧ tv P Q ≤ ε ∧
      |F - mean (iid P) statistic| ≤ scale V * ε ∧
      ∀ H : Outcome V → ℝ, Normalized H →
        |tv H Q - tv H P| ≤ ε ∧
        |F - mean (iid H) statistic| ≤ scale V * (ε + tv H P) := by
  intro P Q experiment ε F statistic
  obtain ⟨hP,hQ,hE⟩ := averaged_laws (faults_normalized M d)
    (ProtocolWeight.programs M G d) loc w hγ hq
  have he : tv P Q ≤ ε := by
    unfold ε experiment
    rw [Coupled.tv_mean M G loc w γ q hq hG hd hB hm]
    simp only [estimate,conditional_mean] at hE
    exact hE
  have hf : F = mean (iid Q) statistic := report_mean M G loc w γ q hq hG hd hB hm
  rw [hf]
  refine ⟨hP,hQ,he,?_,fun H hH => external_comparison (reference M G d) hm hQ hH he⟩
  rw [abs_sub_comm]
  exact (expected_scores (reference M G d) hm hP.1 hP.2 hQ.1 hQ.2).trans
    (mul_le_mul_of_nonneg_left he (by unfold scale; positivity))

end
end Paper.ReleasePatch.Report
