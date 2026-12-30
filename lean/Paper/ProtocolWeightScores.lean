import Paper.ProtocolWeightReadout

/-!
# SM S9. Weighted XEB at arbitrary prefixes

The target uses the independent fault law up to the requested depth.
Both the deepest-depth conditioning event and the analytic weight
remain fixed at the shorter depths.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical Paper.Empirical.Calibration
open Paper.Empirical.Conditional Paper.RouteEstimates Paper.RouteEstimates.Sycamore
open FinalLayer
noncomputable section

variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}

namespace Device

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {V : Type} [Fintype V] [DecidableEq V]
  (M : Device A) (G : Schedule A M.layer V) (e : V ↪ Site L) (w : ℕ)

def targetXEB (γ q : V → ℝ) (d : Fin 41) :=
  score (Fintype.card V) (ideal (born G) M.z d)
    (push (product (portion (through M.layer d) M.p)) (M.observed G e w γ q d))

theorem xeb_prefix (γ q : V → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hG : M.TerminalZ G) (hd : d ≤ M.depth) (hB : 0 < B) (hm : 0 < m d) :
    mean (M.plan.outputs B m (M.kernel G e w γ q))
      (M.plan.sampleXEB B m d (ideal (born G) M.z d)) = M.targetXEB G e w γ q d := by
  have h := M.plan.xeb_mean (M.kernel_sum G e w γ hq) hB d hm (ideal (born G) M.z d)
    (M.kernel_invisible G e w γ q hG hd)
  have sp : ∑ x, product (portion (through M.layer d) M.p) x = 1 :=
    sum_product fun i => M.total i
  rw [h,targetXEB,score_mix M.plan.total,score_mix sp]
  exact prefix_mean M.p M.total (through M.layer d) fun u =>
    score (Fintype.card V) (ideal (born G) M.z d) (M.observed G e w γ q d u)

omit [∀ i, DecidableEq (A i)] in
theorem sycamore_target (d : Fin 41) :
    M.targetXEB G e 5 (fun _ => 0.026) (fun _ => 1/2) d =
      Sycamore.target M.p M.z (born G) e d := rfl

end Device

variable {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : ∀ r, V r → ℝ)

def scoreLaw (B : ℕ) (m : Fin 41 → ℕ) :=
  product (fun r => (M r).plan.outputs B m ((M r).kernel (G r) (loc r) w (γ r) (q r)))

def patchScore (B : ℕ) (m : Fin 41 → ℕ) (d : Fin 41) :=
  product (fun r => (M r).plan.sampleXEB B m d (ideal (born (G r)) (M r).z d))

theorem product_prefix (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    mean (scoreLaw M G loc w γ q B m) (patchScore M G B m d) =
      ∏ r, (M r).targetXEB (G r) (loc r) w (γ r) (q r) d := by
  unfold scoreLaw patchScore
  refine (independent_product _ _).trans ?_
  exact prod_congr rfl fun r _ =>
    (M r).xeb_prefix (G r) (loc r) w (γ r) (q r) (hq r) (hG r) (hd r) hB hm

end
end Paper.ProtocolWeight
