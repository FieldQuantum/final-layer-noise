import Paper.ProtocolWeightPrefix
import Paper.ProtocolWeightXEB

/-!
# SM S9. XEB output kernel with site-dependent readout

Every draw uses a fresh replacement mask, then the sliding-window
proposal on the retained sites, then the replacement bits. The kernel
allows a separate discard probability and a separate bias at each site.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.Circuit Paper.Empirical.Patch Paper.Empirical.Calibration
open Paper.Empirical.Conditional Paper.RouteEstimates Paper.RouteEstimates.Sycamore
open FinalLayer
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
  {γ q : V → ℝ} {p : (V → Bool) → ℝ}

def output (p : (V → Bool) → ℝ) (e : V ↪ Site L) (w : ℕ) (γ q : V → ℝ) :=
  push (weight γ) fun S => push (proposal p e (univ \ S) w) (fill q S)

theorem output_nonneg (hp : ∀ y, 0 ≤ p y) (hγ : ∀ i, γ i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (e : V ↪ Site L) (w : ℕ) (y : V → Bool) :
    0 ≤ output p e w γ q y := by
  unfold output push
  exact sum_nonneg fun S _ => mul_nonneg (weight_nonneg hγ S)
    (sum_nonneg fun z _ => mul_nonneg (proposal_nonneg hp e _ w z)
      ((fill_stochastic hq S).1 z y))

theorem output_sum (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (e : V ↪ Site L) (w : ℕ) (γ : V → ℝ) :
    ∑ y, output p e w γ q y = 1 := by
  have hs (S : Finset V) : ∑ y, push (proposal p e (univ \ S) w) (fill q S) y = 1 := by
    unfold push
    rw [sum_comm]
    simp only [← mul_sum,(fill_stochastic hq S).2,mul_one,proposal_sum hp sp]
  rw [output]
  simp only [push] at hs ⊢
  rw [sum_comm]
  refine Eq.trans ?_ (weight_sum γ)
  exact sum_congr rfl fun S _ => by rw [← mul_sum,hs S,mul_one]

theorem fair (p : (V → Bool) → ℝ) (e : V ↪ Site L) (w : ℕ) (δ : ℝ) :
    output p e w (fun _ => δ) (fun _ => 1/2) = fairProposal δ p e w := rfl

namespace Device

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  (M : Device A) (G : Schedule A M.layer V) (e : V ↪ Site L) (w : ℕ)

def observed (γ q : V → ℝ) (d : Fin 41)
    (u : ∀ i : ↥(through M.layer d), A i) := output (born G d u) e w γ q

def kernel (γ q : V → ℝ) := atDepth (through M.layer) (M.observed G e w γ q)

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
theorem kernel_sum (γ : V → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (x) (d) :
    ∑ y, M.kernel G e w γ q x d y = 1 :=
  output_sum (bornProb_nonneg _) (born_sum G _ _) hq e w γ

theorem kernel_invisible (γ q : V → ℝ) (hG : M.TerminalZ G)
    {d : Fin 41} (hd : d ≤ M.depth) (x) (hx : x ∈ M.plan.H) :
    M.kernel G e w γ q x d = M.kernel G e w γ q M.plan.z d :=
  congrArg (fun p => output p e w γ q) (M.invisible G hG hd hx)

theorem normalized (hγ : ∀ i, γ i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (B : ℕ) (m : Fin 41 → ℕ) :
    let p := M.plan.outputs B m (M.kernel G e w γ q)
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) :=
  M.plan.outputs_normalized (fun _ _ => output_nonneg (bornProb_nonneg _) hγ hq e w)
    (M.kernel_sum G e w γ hq) B m

end Device
end
end Paper.ProtocolWeight
