import Paper.TensorChainNormalize

/-!
# Identification of the complex contraction with the exact circuit

Use finite sums throughout. Rational normalization agrees at every
precision. Taking the limit on the tensor side and the circuit side gives
an exact identity, without dividing by a conditioning probability.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Exact
open Filter Finset FinalLayer Paper.Circuit Paper.Strip Paper.TensorCost
open Paper.FinitePrecision (joint)
open Paper.GatePrecision (approxRun coeff_error amplitude_bounds)
open scoped Topology
noncomputable section

variable {L d : ℕ}

private theorem scale_zero : Tendsto (fun r : ℕ => 1 / (2:ℝ)^r) atTop (𝓝 0) := by
  simpa only [div_pow, one_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem entry_limit (U : Gate EdgeSpace) (a b : EdgeSpace) :
    Tendsto (fun r => rounded r U a b) atTop (𝓝 (actual U a b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) scale_zero
  rw [norm_sub_rev]
  exact coeff_error r U a b

theorem doubled_limit (t : Fin d) (U : Gate EdgeSpace) (u v : Hist d) :
    Tendsto (fun r => doubled (rounded r) t U u v) atTop (𝓝 (doubled actual t U u v)) :=
  (entry_limit U _ _).mul (entry_limit U _ _).star

private theorem layer_limit (l : Layer L) (t : Fin d) (h : Site L → Hist d) :
    Tendsto (fun r => (l.map fun g => doubled (rounded r) t g.2.2 (h g.1) (h g.2.1)).prod)
      atTop (𝓝 ((l.map fun g => doubled actual t g.2.2 (h g.1) (h g.2.1)).prod)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (doubled_limit t _ _ _).mul ih

variable (ls : Physical L d) (A : Finset (Site L)) (i : Site L)
  (x : Site L → Bool) (s : Bool)

theorem path_limit (h : Site L → Hist d) :
    Tendsto (fun r => pathValue ls (rounded r) A i x s h) atTop
      (𝓝 (pathValue ls actual A i x s h)) := by
  unfold pathValue
  exact tendsto_const_nhds.mul (tendsto_finset_prod _ fun t _ => layer_limit (ls t) t h)

theorem amplitude_limit (gs : Layer L) (y : Config (Site L)) :
    Tendsto (fun r => approxRun r gs y) atTop
      (𝓝 (applyGateList gs (ketZero (Site L)) y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz := scale_zero.mul_const (8^gs.length)
  rw [zero_mul] at hz
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hz
  rw [norm_sub_rev]
  exact (amplitude_bounds r gs y).2.2

theorem joint_limit (gs : Layer L) :
    Tendsto (fun r => joint (bornProb (approxRun r gs)) A i x s)
      atTop (𝓝 (joint (bornProb (applyGateList gs (ketZero (Site L)))) A i x s)) := by
  unfold joint bornProb
  exact tendsto_finset_sum _ fun y _ => (amplitude_limit gs (configBoolEquiv _ y)).norm.pow 2

theorem paths_joint (hm : ∀ t, Matching (layout ls t)) :
    ∑ h, pathValue ls actual A i x s h =
      (joint (bornProb (applyGateList (List.ofFn ls).flatten (ketZero (Site L)))) A i x s : ℂ) := by
  have hp := tendsto_finset_sum univ fun h _ => path_limit ls A i x s h
  have hc := (joint_limit A i x s (List.ofFn ls).flatten).ofReal
  exact tendsto_nhds_unique hp (hc.congr' (Eventually.of_forall fun r =>
    (rounded_sum ls A i x s r hm).symm))

theorem matrix_joint (w : ℕ) (hm : ∀ t, Matching (layout ls t))
    (hn : ∀ t, ∀ g ∈ layout ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ layout ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (transfer (dim w d i) L (matrix ls actual A w i x s)).1 =
      (joint (bornProb (applyGateList (List.ofFn ls).flatten (ketZero (Site L)))) A i x s : ℂ) :=
  (matrix_sum ls actual A w i x s hm hn hs).trans (paths_joint ls A i x s hm)

theorem matrix_limit (w : ℕ) (hm : ∀ t, Matching (layout ls t))
    (hn : ∀ t, ∀ g ∈ layout ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ layout ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    Tendsto (fun r => (transfer (dim w d i) L (matrix ls (rounded r) A w i x s)).1)
      atTop (𝓝 (transfer (dim w d i) L (matrix ls actual A w i x s)).1) := by
  simp_rw [matrix_sum ls _ A w i x s hm hn hs]
  exact tendsto_finset_sum _ fun h _ => path_limit ls A i x s h

end
end Paper.TensorChain.Exact
