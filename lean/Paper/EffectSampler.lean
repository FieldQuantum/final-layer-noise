import Paper.EffectHybrid
import Paper.EffectRaw
import Paper.LabelWordsOracle
import Paper.LabelCountsBounds
import Paper.CyclePrecisionTV

/-!
# One integer sampler for nonidentical final channels

The eigenbasis correction, five-label kernel and retained sweep refer to
the same discrete data and the same measurement law. No lower bound on
an eigenvalue gap or on the probability of a retained history is required.
-/
set_option autoImplicit false
namespace Paper.EffectSampler
open Real Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.Heterogeneous
open Paper.EffectPrecision Paper.CycleCircuit
open Paper.ReadoutSeeds (Seed Table)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (Label)
open Paper.OracleInput (bits gateBits rows)

variable {σ : ℕ → Fin 4} {L d b w : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates σ L d} {ls : Table L} {counts : Site L → Label → ℕ}
noncomputable section

def shift (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (H : Site L → Code) : Gates σ L d :=
  absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) (fun i => (H i).basis)

def common [Nonempty (Site L)] (M : Site L → QubitChannel) :=
  univ.inf' univ_nonempty (fun i => gammaEff (M i))

theorem common_le [Nonempty (Site L)] (M : Site L → QubitChannel) (i : Site L) :
    common M ≤ gammaEff (M i) := inf'_le _ (mem_univ i)

theorem common_bounds [Nonempty (Site L)] (M : Site L → QubitChannel) :
    common M ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i⟩ := ‹Nonempty (Site L)›
  exact ⟨le_inf' _ _ (fun j _ => (channel_bounds (M j)).1.1),
    (common_le M i).trans (channel_bounds (M i)).1.2⟩

theorem compare_law [Nonempty (Site L)]
    (hH : ∀ i, (H i).Valid (M i) b)
    (ha : CyclePrecision.Accurate U (GatePrecision.precision L d (L*L+b)) ls)
    (hc : counts = LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low)) (w : ℕ) :
    tv (push (born σ L d U)
          (productKernel (fun i => gammaEff (M i)) (fun i => fillBias (M i))))
        (LabelWords.law counts (LabelWords.runTable ls w b)) ≤
      retainedTV σ L d w (common M) U + ↑(L*L) * (2 / (2:ℝ)^b) +
        (Fintype.card (Site L):ℝ) * (122 / (2:ℝ)^b) := by
  subst counts
  have ht := LabelCounts.counts_sum b (fun i => (H i).high) (fun i => (H i).low)
    (fun i => (H i).low_le_high)
  have hg := common_bounds M
  refine (LabelWords.product_tv_le _ ht _ hg (common_le M)
    (fun i => (channel_bounds (M i)).1.2) (fun i => (channel_bounds (M i)).2) _).trans ?_
  simp_rw [LabelWords.runTable_law]
  exact add_le_add (CyclePrecision.retained_tv_average ha w hg.1 hg.2)
    (LabelCounts.counts_sum_tv M b _ _ (fun i => (H i).low_le_high)
      (fun i => (hH i).spectrum.1) (fun i => (hH i).spectrum.2))

theorem table_tv [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b)
    (ha : CyclePrecision.Accurate (shift hσ hL hd H * U)
      (GatePrecision.precision L d (L*L+b)) ls)
    (hc : counts = LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low)) (w : ℕ) :
    tv (hybridNoisyBorn M (state σ L d U))
        (LabelWords.law counts (LabelWords.runTable ls w b)) ≤
      retainedTV σ L d w (common M) (shift hσ hL hd H * U) + ↑(L*L) * (140 / (2:ℝ)^b) := by
  have h := EffectHybrid.tv_le M (fun i => (H i).basis) (fun i => (hH i).basis)
    _ (state_normalized σ L d U)
  rw [state_absorb_singles hσ hL hd] at h
  apply (tv_triangle _ _ _).trans
  apply (add_le_add h (compare_law hH ha hc w)).trans
  rw [show Fintype.card (Site L) = L*L by simp [Site]]
  ring_nf
  exact le_rfl

variable {m K : ℕ} {ε C c : ℝ}

theorem enlarge (hM : 1 ≤ ε * m) :
    1 ≤ (ε/512) * (↑(512*m:ℕ) : ℝ) := by
  push_cast
  linarith

theorem finite_budget (n : ℕ) (he : 0 < ε) (hm : 1 ≤ ε*m) :
    (n : ℝ) * (140 / (2:ℝ)^bits n (512*m)) ≤ ε/2 := by
  have hh := OracleInput.coin_budget n (by positivity : 0 < ε/512) (enlarge hm)
  rw [div_eq_mul_inv (8:ℝ)] at hh
  rw [div_eq_mul_inv (140:ℝ)]
  linarith

end
end Paper.EffectSampler
