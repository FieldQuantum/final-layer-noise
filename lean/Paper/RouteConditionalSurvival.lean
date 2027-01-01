import Paper.RouteConditionalDecay
import Paper.BandFlags

/-!
# Prescribing a target before drawing the erasures

For a fixed target we can also condition on its survival. The two mask
experiments have survival probability 1 − k/n. The k-element subsets
avoiding the target are sampled uniformly in the first experiment.
-/

set_option autoImplicit false
namespace Paper.RouteConditional
open Finset Real Filter Topology MeasureTheory FinalLayer Paper.Circuit
open Paper.DepthGeometry (Cyclic)
open Paper.SquareFar (logWindow)
open Paper.FixedCount (uniformMean)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w k : ℕ} {a γ : ℝ}

theorem lost_target {i : Site L} {S : Finset (Site L)} (hi : i ∈ S) :
    circuitMean σ d w (fun _ => {i}) S = 0 := by
  simp [circuitMean,single_target,Empirical.bitError,hi]

/-- Uniform conditioning on retaining i gives all k-subsets of the
other sites. The size hypothesis ensures a nonzero denominator. -/
theorem uniform_survival (σ : ℕ → Fin 4) (d w : ℕ) (i : Site L) (hk : k < L*L) :
    let f := circuitMean σ d w (fun _ => {i})
    let M := (univ.erase i).powersetCard k
    0 < M.card ∧
      (∑ S ∈ M, f S) / M.card = uniformMean k f / (1 - (k:ℝ)/↑(L*L)) := by
  intro f M
  have hn : Fintype.card (Site L) = L*L := by simp [Site]
  have hc : M.card = (L*L-1).choose k := by
    rw [show M = (univ.erase i).powersetCard k by rfl,card_powersetCard,
      card_erase_of_mem (mem_univ i),card_univ,hn]
  have hs : (∑ S ∈ M, f S) = ∑ S ∈ univ.powersetCard k, f S := by
    refine sum_subset (fun S h => mem_powersetCard.mpr ⟨subset_univ S,
      (mem_powersetCard.mp h).2⟩) ?_
    intro S h h'
    have hi : i ∈ S := by
      by_contra he
      apply h'
      refine mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr ⟨?_,mem_univ _⟩,
        (mem_powersetCard.mp h).2⟩
      exact fun e => he (e ▸ hj)
    exact lost_target hi
  refine ⟨hc.symm ▸ Nat.choose_pos (by omega : k ≤ L*L-1),?_⟩
  rw [hs,uniformMean,hn,div_div]
  apply congrArg ((∑ S ∈ univ.powersetCard k, f S) / ·)
  have hn0 : (↑(L*L):ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < L*L)).ne'
  apply mul_right_cancel₀ hn0
  rw [hc,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hn0,← Nat.cast_sub hk.le]
  have he := Nat.choose_mul_succ_eq (L*L-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ L*L)] at he
  exact_mod_cast he

/-- At rate γ the survival mass is exactly 1 − γ. Restricting the
numerator to the survival event leaves it unchanged. -/
theorem independent_survival (σ : ℕ → Fin 4) (d w : ℕ) (i : Site L) (γ : ℝ) :
    let f := circuitMean σ d w (fun _ => {i})
    let M := univ.filter (fun S : Finset (Site L) => i ∉ S)
    (∑ S ∈ M, maskWeight γ S) = 1 - γ ∧
      (∑ S ∈ M, maskWeight γ S * f S) = ∑ S, maskWeight γ S * f S := by
  intro f M
  constructor
  · rw [show M = univ.filter (fun S : Finset (Site L) => i ∉ S) by rfl, sum_filter]
    simpa [BandFlags.flags,funext_iff] using
      BandFlags.maskWeight_flags γ (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ => false)
  refine sum_subset (subset_univ _) fun S h h' => ?_
  have hi : i ∈ S := by_contra fun hn => h' (mem_filter.mpr ⟨h,hn⟩)
  rw [show f S = 0 from lost_target hi,mul_zero]

/-- Uniformly over each prescribed site, conditional on its retention,
both averages are small. All normalizing masses are strictly positive. -/
theorem sparse_survival (hd : 550 ≤ d) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun L : ℕ => (logWindow A L : ℝ) / ↑(L*L)) atTop (𝓝 0) ∧
      ∀ᶠ L : ℕ in atTop,
        let n := (↑(L*L):ℝ)
        let k := logWindow A L
        let γ := (k:ℝ)/n
        0 < k ∧ k ≤ L/4 ∧ 0 < γ ∧ γ ≤ 1/2 ∧
        ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ i : Site L,
          let f := circuitMean σ d k (fun _ => {i})
          let M := (univ.erase i).powersetCard k
          let E := univ.filter (fun S : Finset (Site L) => i ∉ S)
          0 < M.card ∧ 0 < ∑ S ∈ E, maskWeight γ S ∧
          (∑ S ∈ M, f S) / M.card ≤ 2*n^(-a) ∧
          (∑ S ∈ E, maskWeight γ S * f S) / (∑ S ∈ E, maskWeight γ S) ≤ 2*n^(-a) := by
  obtain ⟨A,hA,ht,H⟩ := sparse_losses hd ha
  refine ⟨A,hA,ht,?_⟩
  filter_upwards [H, ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with L hL hγ
  intro n k γ
  obtain ⟨hk,hw,hkn,hg,_,hb⟩ := hL
  change γ ≤ 1/2 at hγ
  refine ⟨hk,hw,hg,hγ,?_⟩
  intro σ hσ i f M E
  obtain ⟨hM,h₁⟩ := uniform_survival σ d k i hkn
  obtain ⟨hE,h₂⟩ := independent_survival σ d k i γ
  obtain ⟨h₃,h₄⟩ := hb hσ (fun _ => {i})
  have hs : 0 < 1 - γ := by linarith
  have he (x : ℝ) (hx : x ≤ n^(-a)) : x / (1-γ) ≤ 2*n^(-a) := by
    apply (div_le_iff₀ hs).mpr
    have hn : 0 ≤ n^(-a) := rpow_nonneg (Nat.cast_nonneg _) _
    linarith [mul_le_mul_of_nonneg_left hγ hn]
  refine ⟨hM,hE.symm ▸ hs,h₁.le.trans (he _ h₃),?_⟩
  rw [h₂,hE]
  exact he _ h₄

end
end Paper.RouteConditional
