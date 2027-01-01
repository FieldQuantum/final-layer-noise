import Paper.ArticleObservables
import Paper.BlochRateBasis
import Paper.InverseAccuracy

/-! # Local readout and fixed nonunital channels across all product bases -/
set_option autoImplicit false
namespace Paper.Article
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Raw Sufficient)
open Paper.CycleColumns (PolynomialIn)
variable {σ : ℕ → Fin 4} {L d K m A B : ℕ} {γ ε Z : ℝ}
noncomputable section

open Paper.EffectSampler (common Supplied law program budget Effects Meets)
open Paper.BasisTrace (rotated)

variable {a : Effects L} {z : Ensemble σ L d → Raw σ L d} {M : Site L → QubitChannel}

theorem homogeneous [Nonempty (Site L)] (N : QubitChannel) :
    common (fun _ : Site L => N) = gammaEff N :=
  minimum_rate fun _ => rfl

theorem readout_instance [Nonempty (Site L)] {z : Ensemble σ L d → Raw σ L d}
    (p : EffectSampler.Simulation σ d K Z) (N : QubitChannel) (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 1 ≤ ε*m) (hr : Sufficient Z (L*L) (gammaEff N) ε)
    (hz : Measurable z) (hs : ∀ S, Supplied (embed S) (fun _ => N) A m (z S) a) :
    (∀ S s, (program A K m (z S) a s).2 ≤ budget d K A (L*L) m) ∧
    Integrable (fun S => tv (noisyBorn N (state σ L d (embed S))) (law A K m (z S) a)) (productHaar (Index σ L d)) ∧
    (∫ S, tv (noisyBorn N (state σ L d (embed S))) (law A K m (z S) a) ∂productHaar (Index σ L d)) ≤ ε :=
  p.expected hL he he' hm (by rw [homogeneous]; exact hr) hz hs

def uniformRate (N : QubitChannel) : ℝ := 1 - Real.sqrt (1 - normSq3 (blochShift N))

theorem uniformRate_le [Nonempty (Site L)] (N : QubitChannel)
    (hn : applyChannel N 1 ≠ 1) (V : Site L → Gate Qubit) :
    uniformRate N ≤ common (rotated (fun _ => N) V) := by
  have h := (BlochRate.nonunital_all_bases N hn).2
  refine le_inf' _ _ (fun i _ => h.trans (ciInf_le ?_ (V i)))
  exact ⟨0,by rintro y ⟨x,rfl⟩; exact (Heterogeneous.channel_bounds _).1.1⟩

theorem sufficient_eventually {b r : ℝ} (hZ : 0 < Z) (hr : 0 < r) (hb : 0 < b) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n := (↑(L*L):ℝ)
      let δ := n ^ (-b)
      2 ≤ L ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ γ, r ≤ γ → Sufficient Z (L*L) γ δ := by
  obtain ⟨L₀,H⟩ := InverseAccuracy.feasible_inverse_windows hZ hr hb
  refine ⟨L₀,?_⟩
  intro L hL n δ
  obtain ⟨h2,he,hle,_,_,hs⟩ := H L hL
  have hn : 0 < n := by unfold n; positivity
  refine ⟨h2,he,hle,fun γ hg => Or.inr ?_⟩
  rw [div_le_iff₀ hn,mul_comm γ]
  refine le_trans (b := Z * log (n / (δ / 2))) ?_
    (hs.trans (mul_le_mul_of_nonneg_left hg hn.le))
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (div_le_div_of_nonneg_left hn.le (by positivity) (by linarith))) hZ.le

/-- A fixed nonunital channel supports every fixed inverse power,
uniformly over product bases that can change with the grid size. -/
theorem nonunital (hd : 550 ≤ d) (N : QubitChannel)
    (hn : applyChannel N 1 ≠ 1) {b : ℝ} (hb : 0 < b) :
    ∃ (K : ℕ) (Z : ℝ) (L₀ : ℕ), 0 < K ∧ 0 < Z ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      EffectSampler.Simulation σ d K Z ∧
      ∀ L ≥ L₀, ∀ (V : Site L → Gate Qubit) (A : ℕ) (a : Effects L),
        let δ := (↑(L*L):ℝ)^(-b)
        let m := ⌈1/δ⌉₊
        Meets σ L d K A m (fun _ => N) a δ ∧
        Meets σ L d K A m (rotated (fun _ => N) V) a δ := by
  obtain ⟨K,Z,hk,hZ,H⟩ := sampling hd
  have hp : 0 < uniformRate N := (BlochRate.nonunital_all_bases N hn).1
  obtain ⟨L₀,h₀⟩ := sufficient_eventually hZ (lt_min hp (nonunital_gammaEff_pos N hn)) hb
  refine ⟨K,Z,L₀,hk,hZ,?_⟩
  intro σ hσ
  have p := (H hσ).2
  refine ⟨p,?_⟩
  intro L hL V A a δ m
  obtain ⟨h2,he,he',hr⟩ := h₀ L hL
  have h1 : 1 ≤ L := by omega
  letI : Nonempty (Site L) := ⟨(⟨0,h1⟩,⟨0,h1⟩)⟩
  have hm : 1 ≤ δ*m := (CyclePrecision.inverse_parameter he he').1
  exact ⟨p.accurate h1 he he' hm (hr _ (by rw [homogeneous]; exact min_le_right _ _)) a,
    p.accurate h1 he he' hm (hr _ ((min_le_left _ _).trans (uniformRate_le N hn V))) a⟩

end
end Paper.Article
