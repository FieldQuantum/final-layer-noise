import Paper.GroupCostSharpAssembly

/-! # S11 grouped costs at the physical shell exponent

The same non-splitting tiling is used in the two reveal orders. The
coefficient on the loss tree is exp(−β/3), with β determined directly
by the square-root shell activity. -/
set_option autoImplicit false
namespace Paper.GroupCost
open Finset Real MeasureTheory
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.ShellTransfer Paper.GroupAssembly Paper.SpecialUnitary Paper.Sampler
open Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w : ℕ}

/-- Both physical costs, with the common tiling and the complete geometric
series displayed before summing over target sites. -/
theorem sharp_physical_costs (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (P : Tiling L d) (hfinal : NoSplit P (σ (d-1))) (hw : 4*w ≤ L)
    (hbig : 12 * groupSide d ≤ L) (T C : Finset (Site L)) (i : Site L) (A B : Labels)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    let G := asPartition hd P
    let m := (outsideRows G w (blockOf G i).1).card
    let β := |log (√(2 * exp (-50 * DepthProof.scale d)))|/12
    let ν := β/3
    let D : ℝ := groupSide d
    let s := (↑(A.card+B.card):ℝ)
    let Y := blockWindow T G w i
    let R := exp (-ν * s) * (sites L * exp (-ν * m) + D^2 * ∑' q : ℕ, exp (-ν * q))
    C ⊆ oldRegion G w (blockOf G i).1 →
    Holes G (insert i (Y ∪ C)) A Prod.fst →
    Holes G (insert i (Y ∪ C)) B Prod.snd →
    meanResidual σ L d Y C i ≤ sites L * distance (groups L d) (groupSide d) w +
      144 * exp 1 * R ∧
    R ≤ (72 * D^2 + D^2/(1-exp (-ν))) * exp (-ν * s) ∧
    cost σ G d w γ i ≤ sites L * (144 * exp 1 * ((groups L d:ℝ)^2 *
      exp (-((w:ℝ)/D - 1)) + exp (-β * m))) := by
  intro G m β ν D s Y R hC hA hB
  have he : beta (DepthProof.scale d) = β := by
    rw [beta_eq (DepthProof.scale_ge hd),weight_eq]
  have hβ : 1 ≤ β := he ▸ (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  have hp : SharpPairEstimate σ G d β := he ▸ sharp_cyclic hσ hd hN P hfinal
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have hν : -ν = -β/3 := (neg_div 3 β).symm
  refine ⟨?_,?_,hp.cost_exact w hγ hγ' i⟩
  · unfold R
    rw [hν]
    exact hp.sum_reveals_series (zero_lt_one.trans_le hβ) (not_mem_blockWindow G T w i)
      (blockWindow_strip G T w i) hC hA hB
  · unfold R
    rw [hν]
    exact unread_contribution G hβ hk hw hbig A.card B.card

/-- The grouped estimate at the exact exponent gives one pair of rate
constants for the retained sampler and every fixed final channel. -/
theorem sharp_retained (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ), 1 ≤ L → w ≤ L/4 →
        let μ := productHaar (Index σ L d)
        let n : ℝ := ↑(L*L)
        (∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
          let f := fun A => retainedTV σ L d w γ (embed A)
          Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ)))) ∧
        (∀ N : QubitChannel,
          let g := fun A => tv (noisyBorn N (state σ L d (embed A)))
            (channelLaw w N (state σ L d (embed A)))
          Integrable g μ ∧ (∫ A, g A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*gammaEff N)))) := by
  obtain ⟨C,c,hC,hc,h⟩ := sharp_uniform_scale hd
  exact ⟨C,c,hC,hc,fun hσ L w hL hw =>
    ⟨fun γ hg hg' => (h hσ).retained_ideal L w γ hL hw hg hg',
      fun N => (h hσ).channel hσ (by omega) hL hw N⟩⟩

end
end Paper.GroupCost
