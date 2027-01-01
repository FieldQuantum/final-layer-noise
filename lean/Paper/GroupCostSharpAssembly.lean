import Paper.GroupCostSharpBound
import Paper.GroupCostSharpSliding
import Paper.ShellTransferPhysical

/-! # Physical grouped comparison at the full shell rate

The width bound can be enlarged to cover the finite initial set of
lattice sizes without changing any cuts. The loss tree uses the exact
constant exp(−β/3) from the unread-group estimate. -/
set_option autoImplicit false
namespace Paper.GroupCost
open Real MeasureTheory
open Paper.Circuit Paper.GroupOrder Paper.CycleCircuit Paper.BandClosure
open Paper.GroupAssembly Paper.ShellTransfer
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {d : ℕ}

theorem sharp_parameters (hd : 550 ≤ d) :
    ∃ P : Parameters,
      P.v = exp (-|log (√(2*exp (-50*DepthProof.scale d)))|/36) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Physical σ P d := by
  let D₀ := 3*cells d*(ell d+1)*(ell d+1)
  let D := max (max 1 (groupSide d)) D₀
  let β := beta (DepthProof.scale d)
  have hβ : 1 ≤ β := (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  have hD : 1 ≤ D := by unfold D; omega
  have hwidth : groupSide d ≤ D := by unfold D; omega
  obtain ⟨P,hside,hA,hB,hl,hv,hu⟩ := parameters hD
    (by positivity : 0 ≤ 144 * exp 1 * (exp 1 + 1)) (bound_nonneg D)
    (rate_pos hD) (sharpDiscount_pos β).le (sharpDiscount_lt_one (zero_lt_one.trans_le hβ))
  refine ⟨P,?_,?_⟩
  · rw [hv,sharpDiscount]
    unfold β
    rw [beta_eq (DepthProof.scale_ge hd),weight_eq]
    congr 1
    ring
  intro σ hσ L w γ _ hw hg hg' hbig hwin
  rw [hside] at hbig
  have hb : 12*D ≤ L := by exact_mod_cast hbig
  have hL : D₀ ≤ L := (le_max_right _ _).trans (show D ≤ L by omega)
  obtain ⟨T,_,ht⟩ := sharp_pairs_exist hσ hd hL
  let G := GroupAssembly.widen (asPartition hd T) hwidth
  have hp : SharpPairEstimate σ G d β := ht
  have hleaf : Deleted σ G d P.B P.lam P.v := by
    rw [hB,hv]
    exact hp.deleted_of_rate hβ hl.le
  refine assemble G hside hb _ _ _ (GroupChain.decomposition σ G d w hg hg') ?_
    (fun i => block_error_trials P hσ (by omega) hg hg' hu i hw hb hwin hleaf)
  intro i
  rw [hA]
  exact hp.cost_le hβ hw hb hg hg' hl.le hwin i

/-- One pair of constants for every cyclic ordering and every phase. -/
theorem sharp_uniform_scale (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c := by
  obtain ⟨P,_,hp⟩ := sharp_parameters hd
  obtain ⟨C,c,hC,hc,H⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ
  refine ⟨hC,hc,?_⟩
  intro L w γ hL hw hγ hγ'
  have hw' : 4*w ≤ L := by omega
  simpa only [sites,sq] using H L w γ (retainedError σ L d w γ)
    ⟨hL,hw',hγ,hγ',unit_bound σ L d w hγ hγ',hp hσ L w γ hL hw' hγ hγ'⟩

end
end Paper.GroupCost
