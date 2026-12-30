import Paper.GroupCostSharp

/-!
# Estimates in the S1 outline

The same grouped lattice and constants suffice throughout the table,
from the conditional covariance estimate through the mask and sliding
bounds. The last theorem constructs the inputs uniformly in the cyclic
order and phase for every depth from 550 onward.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset Real BandAudit
open FinalLayer hiding rate envelope
open Paper.Circuit Paper.CycleCircuit Paper.BandClosure Paper.GroupOrder Paper.GroupAssembly
open Paper.GroupCost Paper.GroupChain Paper.BlockIteration
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {L d w N D j u v : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D} {γ β W : ℝ}

private theorem envelope_anti (P : Parameters) (W : ℝ) (j : ℕ) {u v : ℕ} (hu : u ≤ v) :
    envelope P W j v ≤ envelope P W j u := by
  have hξ := P.gap.trans P.strict
  induction j generalizing u v with
  | zero =>
    simp only [envelope]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (pow_le_pow_of_le_one P.discount (P.discount_le.trans hξ.le) hu) _) P.leaf_nn
  | succ j ih =>
    rw [envelope,envelope]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih hu) (sub_nonneg.mpr P.mix_le))
      (mul_le_mul_of_nonneg_left (ih (Nat.succ_le_succ hu))
        (div_nonneg P.mix.le ((exp_pos _).trans_le (P.window.trans P.gap.le)).le))

theorem cap_shift (P : Parameters) (hW : W ≤ P.ξ ^ w)
    (hu : u ≤ v) (hw : j+u ≤ w) :
    envelope P W j v ≤ 2*P.B * alpha P ^ j * P.ξ ^ u :=
  (envelope_anti P W j hu).trans
    (iterate_tree (envelope_tree P W j u) P.leaf_nn P.discount P.discount_le
      (P.gap.trans P.strict).le P.mix.le P.mix_le
      ((exp_pos _).trans_le (P.window.trans P.gap.le)) hW hw)

/-- Count any s of the available unread rows and columns, leaving
room for j single-site deletions in the complete past rows. -/
def UniformLoss (σ : ℕ → Fin 4) (G : Partition L N D) (P : Parameters)
    (d w : ℕ) (i : Site L) : Prop :=
  let f := N - ((blockOf G i).1 + 1)
  let t := N - ((blockOf G i).2 + 1)
  ∀ (T : Finset (Site L)) (j s : ℕ) (label : Fin j → Point),
    j+s ≤ w → s ≤ f+t → (∀ a, label a ∈ grid N) →
    (∀ a, (label a).1 ∈ pastRows G w (blockOf G i).1) →
    (∀ a b, a ≠ b → (label a).1 ≠ (label b).1) →
    symBlockErr σ L d (blockWindow T G w i) (oldRegion G w (blockOf G i).1)
      i (fun a => blockSites G (label a)) j 0 ≤ 2*P.B * alpha P ^ j * P.ξ ^ s

theorem uniform_loss (P : Parameters) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hleaf : Deleted σ G d P.B P.lam P.v) (i : Site L) : UniformLoss σ G P d w i := by
  intro T j s label hjs hs hgrid hpast hrows
  apply (iteration_of_deleted P hσ hd hu hw hbig hwin hleaf T i label hgrid hpast hrows).trans
  exact cap_shift P (window_budget w hwin P.window) (le_min (by omega) hs) hjs

theorem averaged_loss (P : Parameters) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hu : ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hleaf : Deleted σ G d P.B P.lam P.v) (i : Site L) :
    let f := N - ((blockOf G i).1 + 1)
    let t := N - ((blockOf G i).2 + 1)
    let b := pastCount G w f
    let p := 1-(1-γ)^N
    let a := alpha P
    blockCost σ G d w γ i ≤ 2*P.B * (a^w + a^(f+t) * (1-p+p*a)^b) := by
  intro f t b p a
  obtain ⟨x,hx,ht⟩ := block_error_trials P hσ hd h0 h1 hu i hw hbig hwin hleaf
  obtain ⟨hp,hp'⟩ := success_bounds h0 h1 N
  apply (hx.trans (one_target x ht P.leaf_nn P.discount P.discount_le
    ((exp_pos _).trans_le P.window) P.mix P.mix_le P.gap P.strict
    (window_budget w hwin P.window) hp hp')).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) P.leaf_nn)
  rw [show 1-p+p*a = 1-(1-a)*p by ring]
  exact capped hp hp' (alpha_bounds P).1.le b f t w

theorem sliding (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β) {lam : ℝ}
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hlam : lam ≤ rate D) (hwin : sites L * exp (-lam/2*w) ≤ 1) (i : Site L) :
    cost σ G d w γ i ≤ (144 * exp 1 * (exp 1 + 1)) * exp (-lam/2*w) := by
  apply (hp.cost_le hb hw hbig hg hg' hlam hwin i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert window_budget w hwin (le_rfl : exp (-lam/2) ≤ _) using 1
  rw [← exp_nat_mul,mul_comm]

open Paper.ShellTransfer in
/-- S1 table with explicit physical costs, the shell exponent β, and
the same grouped lattice for all targets in both orders. -/
theorem outline (hd : 550 ≤ d) :
    ∃ (D : ℕ) (P : Parameters), P.D = D ∧ 0 < alpha P ∧ alpha P < 1 ∧
      (let β := beta (DepthProof.scale d)
       1 ≤ β ∧ P.v = exp (-β/3) ∧ P.lam = rate D ∧ P.B = bound D ∧
       ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L, 12*D ≤ L →
       ∃ G : Partition L (groups L d) D,
         SharpPairEstimate σ G d β ∧
         Deleted σ G d P.B P.lam P.v ∧
         ∀ (w : ℕ) (γ : ℝ), 4*w ≤ L → 0 ≤ γ → γ ≤ 1 →
           sites L * exp (-P.lam/2*w) ≤ 1 →
           ∀ i : Site L,
           let f := groups L d - ((blockOf G i).1+1)
           let t := groups L d - ((blockOf G i).2+1)
           let p := 1-(1-γ)^groups L d
           let b := pastCount G w f
           let a := alpha P
           UniformLoss σ G P d w i ∧
           blockCost σ G d w γ i ≤ 2*P.B * (a^w + a^(f+t) * (1-p+p*a)^b) ∧
           cost σ G d w γ i ≤ P.A * exp (-P.lam/2*w)) := by
  let L₀ := 3*cells d*(ell d+1)*(ell d+1)
  let D := max (max 1 (groupSide d)) L₀
  let β := beta (DepthProof.scale d)
  have hβ : 1 ≤ β := (by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (DepthProof.scale_ge hd))
  have hD : 1 ≤ D := by unfold D; omega
  have hG : groupSide d ≤ D := by unfold D; omega
  obtain ⟨P,hside,hA,hB,hl,hv,hu⟩ := parameters hD
    (by positivity : 0 ≤ 144 * exp 1 * (exp 1 + 1)) (bound_nonneg D)
    (rate_pos hD) (sharpDiscount_pos β).le (sharpDiscount_lt_one (zero_lt_one.trans_le hβ))
  refine ⟨D,P,hside,(alpha_bounds P).1,(alpha_bounds P).2,hβ,hv,hl,hB,?_⟩
  intro σ hσ L hbig
  have hL : L₀ ≤ L := (le_max_right _ _).trans (show D ≤ L by omega)
  obtain ⟨T,_,ht⟩ := sharp_pairs_exist hσ hd hL
  let G := GroupAssembly.widen (asPartition hd T) hG
  have hp : SharpPairEstimate σ G d β := ht
  have hleaf : Deleted σ G d P.B P.lam P.v := by
    rw [hB,hv]
    exact hp.deleted_of_rate hβ hl.le
  refine ⟨G,hp,hleaf,?_⟩
  intro w γ hw hg hg' hwin i
  refine ⟨uniform_loss P hσ (by omega) hu hw hbig hwin hleaf i,
    averaged_loss P hσ (by omega) hg hg' hu hw hbig hwin hleaf i,?_⟩
  rw [hA]
  exact sliding hp hβ hw hbig hg hg' hl.le hwin i

end
end Paper.ReviewOracle
