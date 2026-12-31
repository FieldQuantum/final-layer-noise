import Paper.NewFixedConfidence
import Paper.NewBandCost

/-!
# Conditioning the implemented program directly from the spin bound

Restrictions on the entry accessor are imposed only for masks of size k.
For other masks the majorant uses exact conditional shifts and is
independent of the accessor. The bound obtained on the joint mean has
slack because supplied masks require neither generation nor rounding.
-/
set_option autoImplicit false
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
variable {σ : ℕ → Fin 4} {L d K M J T j k n : ℕ} {ε τ : ℝ}

theorem conditioned_pointwise (hL : 1 ≤ L) (hk : k ≤ L*L)
    (ht : 0 < τ) (hr : 1 ≤ τ * reciprocal L M J) (K : ℕ)
    (X : Ensemble σ L d) (o : Finset (Site L) → Service σ L d)
    (hu : ∀ S, S.card = k → (o S).Entries (embed X) T j) :
    let n := (↑(L*L):ℝ)
    let γ := (k:ℝ)/n
    let w := rows L K (reciprocal L M J)
    uniformMean k (fun S => error (o S) K M J S X) ≤
      (n+1) * (NewBand.cost σ L d w γ X + τ/4 + τ/8) := by
  intro n γ w
  let p := born σ L d (embed X)
  let f := fun S : Finset (Site L) =>
    (∑ i ∈ univ \ S, deltaSite p (univ \ S) w i)/2 + τ/4 + τ/8
  have hf (S) : 0 ≤ f S := by
    have hd (i : Site L) : 0 ≤ deltaSite p (univ \ S) w i := by
      unfold deltaSite
      split
      · exact sum_nonneg fun x _ => mul_nonneg (born_nonneg σ L d (embed X) x) (abs_nonneg _)
      · exact le_rfl
    exact add_nonneg (add_nonneg (div_nonneg (sum_nonneg fun i _ => hd i)
      (by norm_num)) (by positivity)) (by positivity)
  have h₁ : uniformMean k (fun S => error (o S) K M J S X) ≤ uniformMean k f := by
    unfold uniformMean
    refine div_le_div_of_nonneg_right (sum_le_sum fun S hs => ?_) (by positivity)
    have h := pointwise (hu S (mem_powersetCard.mp hs).2) ht hr K S
    simpa only [f,p,w,div_eq_inv_mul,mul_one] using h
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have hp : 0 ≤ γ := by unfold γ; positivity
  have hp' : γ ≤ 1 := (div_le_one hn).mpr (by unfold n; exact_mod_cast hk)
  have hnp : n*γ = k := mul_div_cancel₀ _ hn.ne'
  have hs : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  refine (h₁.trans (condition_on_count (by simp [Site]) hp hp' hk hnp hf)).trans_eq ?_
  simp only [f,NewBand.cost,p,n,mul_add,sum_add_distrib,← sum_mul,hs,one_mul]

theorem integrated (hL : 1 ≤ L) (hk : k ≤ L*L)
    (he : 0 < ε) (hm : 1 ≤ ε * ↑(M*(L*L)^J))
    (o : Finset (Site L) → Ensemble σ L d → Service σ L d)
    (ho : ∀ S, S.card = k → Service.RegularEntries (o S))
    (hu : ∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) :
    let n := (↑(L*L):ℝ)
    let τ := ε / (n+1)
    let γ := (k:ℝ)/n
    let w := rows L K (reciprocal L M J)
    let μ := productHaar (Index σ L d)
    let F := fun S X => error (o S X) K M J S X
    let G := NewBand.cost σ L d w γ
    Integrable G μ → (∫ X, G X ∂μ) ≤ τ/2 →
    (∀ S, S.card = k → Measurable (F S) ∧ Integrable (F S) μ) ∧
    uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ 7*ε/8 := by
  intro n τ γ w μ F G hi hg
  have hF (S : Finset (Site L)) (hS : S.card = k) :
      Measurable (F S) ∧ Integrable (F S) μ := by
    simp only [F,error_eq,fun X => (hu S hS X).loss_eq]
    let m := reciprocal L M J
    have hmz := (ho S hS).measurable m
    exact ⟨keptError_measurable _ K m S hmz,
      (keptError_integrable K S hmz (fun X => (hu S hS X).available m)).1⟩
  refine ⟨hF,?_⟩
  have ht : 0 < τ := by unfold τ n; positivity
  have hs (S : Finset (Site L)) (hS : S ∈ powersetCard k univ) :
      Integrable (F S) μ := (hF S (mem_powersetCard.mp hS).2).2
  have hA : Integrable (fun X => uniformMean k (fun S => F S X)) μ :=
    (integrable_finset_sum _ hs).div_const _
  have hB : Integrable (fun X => (n+1) * (G X + τ/4 + τ/8)) μ :=
    ((hi.add (integrable_const _)).add (integrable_const _)).const_mul _
  have h := integral_mono hA hB (fun X => conditioned_pointwise hL hk ht (sufficient L hm)
    K X (fun S => o S X) (fun S hS => hu S hS X))
  unfold uniformMean at h ⊢
  have hi4 : Integrable (fun X => G X + τ/4) μ := hi.add (integrable_const _)
  rw [integral_div,integral_finset_sum _ hs,integral_const_mul,
    integral_add hi4 (integrable_const _),
    integral_add hi (integrable_const _),integral_const,integral_const] at h
  have hmul : (n+1)*τ = ε := mul_div_cancel₀ ε (by unfold n; positivity)
  simp only [smul_eq_mul,measureReal_univ_eq_one,one_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hg le_rfl) le_rfl) (by unfold n; positivity)).trans_eq ?_)
  linarith only [hmul]

end Paper.NewFixed
