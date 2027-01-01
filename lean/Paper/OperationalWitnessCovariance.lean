import Paper.OperationalWitnessPath
import Paper.CycleCircuitHoleDefs

/-!
# Strictly positive Haar mean for observed paths

One nonzero determinant for the all-zero record gives a continuous
nonnegative lower bound on the Born-weighted absolute covariance.
Consequently the path construction yields a positive average for every
fixed output basis, without assigning mass to a singleton circuit.
-/

set_option autoImplicit false

namespace Paper.OperationalWitness.Path
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.Sampler
open Paper.HaarMeasure Paper.CycleCircuit Paper.CycleCircuit.Reveal
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]
variable {F : Finset V} {i j : V}

private theorem pair_det {ψ : State V}
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F)
    (hp : EvenOn (insert i (insert j F)) ψ)
    (h0 : ψ 0 ≠ 0) (ht : ψ (toggle (i,j)) ≠ 0) :
    0 < determinant (record (bornProb ψ) F i j (fun _ => false)) := by
  let J := record (bornProb ψ) F i j (fun _ => false)
  have hpad : pad F (fun _ => false) = (fun _ => false) := by
    funext v
    simp [pad]
  have h₀ : 0 < J false false := by
    unfold J record joint
    refine sum_pos' (fun _ _ => bornProb_nonneg _ _) ⟨fun _ => false,?_,?_⟩
    · simp [hpad,agreeOn]
    · exact pow_pos (norm_pos_iff.mpr h0) _
  have h₁ : 0 < J true true := by
    let y : V → Bool := fun v => decide (v = i ∨ v = j)
    have hy : configBoolEquiv V y = toggle (i,j) := by
      funext v
      by_cases hv : v = i
      · subst v; simp [configBoolEquiv,boolToQubit,toggle,y,hij]
      by_cases hw : v = j
      · subst v; simp [configBoolEquiv,boolToQubit,toggle,y,hij.symm]
      simp [configBoolEquiv,boolToQubit,toggle,y,hv,hw]
    unfold J record joint
    refine sum_pos' (fun _ _ => bornProb_nonneg _ _) ⟨y,?_,?_⟩
    · rw [hpad]
      refine mem_filter.mpr ⟨mem_univ _,?_,by simp [y],by simp [y]⟩
      intro v hv
      have hv₁ : v ≠ i := fun he => hi (he ▸ hv)
      have hv₂ : v ≠ j := fun he => hj (he ▸ hv)
      simp [y,hv₁,hv₂]
    · rw [bornProb,hy]
      exact pow_pos (norm_pos_iff.mpr ht) _
  have h₂ : J false true = 0 := by
    unfold J record joint
    apply sum_eq_zero
    intro y hy
    obtain ⟨hF,h₁,h₂⟩ := (mem_filter.mp hy).2
    rw [hpad] at hF
    have hf : ∑ v ∈ F, configBoolEquiv V y v = 0 :=
      sum_eq_zero (fun v hv => by simp [configBoolEquiv,boolToQubit,hF v hv])
    have hz : ψ (configBoolEquiv V y) = 0 := by
      by_contra hn
      have hsum := hp _ hn
      rw [sum_insert (by simp [hij,hi]),sum_insert hj,hf] at hsum
      simp [configBoolEquiv,boolToQubit,h₁,h₂] at hsum
    simp [bornProb,hz]
  change 0 < J false false * J true true - J false true * J true false
  rw [h₂,zero_mul,sub_zero]
  exact mul_pos h₀ h₁

private theorem record_le {p : (V → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (F : Finset V) (i j : V) (z : ↥F → Bool) :
    4 * |determinant (record p F i j z)| ≤ averageCov p F i j := by
  have hpos (u : ↥F → Bool) : 0 ≤ total (record p F i j u) := by
    rw [record,total_joint]
    exact marginalOn_nonneg hp _ _
  rw [averageCov_det hp]
  refine le_trans ?_ (single_le_sum (f := fun u =>
    4 * |determinant (record p F i j u)| / total (record p F i j u))
    (fun u _ => div_nonneg (by positivity) (hpos u)) (mem_univ z))
  rcases (hpos z).eq_or_lt with hz|hz
  · let J := record p F i j z
    have hh (a b : Bool) : 0 ≤ J a b := joint_nonneg hp _ _ _ _ _ _
    have h : 4 * |determinant J| ≤ (total J)^2 :=
      det_le (hh _ _) (hh _ _) (hh _ _) (hh _ _)
    change 4 * |determinant J| ≤ _ / total J
    exact h.trans (by rw [show total J = 0 from hz.symm,div_zero]; norm_num)
  · have hu : total (record p F i j z) ≤ 1 := by
      rw [record,total_joint,marginalOn,← hn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp x)
    exact (le_div_iff₀ hz).mpr (mul_le_of_le_one_right (by positivity) hu)

variable {σ : ℕ → Fin 4} {L d : ℕ}

private theorem physical_pos (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    {F : Finset (Site L)} {i j : Site L} (hj : j ∉ F) (W : Site L → Gate Qubit)
    (U : Gates σ L d)
    (hu : 0 < determinant (record (born σ L d U) F i j (fun _ => false))) :
    0 < specialCov σ L d W F i j := by
  haveI : (circuitHaar (Index σ L d)).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : Index σ L d => haarU4)
  let z := fun _ : ↥F => false
  let J := fun u => record (born σ L d u) F i j z
  let f := fun u => 4 * |determinant (J u)|
  have hc (a b : Bool) : Continuous (fun u => J u a b) :=
    continuous_finset_sum _ (fun x _ => born_continuous σ L d x)
  have hf : Continuous f := continuous_const.mul
    (((hc false false).mul (hc true true)).sub ((hc false true).mul (hc true false))).abs
  have hi : Integrable f (circuitHaar (Index σ L d)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU : f U ≠ 0 := mul_ne_zero (by norm_num) (abs_ne_zero.mpr hu.ne')
  have hpos := integral_pos_of_integrable_nonneg_nonzero hf hi
    (fun u => mul_nonneg (by norm_num) (abs_nonneg _)) hU
  have hdis : Disjoint F {j} := disjoint_singleton_right.mpr hj
  rw [(specialCov_transfer hσ hL hd W hj i).2,meanResidual_eq hdis]
  refine hpos.trans_le (integral_mono hi (integrable_spin hdis i) ?_)
  intro u
  have hm := record_le (born_nonneg σ L d u) (born_sum σ L d u) F i j z
  rw [averageCov_eq_spin (born_nonneg σ L d u),
    show insert j F = F ∪ {j} by ext; simp [or_comm]] at hm
  exact hm

/-- A measured path in the prescribed physical schedule gives positive
mean absolute conditional covariance, even when the two endpoints have
disjoint backward light cones. -/
theorem positive_path (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (F : Finset (Site L)) (f : ℕ → Site L) (n : ℕ) (hij : f 0 ≠ f n)
    (hi : f 0 ∉ F) (hj : f n ∉ F)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hF : ∀ i, i ≤ n → f i ∈ insert (f 0) (insert (f n) F))
    (he : ∀ i, i < n → (f i,f (i+1)) ∈ edges σ L d)
    (W : Site L → Gate Qubit) : 0 < specialCov σ L d W F (f 0) (f n) := by
  obtain ⟨U,hp,h₀,ht⟩ := connected _ (edges σ L d) f n hinj hF fun i hi' =>
    ⟨he i hi',(edges_proper (he i hi')).1⟩
  exact physical_pos hσ hL hd hj W U (pair_det hij hi hj hp h₀ ht)

end
end Paper.OperationalWitness.Path
