import Paper.DepthProofCorner

/-!
# Final sweep at the exact grouped side length

Here the short-size cutoff and the exponential rate are separate choices.
The side used in the success probability, the corner series and the
effective loss exponent is exactly the printed group side.
-/
set_option autoImplicit false
namespace Paper.DepthProof.Corner
open Real BandAudit Paper.BandClosure Paper.GroupAssembly Paper.CycleCircuit
open Paper.ShellTransfer
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary MeasureTheory
noncomputable section

variable {L w d : ℕ} {γ : ℝ}

def decay (P : Parameters) :=
  min (P.lam/2) (min (1-BandClosure.alpha P) (exponent P P.D))

def position (P : Parameters) :=
  (P.D:ℝ)^2 / (1-exp (-(1-BandClosure.alpha P)/2))^2

def cutoff (d : ℕ) := max (12*groupSide d) (3*cells d*(ell d+1)*(ell d+1))

def prefactor (P : Parameters) (d : ℕ) :=
  max 1 (max (P.A+2*P.B+2*P.B*position P) (exp (decay P * cutoff d)))

theorem decay_bounds (P : Parameters) :
    0 < decay P ∧ decay P ≤ P.lam/2 ∧ decay P ≤ 1-BandClosure.alpha P ∧
      decay P ≤ exponent P P.D :=
  ⟨lt_min (half_pos P.decay) (lt_min (sub_pos.mpr (alpha_bounds P).2)
    (exponent_pos P P.side)), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

theorem minimum_tail (P : Parameters) (hw : w ≤ L) (hg : 0 ≤ γ) :
    exp (-exponent P P.D * min (sites L*γ) L) ≤
      exp (-decay P*w) + exp (-decay P*(sites L*γ)) := by
  obtain ⟨hc,_,_,hk⟩ := decay_bounds P
  rcases le_total (sites L*γ) (L:ℝ) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hk) (by unfold sites; positivity)))
  · rw [min_eq_right h]
    refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul hk (by exact_mod_cast hw) (Nat.cast_nonneg _) (hc.le.trans hk)

theorem large (P : Parameters) (hL : 1 ≤ L) (hw : w ≤ L) (hg : 0 ≤ γ)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) :
    let a := BandClosure.alpha P
    let c := decay P
    sites L * P.A * (sites L * exp (-P.lam*w)) +
      2*P.B * (sites L * a^w + position P *
        exp (-exponent P P.D * min (sites L * γ) L)) ≤
      (P.A+2*P.B+2*P.B*position P) * tail c L w γ := by
  intro a c
  obtain ⟨_,hl,ha,_⟩ := decay_bounds P
  have ht : 0 ≤ position P := by unfold position; positivity
  have hn := sites_one hL
  have hn' := zero_le_one.trans hn
  have he : sites L * exp (-P.lam*w) ≤ exp (-c*w) := by
    calc
      _ = sites L * exp (-P.lam/2*w) * exp (-P.lam/2*w) := by
        rw [mul_assoc,← exp_add]
        congr 2
        ring
      _ ≤ 1 * exp (-P.lam/2*w) := mul_le_mul_of_nonneg_right hwin (exp_pos _).le
      _ ≤ _ := by
        rw [one_mul,exp_le_exp]
        unfold c
        linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) w)]
  have hp : a^w ≤ exp (-c*w) := by
    rw [mul_comm (-c),exp_nat_mul]
    refine pow_le_pow_left₀ (alpha_bounds P).1.le ?_ _
    unfold c
    linarith [add_one_le_exp (-decay P)]
  have hN : (L:ℝ)^2 = sites L := by rw [sites,Nat.cast_pow]
  have hB := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.leaf_nn
  apply combine hn hN.le P.row_nn hB ht
  rw [hN,mul_comm (sites L) P.A,mul_comm _ (position P)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left he (mul_nonneg P.row_nn hn'))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp hn')
      (mul_le_mul_of_nonneg_left (minimum_tail P hw hg) ht)) hB)

theorem grouped_scale (hd : 550 ≤ d) :
    ∃ P : Parameters, P.D = groupSide d ∧
      P.v = exp (-|log (√(2*exp (-50*scale d)))|/36) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d (prefactor P d) (decay P) := by
  obtain ⟨P,hD,hv,_,h⟩ := grouped_error hd
  refine ⟨P,hD,hv,?_⟩
  intro σ hσ
  let C := prefactor P d
  let c := decay P
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : max (P.A+2*P.B+2*P.B*position P) (exp (c * cutoff d)) ≤ C := le_max_right _ _
  have hc : 0 < c := (decay_bounds P).1
  refine ⟨hC,hc,?_⟩
  intro L w γ hL hw hg hg'
  have ht := CycleCircuit.unit_bound σ L d w hg hg'
  have hwL : w ≤ L := by omega
  have hn := sites_one hL
  have hn' := zero_le_one.trans hn
  have htail : sites L * exp (-c*w) ≤ tail c L w γ := le_add_of_nonneg_right (exp_pos _).le
  have ht0 := (mul_nonneg hn' (exp_pos _).le).trans htail
  change retainedError σ L d w γ ≤ C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ)))
  rw [← sq L]
  change retainedError σ L d w γ ≤ C * tail c L w γ
  rcases le_total 1 (sites L * exp (-P.lam/2*w)) with hs | hwin
  · exact (short_window (Nat.cast_nonneg w) hn' (decay_bounds P).2.1 hs ht).trans
      (htail.trans (le_mul_of_one_le_left ht0 hC))
  rcases le_total (cutoff d) L with hb | hs
  · obtain ⟨hb,hN⟩ := max_le_iff.mp hb
    rw [← hD] at hb
    refine (h hσ (enough_blocks hd hN) (by omega) hb hg hg' hwin).trans ?_
    exact (large P hL hwL hg hwin).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC') ht0)
  · have he : 1 ≤ exp (c*cutoff d) * exp (-c*w) := by
      rw [← exp_add,one_le_exp_iff,neg_mul,← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hwL.trans hs) hc.le)
    exact ht.trans (he.trans (mul_le_mul ((le_max_right _ _).trans hC')
      ((le_mul_of_one_le_left (exp_pos _).le hn).trans htail)
      (exp_pos _).le (zero_le_one.trans hC)))

/-- The explicit corner rate applies to the independent SU(4) circuit
law and the same physical retained sampler for every cyclic schedule. -/
theorem grouped_retained (hd : 550 ≤ d) :
    ∃ P : Parameters, P.D = groupSide d ∧
      P.v = exp (-|log (√(2*exp (-50*scale d)))|/36) ∧
      1 ≤ prefactor P d ∧ 0 < decay P ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
        let μ := productHaar (Index σ L d)
        let f := fun A => retainedTV σ L d w γ (embed A)
        let n : ℝ := ↑(L*L)
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤
          prefactor P d * (n * exp (-decay P*w) + exp (-decay P*(n*γ))) := by
  obtain ⟨P,hD,hv,h⟩ := grouped_scale hd
  exact ⟨P,hD,hv,le_max_left _ _,(decay_bounds P).1,fun hσ => (h hσ).retained_ideal⟩

end
end Paper.DepthProof.Corner
