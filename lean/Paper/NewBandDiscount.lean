import Paper.NewBandExpansion
import BandNoiseAudit

/-!
# Paying for the first exponential during the basic row sweep

The common compactness constant may be reduced before choosing
representatives. This leaves one half of the distance rate after
any number of comparisons up to the window width.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer
open Paper.Circuit Paper.RoutePrior Paper.HaarMeasure Paper.ReviewMaskavg
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d M m w : ℕ} {σ : ℕ → Fin 4} {r η u q lam : ℝ}
variable {B Y E : Finset (Site L)} {i : Site L}

theorem reduce_rate (hu : CompactRate M r η) (h₀ : 0 ≤ u) (h₁ : u ≤ η) :
    CompactRate M r u := by
  intro k hk hkm g hg
  have hb := (functionals hg hk).2
  have h := hu k hk hkm g hg
  have eqn (a : ℝ) :
      (1-a)*normMean haarU2 g + a/r*full haarU2 g =
      normMean haarU2 g + a*(full haarU2 g/r - normMean haarU2 g) := by ring
  rw [eqn] at h ⊢
  rcases le_total 0 (full haarU2 g/r - normMean haarU2 g) with he | he
  · exact hb.trans (le_add_of_nonneg_right (mul_nonneg h₀ he))
  · exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right h₁ he))

theorem parameters (hM : 0 < M) (hq : 0 < q) (hq' : q < 1) (hl : 0 < lam) :
    ∃ r η : ℝ, q < r ∧ r < 1 ∧ 0 < η ∧ η < 1 ∧ CompactRate M r η ∧
      η*(1/r-1) ≤ lam/2 ∧ q ≤ 1-η + η/r*q ∧ 1-η + η/r*q < 1 := by
  let v := (q+1)/2
  have hv : q < v := by unfold v; linarith
  have hv₀ := hq.trans hv
  have hv' : v < 1 := by unfold v; linarith
  obtain ⟨a,ha,ha',hu⟩ := sphere_rate hM hv₀ hv'
  let b := min a (lam/2*v)
  have hb : 0 < b := lt_min ha (by positivity)
  have hb₁ : b ≤ a := min_le_left _ _
  have hb' := hb₁.trans_lt ha'
  refine ⟨v,b,hv,hv',hb,hb',reduce_rate hu hb.le hb₁,?_,
    BandAudit.contraction hb hb'.le hq hv hv'⟩
  have h : b/v ≤ lam/2 := (div_le_iff₀ hv₀).mpr (min_le_right _ _)
  rw [show b*(1/v-1) = b/v-b by ring]
  exact (sub_le_self _ hb.le).trans h

theorem absorb (hl : 0 < lam) (hm : m ≤ w) (hη : η ≤ 1) (hη' : 0 ≤ η)
    (hr : 0 < r) (hpay : η*(1/r-1) ≤ lam/2) :
    exp (-lam*w)*(1-η+η/r)^m ≤ exp (-lam/2*w) := by
  have ha : 1-η+η/r ≤ exp (lam/2) := by
    rw [show 1-η+η/r = η*(1/r-1)+1 by ring]
    exact (add_le_add_right hpay 1).trans (add_one_le_exp _)
  have hb := pow_le_pow_left₀
    (add_nonneg (sub_nonneg.mpr hη) (div_nonneg hη' hr.le)) ha m
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add]
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (m:ℝ) ≤ w) hl.le
  exact exp_le_exp.mpr (by linarith only [h])

theorem discounted (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hu : CompactRate M r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (V : Fin m → Finset (Site L))
    (hV : ∀ j, V j ⊆ Y \ E) (hpos : ∀ j, 0 < (V j).card)
    (hM : ∀ j, (V j).card ≤ M) (hdis : ∀ j k, j ≠ k → Disjoint (V j) (V k))
    {H : ℝ} (hH : 0 ≤ H) (hl : 0 < lam) (hm : m ≤ w) (hpay : η*(1/r-1) ≤ lam/2)
    (hwhole : ∀ I : Finset (Fin m), F σ d W B Y i (E ∪ I.biUnion V) ≤
      H*(exp (-lam*w)+q^I.card)) :
    average (F σ d W B Y i) E V ≤ H*(exp (-lam/2*w) + (1-η + η/r*q)^m) :=
  (two hσ hL hd W hBY hi hu hr hη hη' V hV hpos hM hdis hwhole).trans
    (mul_le_mul_of_nonneg_left (add_le_add (absorb hl hm hη' hη hr hpay) le_rfl) hH)

end
end Paper.NewBand
