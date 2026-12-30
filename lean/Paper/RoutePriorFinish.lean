import Paper.RoutePriorTotals
import Paper.GroupAssemblyDefs

/-!
# S4. The three printed terms and a common decay rate

The coefficient of the two window terms is chosen before the size or
noise rate. The loss term has a depth-dependent multiplier from the
two-dimensional corner sum, with no extra factor of the lattice size.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.BandGeometry Paper.BandClosure Paper.WholeCost
open Paper.AdaptiveWindow
open Paper.ReviewMaskavg (kappa kappa_positive split_tail rate_choice)
noncomputable section

variable {L d w : ℕ} {P : Parameters} {γ A c : ℝ}

/-- The printed bound before separating the saturated loss term.
The two costs in the premise are exactly those in ordered_total. -/
theorem three_terms {x : ℝ}
    (h : x ≤ P.A*sites L*exp (-P.lam/2*w) + P.B*(sites L*alpha P^w +
      (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2 * exp (-kappa P*min (sites L*γ) L))) :
    let K := (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2
    let C := max P.A (max P.B (P.B*K))
    x ≤ C*(sites L*exp (-P.lam/2*w) + sites L*alpha P^w + exp (-kappa P*min (sites L*γ) L)) := by
  intro K C
  have ha : P.A ≤ C := le_max_left _ _
  have hb : P.B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hk : P.B*K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hn : 0 ≤ sites L := Nat.cast_nonneg _
  have hx := mul_le_mul_of_nonneg_right ha (mul_nonneg hn (exp_pos (-P.lam/2*w)).le)
  have hy := mul_le_mul_of_nonneg_right hb (mul_nonneg hn (pow_nonneg (alpha_bounds P).1.le w))
  have hz := mul_le_mul_of_nonneg_right hk (exp_pos (-kappa P*min (sites L*γ) L)).le
  refine h.trans ?_
  unfold K at hz
  linarith only [hx,hy,hz]

/-- At any allowed common rate each of the three terms is bounded by
the two-term expression of S1. -/
theorem three_to_two (hL : 1 ≤ L) (hw : w ≤ L) (hγ : 0 ≤ γ)
    (hl : c ≤ P.lam/2) (ha : c ≤ -log (alpha P)) (hk : c ≤ kappa P) :
    sites L*exp (-P.lam/2*w) + sites L*alpha P^w + exp (-kappa P*min (sites L*γ) L) ≤
      3*(sites L*exp (-c*w) + exp (-c*(sites L*γ))) := by
  have hn := sites_one hL
  have hn₀ := zero_le_one.trans hn
  have he : exp (-P.lam/2*w) ≤ exp (-c*w) := by
    rw [neg_div,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _)
  have hp : alpha P^w ≤ exp (-c*w) := by
    rw [mul_comm (-c),exp_nat_mul]
    exact pow_le_pow_left₀ (alpha_bounds P).1.le
      ((log_le_iff_le_exp (alpha_bounds P).1).mp (by linarith only [ha])) _
  have hz : exp (-kappa P*min (sites L*γ) L) ≤
      sites L*exp (-c*w) + exp (-c*(sites L*γ)) := by
    rw [add_comm]
    refine (split_tail (kappa_positive P).le hw (sites L*γ)).trans (add_le_add ?_ ?_)
    · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) (mul_nonneg hn₀ hγ))
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk)
        (Nat.cast_nonneg _))).trans (le_mul_of_one_le_left (exp_pos _).le hn)
  linarith only [mul_le_mul_of_nonneg_left he hn₀,mul_le_mul_of_nonneg_left hp hn₀,hz,
    exp_pos (-c*(sites L*γ))]

/-- The width restriction gives w ≤ M/4 on the exceptional small grids.
A single explicit increase of the coefficient covers these and all
short windows, including zero width. -/
theorem scale_from_three (P : Parameters) (σ : ℕ → Fin 4) (d M : ℕ) (hA : 0 ≤ A)
    (hc : 0 < c) (hl : c ≤ P.lam/2) (ha : c ≤ -log (alpha P)) (hk : c ≤ kappa P)
    (h : ∀ (L w : ℕ) (γ : ℝ), 4*w ≤ L → M ≤ L →
      sites L * exp (-P.lam/2*w) ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      CycleCircuit.retainedError σ L d w γ ≤ A*(sites L*exp (-P.lam/2*w) +
        sites L*alpha P^w + exp (-kappa P*min (sites L*γ) L))) :
    GroupAssembly.Scale σ d (max 1 (max (3*A) (exp (c*((M/4:ℕ):ℝ))))) c := by
  let C := max 1 (max (3*A) (exp (c*((M/4:ℕ):ℝ))))
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : 3*A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have he : exp (c*((M/4:ℕ):ℝ)) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hC,hc,?_⟩
  intro L w γ hL hw h₀ h₁
  change CycleCircuit.retainedError σ L d w γ ≤ C*(↑(L*L)*exp (-c*w) + exp (-c*(↑(L*L)*γ)))
  rw [← sq L]
  let z := sites L*exp (-c*w) + exp (-c*(sites L*γ))
  have hn := sites_one hL
  have ht : sites L*exp (-c*w) ≤ z := le_add_of_nonneg_right (exp_pos _).le
  have hz := (mul_nonneg (zero_le_one.trans hn) (exp_pos _).le).trans ht
  have htv := CycleCircuit.unit_bound σ L d w h₀ h₁
  rcases le_total 1 (sites L * exp (-P.lam/2*w)) with hsmall|hwin
  · exact (BandAudit.short_window (Nat.cast_nonneg w) (zero_le_one.trans hn) hl hsmall htv).trans
      (ht.trans (le_mul_of_one_le_left hz hC))
  by_cases hbig : M ≤ L
  · refine (h L w γ (by omega) hbig hwin h₀ h₁).trans ?_
    have hs := three_to_two hL (by omega : w ≤ L) h₀ hl ha hk
    exact (mul_le_mul_of_nonneg_left hs hA).trans
      (by rw [mul_left_comm,← mul_assoc]; exact mul_le_mul_of_nonneg_right hC' hz)
  · have hw' : (w:ℝ) ≤ ((M/4:ℕ):ℝ) := by exact_mod_cast (show w ≤ M/4 by omega)
    have h₁' : 1 ≤ exp (c*((M/4:ℕ):ℝ))*exp (-c*w) := by
      rw [← exp_add,one_le_exp_iff,neg_mul,← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hw' hc.le)
    exact htv.trans (h₁'.trans (mul_le_mul he
      ((le_mul_of_one_le_left (exp_pos _).le hn).trans ht)
        (exp_pos _).le (zero_le_one.trans hC)))

/-- S1 through the fixed-tail induction. Both rate constraints involving
the comparison and the exact loss exponent are retained in the result. -/
theorem ordered_scale :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ (P : Parameters) (C c : ℝ),
      P.D = side d ∧ P.A = distanceCoefficient d + 16*exp 1 ∧
      P.B = distanceCoefficient d + reserveCoefficient d ∧ P.lam = WholeCost.rate d ∧
      P.v = discount ∧ P.ξ = exp (-min (P.lam/2) (1/3)) ∧
      c ≤ P.lam/2 ∧ c ≤ -log (alpha P) ∧ c ≤ kappa P ∧ SharpModel.Scale d C c := by
  obtain ⟨d₀,hd₀,hp⟩ := unread_pair
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨P,hD,hA,hB,hlam,hv,hξ,_,_,_,_,hu⟩ := ordered_parameters (d := d) (by omega)
  obtain ⟨c,hc,hl,ha,hk⟩ := rate_choice P
  let K := (P.D:ℝ)^2/(1-exp (-(1-alpha P)/2))^2
  let X := max P.A (max P.B (P.B*K))
  have hx : 0 ≤ X := P.row_nn.trans (le_max_left _ _)
  let C := max 1 (max (3*X) (exp (c*(((12*P.D)/4:ℕ):ℝ))))
  refine ⟨P,C,c,hD,hA,hB,hlam,hv,hξ,hl,ha,hk,?_⟩
  suffices hs : GroupAssembly.Scale CycleCircuit.standard d C c from ⟨hs.large,hs.pos,hs.short⟩
  refine scale_from_three P CycleCircuit.standard d (12*P.D) hx hc hl ha hk ?_
  intro L w γ hw hbig hwin h₀ h₁
  rw [hD] at hbig
  exact three_terms (ordered_total (by omega) (hp d hd) hD hA hB hlam hv hu hw hbig hwin h₀ h₁)

end
end Paper.RoutePrior
