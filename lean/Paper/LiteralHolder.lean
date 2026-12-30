import Paper.RouteHolder
import Paper.DepthProofPhysical

/-!
# From the Hölder product to the price of a physical record (SM 3186–3250)

The slice supplies the certified pressure ceiling at each of the six
temperatures. Raising that ceiling and the preceding moment bound to the
two Hölder weights gives the input to the pair and wire estimates.
-/

set_option autoImplicit false
namespace Paper.DepthProof
open FinalLayer Finset Real Paper.DepthGeometry Paper.ShellCut Paper.DepthNumbers
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4}

/-- Propagate an arbitrary upper bound on the old moment through the
Hölder product. The fresh-wire factor occurs after interpolation. -/
theorem Front.holder_recurrence {W : ℕ → Labels} {L : Layers} {n : ℕ}
    (h : Front σ W L n) (hσ : Cyclic σ) {x ℓ B : ℝ}
    (hx : 1 ≤ x) (hℓ : 0 ≤ ℓ) (hb : 0 ≤ B)
    (hsize : ((W 0).card:ℝ) ≤ 487872000^2*x^4)
    (hp : ∀ i < n, ContourPressure.SlicePressure (W i) (σ i) x B ℓ)
    (τ : ℕ) {g : ℕ → ℝ} (hgn : ∀ i, 0 ≤ g i)
    (hg : ∀ i ≤ n, g (n-i) = ((W (i+1) \ W i).card:ℝ)) :
    Recurrence x τ n (weighted σ W L) g (35/100*B*ℓ) (kind σ) := by
  refine ⟨hx, by positivity, hgn, h.first hsize, kind_succ hσ, ?_⟩
  intro i hi θ ht Y hY
  have hθ := ContourPressure.shifted_pos hx ht
  let f := fun S => exp (-((θ:ℝ)+shift x) * disagreements (W i) S)
  have hf := (forward_positive f (fun _ => exp_pos _) W L i).le
  have hQ : forwardLaw W L i f ≤ exp ((pressure θ:ℝ) + 35/100*B*ℓ) := by
    obtain ⟨a,ha,he,hal,hpur⟩ := h.coefficients (by omega : i ≤ n+1)
    rw [he]
    exact hp i hi ha hal hpur θ ht
  have h₁ := rpow_le_rpow (weighted_pos σ W L i).le hY
    (sub_pos.mpr (eta_lt_one (kind σ i) hθ)).le
  have h₂ := rpow_le_rpow hf hQ (eta_pos (kind σ i) hθ).le
  have hprod := mul_le_mul h₁ h₂ (rpow_nonneg hf _) (rpow_nonneg (exp_pos _).le _)
  rw [← exp_mul, ← exp_mul, ← exp_add, mul_comm Y, mul_comm ((pressure θ:ℝ) + _)] at hprod
  apply (h.holder_step hσ hi.le hθ).trans
  rw [hg i hi.le, exp_add]
  exact mul_le_mul_of_nonneg_right hprod (exp_pos _).le

variable {d L ℓ τ : ℕ} {V : Box} {I : Finset Incidence} {R : Labels}

/-- Use the same layer split for the Hölder recurrence and the backward
history estimate. The factor paying for the record sum remains explicit. -/
theorem price_physical_holder {A J : Labels} {h F : ℝ} {allowed : Labels → Prop}
    (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hV : V.sites ⊆ grid L) (hA : A ⊆ V.sites)
    (hℓ : 1320 * scale d ≤ ℓ) (h₀ : 0 ≤ h) (hh : h ≤ 6000)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3)
    (hsize : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000 * (scale d)^2)
    (p : Passes (scale d) ℓ I.card F τ) (hJ : J.card ≤ 4*I.card)
    (hR : ∀ t, R ⊆ active V I (remaining σ d t))
    (hp : ∀ t, ContourPressure.SlicePressure (active V I (remaining σ d (t+1))) (σ t)
      (scale d) I.card ℓ)
    (hper : Periods V.sites R A J (reverseLayers σ L d V I) d (outputLayers d τ)
      (inputLayers d τ) allowed (demand I.card F h)) :
    (2:ℝ)^J.card * mass d V.sites A J (backward σ L d V I) allowed ≤
      exp (scale d * (2100 - 15*h) - 5/100 * (I.card:ℝ) * ℓ) := by
  obtain ⟨ht,hq,hn,_⟩ := split_valid hd p.admissible
  have hs : inputLayers d τ + (interpLayers d τ + 2) = d := hn ▸ ht
  have front := slice_front hV hs σ I
  have wires := wire_budget hσ (by omega : interpLayers d τ < d) hwidth V
  have rec := front.holder_recurrence (cyclic_clock hσ _) (scale_ge hd) (Nat.cast_nonneg ℓ)
    (Nat.cast_nonneg I.card) (ContourPressure.active_area hsize)
    (fun i _ => hp (inputLayers d τ + i)) τ wires.nonneg (slice_fresh hs)
  have hZ := split_mass hd p.admissible p.nonneg hℓ rec wires
    (split_terminal hs (show A \ J ⊆ V.sites from sdiff_subset.trans hA) front)
  rw [hn] at hZ
  have hr := reverse_mass ((Nat.add_comm _ _).trans ht)
    (cyclic_clock (CycleCircuit.reverseAt_cyclic hσ d) _) (core_sweep hσ hV hR ht (by omega)) hq
    (fun i _ => reverseLayers_internal σ L d V I i) (demand_nonneg _ _ h₀) hper
  rw [through_reverseLayers] at hr
  exact record_estimate hd p h₀ hh hℓ (by exact_mod_cast hJ)
    (mass_nonneg _ _ _ _ _ _) hZ hr

end
end Paper.DepthProof
