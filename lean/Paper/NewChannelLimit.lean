import Paper.NewChannel

/-!
# Fixed nonunital channel in the arXiv scale

The side length at which sampling becomes accurate can depend on the
channel. The program and its cost polynomial have already been fixed.
For inverse-power error the time and the number of random bits are
bounded by one polynomial in the number of sites alone.
-/

set_option autoImplicit false
namespace Paper.NewChannel
open Filter Topology Asymptotics Real
open Paper.ReviewBlockorder
open Paper.RouteNonunital (effective)
open Paper.DepthGeometry (Cyclic)
open Paper.OracleInput (randomBits)
noncomputable section

variable {d K : ℕ} {C c Z : ℝ} {ε : ℕ → ℝ}

/-- This is exactly the right side of the displayed rate in arXiv S1. -/
theorem threshold_limit (Z : ℝ) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hs : (fun n => log (1/ε n)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    Tendsto (fun n : ℕ => Z * log (2/ε n) / n) atTop (𝓝 0) := by
  have ht := (BlochRate.threshold_limit (show (0:ℝ) < 1/2 by norm_num) 1 he hs).const_mul Z
  simp only [mul_zero,div_one,show (4:ℝ)*(1/2) = 2 by norm_num, ← mul_div_assoc] at ht
  exact ht

/-- The logarithmic rate condition and sampling conclusion hold together.
This does not bound the work by a polynomial in n alone for arbitrary
error sequences with sublinear log inverse accuracy. -/
theorem subexponential (g : Guarantees d C c K Z) (T j : ℕ) :
    ∃ B q : ℕ,
    ∀ (Φ : QMap) (h : CPTP Φ), Φ 1 ≠ 1 →
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n ∧ δ n ≤ 1) →
    (fun n => log (1/δ n)) =o[atTop] (fun n : ℕ => (n:ℝ)) →
    ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let e := δ n
      Z*log (2/e) / (n:ℝ) ≤ effective h ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ m : ℕ, 1 ≤ e*m → (m:ℝ) ≤ 2/e →
        AtRequest Φ σ L d K T j B q m e := by
  obtain ⟨B,q,hg⟩ := g.finite T j
  refine ⟨B,q,?_⟩
  intro Φ h hn δ he hs
  have hr := (g.spectral Φ h).2 hn
  have ht := threshold_limit Z (he.mono fun _ h => h.1) hs
  have hl : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  filter_upwards [eventually_ge_atTop 1,hl.eventually he,
    hl.eventually (ht.eventually_le_const hr)] with L hL he' hs'
  intro n e
  exact ⟨hs',fun {_} hσ => hg hσ L hL Φ h e he'.1 he'.2 (Or.inr (Or.inl hs'))⟩

/-- Fixed positive exponent, uniform polynomial in n for the readout
sampler and random bits. This includes the integer ceiling request and
every request produced by the binary scanner. -/
theorem inverse_power (g : Guarantees d C c K Z) (T j : ℕ) :
    ∃ B q : ℕ, ∀ a : ℝ, 0 < a → ∃ b p : ℕ,
    ∀ (Φ : QMap) (h : CPTP Φ), Φ 1 ≠ 1 → ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let e := (n:ℝ)^(-a)
      0 < e ∧ e ≤ 1 ∧ Z*log (2/e) / (n:ℝ) ≤ effective h ∧
      (B:ℝ)*((n:ℝ)+2/e+1)^q ≤ ↑(b*n^p) ∧
      ∀ m : ℕ, 1 ≤ e*m → (m:ℝ) ≤ 2/e →
        randomBits n (512*m) ≤ b*n^p ∧
        ∀ {σ : ℕ → Fin 4}, Cyclic σ → AtRequest Φ σ L d K T j B q m e := by
  obtain ⟨B,q,hg⟩ := subexponential g T j
  refine ⟨B,q,?_⟩
  intro a ha
  let k := ⌈a⌉₊ + 1
  obtain ⟨b,p,hb⟩ := ReviewS8square.resource_bound B q k (Nat.succ_pos _)
  obtain ⟨R,t,hR⟩ := OracleInput.randomBits_polynomial
  refine ⟨b + R*1026^t,max p (k*t),?_⟩
  intro Φ h hn
  have he (n : ℕ) (hn : 1 ≤ n) : 0 < (n:ℝ)^(-a) ∧ (n:ℝ)^(-a) ≤ 1 := by
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _,
      rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr ha.le)⟩
  have he' := (eventually_ge_atTop (1:ℕ)).mono he
  filter_upwards [eventually_ge_atTop 1,
    hg Φ h hn _ he' (RouteNonunital.log_inverse_power a)] with L hL hs
  intro n e
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : a ≤ (k:ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hi : 1/e ≤ (n:ℝ)^k := by
    unfold e
    rw [rpow_neg (zero_le_one.trans hn'),one_div,inv_inv,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn' hk
  have ht := (hb n e hn (he n hn).1 (he n hn).2 hi).2
  refine ⟨(he _ hn).1,(he _ hn).2,hs.1,ht.trans ?_,?_⟩
  · exact Nat.cast_le.mpr <| Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right hn (le_max_left _ _))
  intro m hm hm'
  refine ⟨?_,fun {_} hσ => hs.2 hσ m hm hm'⟩
  have hu : (2:ℝ)/e ≤ 2*(n:ℝ)^k := by
    rw [show (2:ℝ)/e = 2*(1/e) by ring]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  have hm₂ : m ≤ 2*n^k := by exact_mod_cast hm'.trans hu
  have hn₂ : n ≤ n^k := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn (Nat.succ_pos _))
  have hx : n + 512*m + 1 ≤ 1026*n^k := by omega
  refine (hR _ _).trans ((Nat.mul_le_mul_left R (Nat.pow_le_pow_left hx t)).trans ?_)
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hn (le_max_right _ _))

open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (embed productHaar)
open Paper.EffectSampler (SiteReply Tape)
open Paper.OracleInput (rows)

/-- Main text Corollary 2. Use the integer reciprocal request in both clauses.
In the second clause every run, for every eligible gate service and every
random tape, is bounded directly by a single polynomial in the site count. -/
theorem corollary (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    (∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ), 1 ≤ L → ∀ (Φ : QMap) (h : CPTP Φ) (e : ℝ), 0 < e → e ≤ 1 →
      Z*log (2/e) / (↑(L*L):ℝ) ≤ effective h →
      AtRequest Φ σ L d K T j B q ⌈1/e⌉₊ e) ∧
    ∀ (T j : ℕ) (a : ℝ), 0 < a → ∃ b p : ℕ,
    ∀ (Φ : QMap) (h : CPTP Φ), Φ 1 ≠ 1 → ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let e := (n:ℝ)^(-a)
      let m := ⌈1/e⌉₊
      let w := rows L K (512*m)
      0 < e ∧ e ≤ 1 ∧ Z*log (2/e) / (n:ℝ) ≤ effective h ∧
      randomBits n (512*m) ≤ b*n^p ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (z : Ensemble σ L d → Entries σ L d) (r : ℕ → SiteReply),
        (∀ k x y u s, Measurable (fun S => (z S k x y u s).data)) →
        (∀ S, Known Φ (embed S) T j (z S) r) →
        let μ := productHaar (Index σ L d)
        let F := fun S => tv (measured Φ (state σ L d (embed S)))
          (output (inputs (z S) r) K m w)
        Integrable F μ ∧ (∫ S, F S ∂μ) ≤ e ∧
        ∀ S (s : Tape L m), (run (inputs (z S) r) K m w s).2 ≤ b*n^p := by
  obtain ⟨C,c,K,Z,_,_,hK,hZ,g⟩ := readout hd
  refine ⟨K,Z,hK,hZ,?_,?_⟩
  · intro T j
    obtain ⟨B,q,hg⟩ := g.finite T j
    refine ⟨B,q,?_⟩
    intro σ hσ L hL Φ h e he hu hz
    obtain ⟨hm,hm'⟩ := CyclePrecision.inverse_parameter he hu
    exact hg hσ L hL Φ h e he hu (Or.inr (Or.inl hz)) _ hm hm'
  intro T j a ha
  obtain ⟨_,_,hg⟩ := inverse_power g T j
  obtain ⟨b,p,hb⟩ := hg a ha
  refine ⟨b,p,?_⟩
  intro Φ h hn
  filter_upwards [hb Φ h hn] with L hh
  intro n e m w
  obtain ⟨he,hu,hz,hcost,hm⟩ := hh
  obtain ⟨hl,hi⟩ := CyclePrecision.inverse_parameter he hu
  obtain ⟨hr,hs⟩ := hm m hl hi
  refine ⟨he,hu,hz,hr,?_⟩
  intro σ hσ z r hreg hknown
  obtain ⟨hint,hmean,hwork⟩ := (hs hσ).2 z r hreg hknown
  exact ⟨hint,hmean,fun S s => Nat.cast_le (α := ℝ) |>.mp (((hwork S).2 s).trans hcost)⟩

end
end Paper.NewChannel
