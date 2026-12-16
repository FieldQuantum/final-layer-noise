import FinalLayer.Sampling
import FinalLayer.Revelation
import FinalLayer.Born

/-! Input data for the complete chain from a two-point estimate and
rotated measurement records to the conditional sampling theorem.
Mixtures allow conditioning on additional masks and positions. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

/-- A whole-block error is computed by revealing at most n old spins.
The only decay input here is the two-point bound S4. -/
inductive WholeData (n N w s : ℕ) (B β L : ℝ) : ℝ → Prop
  | history {U Ω T : Type} [MeasurableSpace U] [Fintype Ω] (ν : Measure U)
      (p X : U → Ω → ℝ) (F : ℕ → Ω → T)
      (M Y C : U → ℕ → Ω → ℝ) (m : ℕ) (R : ℕ → ℕ)
      (hm : m ≤ n) (hr : ∀ j < m, (w:ℝ)/L-1 ≤ R j)
      (H : ∀ u, History (p u) (X u) F (M u) (Y u) (C u) m)
      (hint : Integrable (fun u => ∑ x, p u x * |M u m x - M u 0 x|) ν)
      (hcov : ∀ j < m, Integrable (fun u => ∑ x, p u x * |C u j x|) ν)
      (pair : ∀ j < m, (∫ u, ∑ x, p u x * |C u j x| ∂ν) ≤
        B*((N:ℝ)^2 * exp (-β*R j) + exp (-β*s))) :
      WholeData n N w s B β L (∫ u, ∑ x, p u x * |M u m x - M u 0 x| ∂ν)
  | mix {K : Type} [Fintype K] (p d : K → ℝ) (hp : ∀ k, 0 ≤ p k)
      (hp' : ∑ k, p k ≤ 1) (data : ∀ k, WholeData n N w s B β L (d k))
      {y : ℝ} (hy : y ≤ ∑ k, p k * d k) : WholeData n N w s B β L y

theorem whole_data {n N w s : ℕ} {B β L y : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hL : 0 < L) (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ)^2 ≤ n)
    (H : WholeData n N w s B β L y) :
    y ≤ B*exp β * (n:ℝ)^2 * (exp (-(β/L)*w) + (exp (-β))^s) := by
  rw [← exp_nat_mul, mul_comm (s:ℝ)]
  induction H with
  | history _ _ _ _ _ _ _ _ _ hm hr hist hint hcov pair =>
    exact whole_of_pairs hβ hL hB hn hN hm hr hist hint hcov pair
  | mix p d hp hp' _ hy ih =>
    apply hy.trans
    apply (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih k) (hp k))).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) hp'

/-- A joint specification of the errors after a uniformly sampled
one-site deletion, before deletion, and after a full block deletion.
Its inputs include a rotated *signed* Born table, not an error bound. -/
inductive SingleData (M : ℕ) : ℝ → ℝ → ℝ → Prop
  | gates {α G I J Z : Type} [MeasurableSpace α] [MeasurableSpace G]
      [Mul G] [MeasurableMul₂ G] [Fintype I] [Fintype J] [Fintype Z]
      (μ : Measure α) [IsProbabilityMeasure μ] (A : AxisLaw μ)
      (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
      (m : ℕ) (hm : 0 < m) (hM : m ≤ M)
      (V : Cube m α → I → G) (hV : Measurable V) (hd : Measurable A.dir)
      (T : (I → G) → Z → Bits m → ℝ)
      (ht : ∀ z s, Statistic (fun u => T u z s))
      (c : (I → G) → Z → J → ℝ) (a : (I → G) → Z → J → Fin m → ℝ)
      (b : (I → G) → Z → J → Fin m → Fin 3 → ℝ)
      (hb : ∀ x u z, T (leftAction V x u) z = bornTable A (c u z) (a u z) (b u z) x) :
      SingleData M
        ((∑ i, ∫ u, ∑ z, eraseOne (T u z) i ∂Measure.pi (fun _ : I => ν))/(m:ℝ))
        (∫ u, ∑ z, tableNorm (T u z) ∂Measure.pi (fun _ : I => ν))
        (∫ u, ∑ z, eraseAll (T u z) ∂Measure.pi (fun _ : I => ν))
  | mix {K : Type} [Fintype K] (p x y z : K → ℝ) (hp : ∀ k, 0 ≤ p k)
      (data : ∀ k, SingleData M (x k) (y k) (z k)) :
      SingleData M (∑ k, p k * x k) (∑ k, p k * y k) (∑ k, p k * z k)

theorem single_data {M : ℕ} {r η x y z : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hη : 0 ≤ η) (hu : ∀ m : ℕ, 0 < m → m ≤ M → η ≤ lossRate m r)
    (H : SingleData M x y z) : x ≤ (1-η)*y + η/r*z := by
  induction H with
  | gates _ _ ν m hm hM _ hV hd _ ht c a b hb =>
    exact gate_deletion ν hV hd ht c a b hb hm hr hr' hη (hu m hm hM)
  | mix p x y z hp _ ih =>
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    exact (mul_le_mul_of_nonneg_left (ih k) (hp k)).trans (le_of_eq (by ring))

/-- The remaining combinatorial input consists of identifying the mask
average with a bound by successful rows and supplying their records. -/
def SiteData (B β L γ : ℝ) (M n N w h : ℕ) (Δ : ℝ) : Prop :=
  WholeData n N w h B β L Δ ∨
    ∃ F : ℕ → ℕ → ℕ → ℝ,
      (∀ k ≤ h, ∀ s ≤ min k w, WholeData n N w s B β L (F k 0 s)) ∧
      (∀ k ≤ h, ∀ j s, j+1+s ≤ min k w →
        SingleData M (F k (j+1) s) (F k j s) (F k j (s+1))) ∧
      Δ ≤ trials (1-(1-γ)^N) h (fun k => F k (min k w) 0)

theorem site_of_data {B β L γ η Δ : ℝ} {M n N w h : ℕ}
    (hB : 0 ≤ B) (hβ : 0 < β) (hL : 0 < L) (hn : 1 ≤ (n:ℝ)) (hN : (N:ℝ)^2 ≤ n)
    (hη : 0 ≤ η) (hu : ∀ m : ℕ, 0 < m → m ≤ M → η ≤ lossRate m ((1+exp (-β))/2))
    (H : SiteData B β L γ M n N w h Δ) :
    SiteInput (B * exp β * (n:ℝ)^2) (β/L) β η γ N w h Δ := by
  rcases H with hall | ⟨F,hw,hs,hΔ⟩
  · left
    rw [mul_comm (-β) (h:ℝ),exp_nat_mul]
    exact whole_data hB hβ hL hn hN hall
  refine Or.inr ⟨F, ?_, hΔ⟩
  intro k hk
  refine ⟨fun s hsk => whole_data hB hβ hL hn hN (hw k hk s hsk), ?_⟩
  intro j s hjs
  have hr : (1 + exp (-β))/2 < 1 := by
    linarith [exp_lt_one_iff.mpr (show -β < 0 by linarith)]
  exact single_data (by positivity) hr hη hu (hs k hk j s hjs)

/-- Main conditional bound. S40, S41 and S47 are derived inside the
proof. Neither their constants nor the recurrence are input assumptions. -/
theorem sampling_of_records {β L ρ D B : ℝ} {M : ℕ} (hM : 0 < M)
    (hβ : 0 < β) (hL : 0 < L) (hr : 0 < ρ) (hD : 0 < D) (hB : 0 < B) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (n N w h : ℕ) (γ : ℝ) (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω)
        [IsProbabilityMeasure ν] (S Y : Type*) [Fintype S] [Fintype Y]
        (X : S → Type*) [∀ s, Fintype (X s)]
        (μ : S → ℝ) (P : Ω → ∀ s, ℕ → X s → ℝ) (e : ℕ → Ω → S → ℝ)
        (fill : ∀ s, X s → Y → ℝ),
      1 ≤ (n:ℝ) → (N:ℝ)^2 ≤ n → 0 ≤ γ → γ ≤ 1 → (w:ℝ) ≤ D*N → (n:ℝ) ≤ D*N^2 → ρ*N ≤ h →
      (∀ s, 0 ≤ μ s) → (∀ s, Stochastic (fill s)) →
      (∀ u s, ∀ i < n, PrefixChange (P u s i) (P u s (i+1)) (e i u s)) →
      let step := fun i u => ∑ s, μ s * e i u s
      let kept := fun u => ∑ s, μ s * tv (P u s 0) (P u s n)
      let out := fun u j => push μ (fun s => push (P u s j) (fill s))
      let noisy := fun u => tv (out u 0) (out u n)
      Integrable kept ν → Integrable noisy ν → (∀ i < n, Integrable (step i) ν) →
      (∀ i < n, SiteData B β L γ M n N w h (∫ u, step i u ∂ν)) →
      let err := ∫ u, kept u ∂ν
      (∫ u, noisy u ∂ν) ≤ err ∧
      err ≤ (3*(B*exp β)/2)*(n:ℝ)^3 * (exp (-c*w) + exp (-c*(n*γ))) ∧
      ∀ ε : ℝ, 2 ≤ (n:ℝ) → 0 < ε → ε ≤ 1 → K*log (n/ε) ≤ w →
        K*log (n/ε) ≤ n*γ → err ≤ ε/2 := by
  have hlow : 0 < (1+exp (-β))/2 := by positivity
  have hhigh : (1+exp (-β))/2 < 1 := by
    linarith [exp_lt_one_iff.mpr (show -β < 0 by linarith)]
  obtain ⟨η₀,hη₀,hu⟩ := uniform_loss_rate hM hlow hhigh
  obtain ⟨η,c,K,hη,hη',hc,hK,H⟩ := retained_and_filled hβ (div_pos hβ hL)
    hη₀ hr hD (mul_pos hB (exp_pos β))
  refine ⟨c,K,hc,hK,?_⟩
  intro n N w h γ Ω _ ν _ S Y _ _ X _ μ P e fill hn hN h0 h1 hw hgrid hh hμ hfill hP
  intro step kept out noisy hkept hnoisy hstep hdata
  apply H n N w h γ Ω ν S Y X μ P e fill h0 h1 hw hgrid hh hμ hfill hP hkept hnoisy hstep
  intro i hi
  exact site_of_data hB.le hβ hL hn hN hη.le
    (fun m hm hm' => hη'.trans (hu m hm hm')) (hdata i hi)

end
end FinalLayer
