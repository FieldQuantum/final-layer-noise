import Unconditional.LayerBoxes
import FinalLayer.Evidence

/-! From rectangular transfer records to a bound for the noisy output. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

/-- The folded two-site expectation must come from the same Walsh
table as the local constraints. Zero-distance and empty-hole cases
need only the elementary bound by one. -/
inductive PairRecords (N R s : ℕ) : ℝ → Prop
  | region {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {i j : I}
    {B : Finset I → Labels} {X : Type} [DecidableEq X]
    {block : I → Point} {P : Labels} (L : BlockLayout block N R P B i j)
    (p : Ω → (I → Bool) → ℝ) (z : Ω → I → Bool)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, LocalMoments block (walsh (p u)))
    (hm : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S))
    (h : LayerBoxes ν (fun u => signedWalsh (p u) (z u)) i j N B X) (size : P.card = s) :
    PairRecords N R s (pairMean ν p z i j)
  | edge {y : ℝ} (hy : y ≤ 1) (zero : (R = 0 ∧ 1 ≤ N) ∨ s = 0) :
      PairRecords N R s y
  | mix {K : Type} [Fintype K] (p d : K → ℝ) (hp : ∀ k, 0 ≤ p k)
      (norm : ∑ k, p k ≤ 1) (h : ∀ k, PairRecords N R s (d k))
      {y : ℝ} (hy : y ≤ ∑ k, p k * d k) : PairRecords N R s y

theorem bound_pair {N R s : ℕ} {y : ℝ} (data : PairRecords N R s y) :
    y ≤ 16*exp 1*((N:ℝ)^2 * exp (-(1:ℝ)*R) + exp (-(1:ℝ)*s)) := by
  induction data with
  | region L p z hp hi hn hf hm h hs =>
    rw [← hs]
    exact local_pair L p z hp hi hn hf hm (layer_boxes h)
  | edge hy zero =>
    apply hy.trans
    apply one_le_mul_of_one_le_of_one_le
    · linarith [add_one_le_exp 1]
    rcases zero with ⟨rfl,hN⟩|rfl
    · simp only [Nat.cast_zero,mul_zero,exp_zero,mul_one]
      exact (one_le_pow₀ (show (1:ℝ) ≤ N by exact_mod_cast hN)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · simp only [Nat.cast_zero,mul_zero,exp_zero]
      exact le_add_of_nonneg_left (by positivity)
  | mix p d hp hn _ hy ih =>
    apply hy.trans
    apply (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih k) (hp k))).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) hn

inductive RegionalHistory (n N w s : ℕ) (L : ℝ) : ℝ → Prop
  | history {U Ω T : Type} [MeasurableSpace U] [Fintype Ω] (ν : Measure U)
      (p X : U → Ω → ℝ) (F : ℕ → Ω → T)
      (M Y C : U → ℕ → Ω → ℝ) (m : ℕ) (R : ℕ → ℕ)
      (hm : m ≤ n) (hr : ∀ j < m, (w:ℝ)/L-1 ≤ R j)
      (H : ∀ u, History (p u) (X u) F (M u) (Y u) (C u) m)
      (hint : Integrable (fun u => ∑ x, p u x * |M u m x - M u 0 x|) ν)
      (hcov : ∀ j < m, Integrable (fun u => ∑ x, p u x * |C u j x|) ν)
      (pair : ∀ j < m, PairRecords N (R j) s (∫ u, ∑ x, p u x * |C u j x| ∂ν)) :
      RegionalHistory n N w s L (∫ u, ∑ x, p u x * |M u m x - M u 0 x| ∂ν)
  | mix {K : Type} [Fintype K] (p d : K → ℝ) (hp : ∀ k, 0 ≤ p k)
      (hp' : ∑ k, p k ≤ 1) (data : ∀ k, RegionalHistory n N w s L (d k))
      {y : ℝ} (hy : y ≤ ∑ k, p k * d k) : RegionalHistory n N w s L y

theorem regional_whole {n N w s : ℕ} {L y : ℝ} (data : RegionalHistory n N w s L y) :
    WholeData n N w s (16*exp 1) 1 L y := by
  induction data with
  | history ν p X F M Y C m R hm hr hist hint hcov pair =>
    exact WholeData.history ν p X F M Y C m R hm hr hist hint hcov
      (fun j hj => bound_pair (pair j hj))
  | mix p d hp hn _ hy ih => exact WholeData.mix p d hp hn ih hy

def RegionalSite (L γ : ℝ) (M n N w h : ℕ) (Δ : ℝ) : Prop :=
  RegionalHistory n N w h L Δ ∨
    ∃ F : ℕ → ℕ → ℕ → ℝ,
      (∀ k ≤ h, ∀ s ≤ min k w, RegionalHistory n N w s L (F k 0 s)) ∧
      (∀ k ≤ h, ∀ j s, j+1+s ≤ min k w →
        SingleData M (F k (j+1) s) (F k j s) (F k j (s+1))) ∧
      Δ ≤ trials (1-(1-γ)^N) h (fun k => F k (min k w) 0)

theorem regional_site {L γ Δ : ℝ} {M n N w h : ℕ}
    (data : RegionalSite L γ M n N w h Δ) : SiteData (16*exp 1) 1 L γ M n N w h Δ := by
  rcases data with full | ⟨F,hw,hs,hΔ⟩
  · exact Or.inl (regional_whole full)
  exact Or.inr ⟨F,fun k hk s hsk => regional_whole (hw k hk s hsk),hs,hΔ⟩

/-- The common decay constants are uniform over all records with these
geometrical parameters. The pair bound is deduced inside this proof. -/
theorem sampling_of_regions {L ρ D : ℝ} {M : ℕ} (hM : 0 < M)
    (hL : 0 < L) (hr : 0 < ρ) (hD : 0 < D) :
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
      (∀ i < n, RegionalSite L γ M n N w h (∫ u, step i u ∂ν)) →
      let err := ∫ u, kept u ∂ν
      (∫ u, noisy u ∂ν) ≤ err ∧
      err ≤ (3*(16*exp 1*exp 1)/2)*(n:ℝ)^3 * (exp (-c*w) + exp (-c*(n*γ))) ∧
      ∀ ε : ℝ, 2 ≤ (n:ℝ) → 0 < ε → ε ≤ 1 → K*log (n/ε) ≤ w →
        K*log (n/ε) ≤ n*γ → err ≤ ε/2 := by
  obtain ⟨c,K,hc,hK,H⟩ := sampling_of_records hM (by norm_num : (0:ℝ)<1) hL hr hD
    (by positivity : (0:ℝ)<16*exp 1)
  refine ⟨c,K,hc,hK,?_⟩
  intro n N w h γ Ω _ ν _ S Y _ _ X _ μ P e fill hn hN h0 h1 hw hgrid hh hμ hfill hP
  intro step kept out noisy hkept hnoisy hstep hdata
  exact H n N w h γ Ω ν S Y X μ P e fill hn hN h0 h1 hw hgrid hh hμ hfill hP
    hkept hnoisy hstep (fun i hi => regional_site (hdata i hi))

end
end FinalLayer.Repaired
