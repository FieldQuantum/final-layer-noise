import Paper.RouteQuantifiers

/-!
# Eventual lower bounds and the absence of a polynomial family

Here ok p L w D means success on size L with budget D for a fixed program
p and a permitted advice word w at that size. A singleton advice type
gives a uniform model. With several words, the advice can depend on size,
but is chosen before the Haar draw. Programs cannot vary with size.

For a comparison to other cost models one must explicitly include the
implemented sampler at the stated accuracy and with polynomial overhead.
The concrete singleton instance below uses exactly its time and bit bounds.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers
open Real Filter
open Paper.DepthGeometry (Cyclic)
open Paper.ChannelsConcrete (QubitChannel gammaEff)
open Paper.ReviewS8square (Queries Access Sampled)
noncomputable section

variable {P : Type*} {W : ℕ → Type*}
  {ok : P → ∀ L : ℕ, W L → ℕ → Prop} {empty : ∀ L, W L}

/-- Every fixed program and advice family fails eventually for each
fixed polynomial. The size cutoff can depend on that polynomial. -/
def Superpolynomial (ok : P → ∀ L : ℕ, W L → ℕ → Prop) : Prop :=
  ∀ (p : P) (w : ∀ L, W L) (B q : ℕ),
    ∀ᶠ L in atTop, ¬ ok p L (w L) (B*(L*L)^q)

/-- Failure need only occur at arbitrarily large sizes. -/
def NoPolynomialFamily (ok : P → ∀ L : ℕ, W L → ℕ → Prop) : Prop :=
  ¬ ∃ (p : P) (w : ∀ L, W L) (B q : ℕ),
    ∀ᶠ L in atTop, ok p L (w L) (B*(L*L)^q)

private theorem select_words (empty : ∀ L, W L) (f : ∀ L, W L → Prop) :
    ∃ w : ∀ L, W L, ∀ L, (∃ a, f L a) → f L (w L) := by
  classical
  refine ⟨fun L => if h : ∃ a, f L a then Classical.choose h else empty L,?_⟩
  intro L h
  dsimp only
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Arbitrary advice families allow a successful word to be selected
independently at each size. This exchange does not quantify over a
size-dependent program. -/
theorem superpolynomial_iff (empty : ∀ L, W L) :
    Superpolynomial ok ↔
    ∀ (p : P) (B q : ℕ), ∀ᶠ L in atTop, ∀ a, ¬ ok p L a (B*(L*L)^q) := by
  constructor
  · intro h p B q
    obtain ⟨w,hw⟩ := select_words empty fun L a => ok p L a (B*(L*L)^q)
    filter_upwards [h p w B q] with L hl
    exact fun a ha => hl (hw L ⟨a,ha⟩)
  · intro h p w B q
    exact (h p B q).mono fun L hL => hL (w L)

theorem no_family_iff (empty : ∀ L, W L) :
    NoPolynomialFamily ok ↔
    ∀ (p : P) (B q : ℕ), ∃ᶠ L in atTop, ∀ a, ¬ ok p L a (B*(L*L)^q) := by
  constructor
  · intro h p B q
    obtain ⟨w,hw⟩ := select_words empty fun L a => ok p L a (B*(L*L)^q)
    by_contra h'
    apply h
    refine ⟨p,w,B,q,?_⟩
    filter_upwards [not_frequently.mp h'] with L hL
    exact hw L (by by_contra h₀; exact hL (fun a ha => h₀ ⟨a,ha⟩))
  · rintro h ⟨p,w,B,q,hp⟩
    obtain ⟨L,hL,hL'⟩ := ((h p B q).and_eventually hp).exists
    exact hL (w L) hL'

variable {σ : ℕ → Fin 4} {d T j : ℕ} {a ε : ℝ}
  {N : ℕ → QubitChannel} {o : ∀ L, Queries σ L d} {e : ℕ → ℝ}

/-- The program representing a given width constant is fixed before
the polynomial budget and before size. The blank word suffices. -/
def IncludesWindow (ok : P → ∀ L : ℕ, W L → ℕ → Prop) (empty : ∀ L, W L)
    (N : ℕ → QubitChannel) (o : ∀ L, Queries σ L d) (e : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ p : P, ∀ B q : ℕ, ∃ C r : ℕ, ∀ᶠ L in atTop,
    Sampled K B q (N L) (o L) (e L) → ok p L (empty L) (C*(L*L)^r)

/-- Concrete comparison class restricted to the actual window sampler.
The last argument is a bound on each of time and random bits. -/
def windowProgram (N : ℕ → QubitChannel) (o : ∀ L, Queries σ L d) (e : ℕ → ℝ)
    (K L : ℕ) (_ : Unit) (D : ℕ) : Prop :=
  Sampled K D 0 (N L) (o L) (e L)

theorem window_included (N : ℕ → QubitChannel) (o : ∀ L, Queries σ L d) (e : ℕ → ℝ) :
    IncludesWindow (windowProgram N o e) (fun _ => ()) N o e := by
  intro K _
  refine ⟨K,fun B q => ⟨B,q,Eventually.of_forall ?_⟩⟩
  intro L h
  simpa only [windowProgram,Sampled,pow_zero,mul_one] using h

/-- The successful fixed program, its polynomial and the leading
coefficient are the same for the positive statement and both
contrapositives. Failure always refers to the same accuracy target. -/
def RateConsequences (ok : P → ∀ L : ℕ, W L → ℕ → Prop) (empty : ∀ L, W L)
    (N : ℕ → QubitChannel) (scale : ℕ → ℝ) (A : ℝ) : Prop :=
  ∃ (p : P) (B q : ℕ),
    (∀ᶠ L in atTop, A * scale L ≤ gammaEff (N L) → ok p L (empty L) (B*(L*L)^q)) ∧
    (Superpolynomial ok → ∀ᶠ L in atTop, gammaEff (N L) < A * scale L ∧
      ∀ a, ¬ ok p L a (B*(L*L)^q)) ∧
    (NoPolynomialFamily ok → ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i,
      gammaEff (N (s i)) < A * scale (s i) ∧ ∀ a, ¬ ok p (s i) a (B*(s i*s i)^q))

private theorem consequences {K B q : ℕ} {A : ℝ} {scale : ℕ → ℝ}
    (hi : IncludesWindow ok empty N o e) (hK : 0 < K)
    (h : ∀ᶠ L in atTop, A * scale L ≤ gammaEff (N L) →
      Sampled K B q (N L) (o L) (e L)) :
    RateConsequences ok empty N scale A := by
  obtain ⟨p,hp⟩ := hi K hK
  obtain ⟨C,r,hc⟩ := hp B q
  have hs : ∀ᶠ L in atTop, A * scale L ≤ gammaEff (N L) →
      ok p L (empty L) (C*(L*L)^r) := by
    filter_upwards [h,hc] with L h₁ h₂
    exact h₂ ∘ h₁
  refine ⟨p,C,r,hs,?_,?_⟩
  · intro hsuper
    filter_upwards [hs,(superpolynomial_iff empty).mp hsuper p C r] with L h₁ h₂
    exact ⟨lt_of_not_ge (mt h₁ (h₂ (empty L))),h₂⟩
  · intro hno
    have hf := ((no_family_iff empty).mp hno p C r).and_eventually hs
    obtain ⟨s,hs',hf'⟩ := extraction_of_frequently_atTop hf
    refine ⟨s,hs',?_⟩
    intro i
    exact ⟨lt_of_not_ge (mt (hf' i).2 ((hf' i).1 (empty _))),(hf' i).1⟩

theorem inverse_budget (hd : 550 ≤ d) (hσ : Cyclic σ) (ha : 0 < a)
    (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) (size L ^ (-a)))
    (hi : IncludesWindow ok empty N o (fun L => size L ^ (-a))) :
    ∃ A : ℝ, 0 < A ∧ RateConsequences ok empty N logScale A := by
  obtain ⟨K,B,q,A,hK,hA,H⟩ := ReviewS8square.inverse_power hd hσ T j ha
  refine ⟨A,hA,consequences (B := B) (q := q) hi hK ?_⟩
  filter_upwards [eventually_ge_atTop 1,ho] with L hL ho'
  exact H L (N L) (o L) hL ho'

theorem fixed_budget (hd : 550 ≤ d) (hσ : Cyclic σ) (he : 0 < ε) (he' : ε ≤ 1)
    (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) ε)
    (hi : IncludesWindow ok empty N o (fun _ => ε)) :
    ∃ A : ℝ, 0 < A ∧ RateConsequences ok empty N (fun L => (size L)⁻¹) A := by
  obtain ⟨K,B,q,A,hK,hA,H⟩ := ReviewS8square.fixed_accuracy hd hσ T j he he'
  refine ⟨A,hA,consequences (B := B) (q := q) hi hK ?_⟩
  filter_upwards [H,ho] with L hL ho'
  exact hL (N L) (o L) ho'

/-- For a family of targets indexed by reciprocal exponents the
coefficient can be prescribed before the target. -/
theorem any_inverse_budget {test : ℕ → P → ∀ L : ℕ, W L → ℕ → Prop}
    (hd : 550 ≤ d) (hσ : Cyclic σ)
    (ho : ∀ r : ℕ, 1 ≤ r → ∀ᶠ L in atTop, Access T j (N L) (o L) (rootError r L))
    (hi : ∀ r : ℕ, 1 ≤ r → IncludesWindow (test r) empty N o (rootError r)) :
    ∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧ RateConsequences (test r) empty N logScale c := by
  obtain ⟨K,B,q,hK,H⟩ := any_coefficient hd hσ T j
  intro c hc
  obtain ⟨r,hr,hh⟩ := H c hc
  refine ⟨r,hr,consequences (B := B) (q := q) (hi r hr) hK ?_⟩
  filter_upwards [hh,ho r hr] with L hL ho'
  exact hL (N L) (o L) ho'

end
end Paper.RouteQuantifiers
