import Paper.ArticleServices

/-!
# Discussion. Necessity statements at specified accuracies

Use the actual sliding sampler and the manuscript's dyadic input service.
A polynomial bound here counts both independent random bits and the
charged running time, with the accuracy parameter eliminated. The
contrapositives below are implications about failure of this particular
algorithm. Any eventual lower bound against all polynomial samplers
would entail that failure.
-/

set_option autoImplicit false
namespace Paper.ReviewS8square
open Real Filter Asymptotics MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (Service Effects Tape)
open Paper.CyclePrecision (Ensemble Sufficient)
noncomputable section

variable {σ : ℕ → Fin 4} {L d T j K B q n k : ℕ} {ε Z a : ℝ}

abbrev Queries (σ : ℕ → Fin 4) (L d : ℕ) := Ensemble σ L d → Service σ L d

/-- Gate data can depend on the Haar assignment. The local effect data
come from the fixed known readout channel, independently of that assignment. -/
def Access (T j : ℕ) (N : QubitChannel) (o : Queries σ L d) (ε : ℝ) : Prop :=
  Service.Regular o ∧
  (∀ S, (o S).Model (embed S) (fun _ => N) T j) ∧
  ∃ a : Effects L, ∀ S, (o S).effects ⌈1/ε⌉₊ = a

/-- One explicit program with a bound in register size alone. Its law
is the empirical law over the independent fair-bit seed. -/
def Sampled (K B q : ℕ) (N : QubitChannel) (o : Queries σ L d) (ε : ℝ) : Prop :=
  let m := ⌈1/ε⌉₊
  let μ := productHaar (Index σ L d)
  let err := fun S => tv (noisyBorn N (state σ L d (embed S))) ((o S).distribution K m)
  Fintype.card (Tape L m) = 2 ^ OracleInput.randomBits (L*L) (512*m) ∧
  OracleInput.randomBits (L*L) (512*m) ≤ B*(L*L)^q ∧
  (∀ S s, (o S).time K m s ≤ B*(L*L)^q) ∧
  Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε

/-- The same polynomial in n pays for the accuracy-dependent running
time and the fair random tape when 1/ε is bounded by an integral power. -/
theorem resource_bound (B q k : ℕ) (hk : 1 ≤ k) :
    ∃ b r : ℕ, ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ε ≤ 1 → 1/ε ≤ (n:ℝ)^k →
      OracleInput.randomBits n (512*⌈1/ε⌉₊) ≤ b*n^r ∧
      (B:ℝ) * (n+2/ε+1)^q ≤ ↑(b*n^r) := by
  obtain ⟨C,p,hp⟩ := OracleInput.randomBits_polynomial
  refine ⟨C * 1026^p + B * 4^q, max (k*p) (k*q), ?_⟩
  intro n ε hn he he' hbound
  have hn' : n ≤ n^k := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn hk)
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast hn'
  have hu : (2:ℝ)/ε ≤ 2*(n:ℝ)^k := by
    rw [show (2:ℝ)/ε = 2*(1/ε) by ring]
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  have hm : ⌈1/ε⌉₊ ≤ 2*n^k := by
    exact_mod_cast (CyclePrecision.inverse_parameter he he').2.trans hu
  constructor
  · have hx : n + 512*⌈1/ε⌉₊ + 1 ≤ 1026*n^k := by omega
    refine (hp _ _).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hx p)).trans ?_)
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hn (le_max_left _ _))
  · have hx : (n:ℝ)+2/ε+1 ≤ 4*(n:ℝ)^k := by linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx q)
      (Nat.cast_nonneg B)).trans ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact_mod_cast Nat.mul_le_mul (Nat.le_add_left (B*4^q) (C*1026^p))
      (Nat.pow_le_pow_right hn (le_max_right (k*p) (k*q)))

theorem polynomial (hd : 550 ≤ d) (hσ : Cyclic σ) (T j k : ℕ) (hk : 1 ≤ k) :
    ∃ (K B q : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ (L : ℕ) (N : QubitChannel) (o : Queries σ L d) (ε : ℝ),
      1 ≤ L → 0 < ε → ε ≤ 1 → 1/ε ≤ (↑(L*L):ℝ)^k → Access T j N o ε →
      Sufficient Z (L*L) (gammaEff N) ε → Sampled K B q N o ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.readout hd
  obtain ⟨B,q,hb⟩ := (H hσ).2.1 T j
  obtain ⟨b,r,hbr⟩ := resource_bound B q k hk
  refine ⟨K,b,r,Z,hK,hZ,?_⟩
  rintro L N o ε hL he he' hm ⟨ho,hs,a,ha⟩ hr
  letI : Nonempty (Site L) := ⟨(⟨0,hL⟩,⟨0,hL⟩)⟩
  obtain ⟨hc,_,_,ht,htv⟩ := hb L (fun _ => N) ε hL he he'
    (by rw [Article.homogeneous]; exact hr) a
  obtain ⟨hrand,htime⟩ := hbr (L*L) ε (Nat.mul_pos hL hL) he he' hm
  refine ⟨hc,hrand,?_,?_⟩
  · intro S s
    exact Nat.cast_le (α := ℝ) |>.mp (((ht S (o S) (hs S) (ha S)).2 s).trans htime)
  · simpa only [EffectSampler.target, hybridNoisyBorn_const] using htv o ho ha hs

/-- A single program, complexity polynomial and loss coefficient apply
to all sizes, channels and regular dyadic services of a fixed cost class.
The inverse-power exponent a may be any positive real number. -/
theorem inverse_power (hd : 550 ≤ d) (hσ : Cyclic σ) (T j : ℕ) (ha : 0 < a) :
    ∃ (K B q : ℕ) (A : ℝ), 0 < K ∧ 0 < A ∧
      ∀ (L : ℕ) (N : QubitChannel) (o : Queries σ L d),
      let n := (↑(L*L):ℝ)
      1 ≤ L → Access T j N o (n^(-a)) →
      A * (log n / n) ≤ gammaEff N → Sampled K B q N o (n^(-a)) := by
  let k := ⌈a⌉₊+1
  obtain ⟨K,B,q,Z,hK,hZ,H⟩ := polynomial hd hσ T j k (Nat.succ_pos _)
  refine ⟨K,B,q,Z*(1+a),hK,by positivity,?_⟩
  intro L N o n hL ho hr
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Nat.mul_pos hL hL
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hk : a ≤ (k:ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hi : 1 / n ^ (-a) ≤ n^k := by
    rw [rpow_neg hn'.le, one_div, inv_inv, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn hk
  apply H L N o (n^(-a)) hL (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr ha.le)) hi ho
  right
  change Z * log (n / n ^ (-a)) / n ≤ _
  rw [log_div hn'.ne' (by positivity), log_rpow hn']
  exact le_trans (le_of_eq (by ring)) hr

/-- The fixed-accuracy regime has a constant sufficient replacement
budget. Only finitely many small sizes may need a separate resource bound. -/
theorem fixed_accuracy (hd : 550 ≤ d) (hσ : Cyclic σ) (T j : ℕ)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (K B q : ℕ) (A : ℝ), 0 < K ∧ 0 < A ∧
      ∀ᶠ L : ℕ in atTop, ∀ (N : QubitChannel) (o : Queries σ L d),
      Access T j N o ε → A * (↑(L*L):ℝ)⁻¹ ≤ gammaEff N → Sampled K B q N o ε := by
  obtain ⟨K,B,q,Z,hK,hZ,H⟩ := polynomial hd hσ T j 1 le_rfl
  have hε : 1 < 2/ε := (lt_div_iff₀ he).mpr (by linarith)
  refine ⟨K,B,q,Z*log (2/ε),hK,mul_pos hZ (log_pos hε),?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈1/ε⌉₊] with L hL hL'
  intro N o ho hr
  have hn : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have h1 : 1/ε ≤ (↑(L*L):ℝ)^1 := by
    rw [pow_one]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (hL'.trans (Nat.le_mul_of_pos_right _ hL)))
  apply H L N o ε hL he he' h1 ho
  rw [← div_eq_mul_inv, div_le_iff₀ hn, mul_comm (gammaEff N)] at hr
  exact Or.inl hr

variable {N : ℕ → QubitChannel} {o : ∀ L, Queries σ L d}

/-- Eventual failure of polynomial samplers at inverse-power accuracy
implies the O(log n / n) upper bound on effective noise in the discussion.
Failure even for the single family implemented here suffices. -/
theorem necessary_inverse (hd : 550 ≤ d) (hσ : Cyclic σ) (ha : 0 < a)
    (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) ((↑(L*L):ℝ)^(-a)))
    (hfail : ∀ K B q : ℕ, ∀ᶠ L in atTop,
      ¬ Sampled K B q (N L) (o L) ((↑(L*L):ℝ)^(-a))) :
    (fun L => gammaEff (N L)) =O[atTop] (fun L : ℕ => log (↑(L*L):ℝ) / ↑(L*L)) := by
  obtain ⟨K,B,q,A,_,hA,h⟩ := inverse_power hd hσ T j ha
  apply IsBigO.of_bound A
  filter_upwards [eventually_ge_atTop 1, ho, hfail K B q] with L hL h₁ h₂
  have hr := lt_of_not_ge (mt (h L (N L) (o L) hL h₁) h₂)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Heterogeneous.channel_bounds (N L)).1.1]
  exact hr.le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le)

/-- If success at all large sizes is ruled out, the conclusion holds
along a cofinal sequence. This weaker hypothesis alone does not give
an eventual rate bound for an oscillating sequence of readout channels. -/
theorem necessary_frequently (hd : 550 ≤ d) (hσ : Cyclic σ) (ha : 0 < a)
    (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) ((↑(L*L):ℝ)^(-a)))
    (hfail : ∀ K B q : ℕ, ¬ ∀ᶠ L in atTop,
      Sampled K B q (N L) (o L) ((↑(L*L):ℝ)^(-a))) :
    ∃ A : ℝ, 0 < A ∧ ∃ᶠ L : ℕ in atTop,
      gammaEff (N L) < A * (log (↑(L*L):ℝ) / ↑(L*L)) := by
  obtain ⟨K,B,q,A,_,hA,h⟩ := inverse_power hd hσ T j ha
  refine ⟨A,hA,?_⟩
  by_contra hnot
  have hr := not_frequently.mp hnot
  apply hfail K B q
  filter_upwards [eventually_ge_atTop 1, ho, hr] with L hL h₁ h₂
  exact h L (N L) (o L) hL h₁ (le_of_not_gt h₂)

/-- For fixed positive mean error the analogous necessary upper bound
under eventual failure is O(1/n). -/
theorem necessary_fixed (hd : 550 ≤ d) (hσ : Cyclic σ)
    (he : 0 < ε) (he' : ε ≤ 1) (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) ε)
    (hfail : ∀ K B q : ℕ, ∀ᶠ L in atTop, ¬ Sampled K B q (N L) (o L) ε) :
    (fun L => gammaEff (N L)) =O[atTop] (fun L : ℕ => (↑(L*L):ℝ)⁻¹) := by
  obtain ⟨K,B,q,A,_,hA,h⟩ := fixed_accuracy hd hσ T j he he'
  apply IsBigO.of_bound A
  filter_upwards [h,ho,hfail K B q] with L hh h₁ h₂
  have hr := lt_of_not_ge (mt (hh (N L) (o L) h₁) h₂)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Heterogeneous.channel_bounds (N L)).1.1]
  exact hr.le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le)

end
end Paper.ReviewS8square
