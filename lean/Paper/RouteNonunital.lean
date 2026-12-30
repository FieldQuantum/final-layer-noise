import Paper.BlochRateAsymptotic
import Paper.ReviewBlockorderReadout
import Paper.ReviewS8square

/-!
# The readout corollary for linear qubit channels

The rate is computed from the channel's output effect. The Kraus witness
used by the finite-size proof is allowed to change at every size. To use
the eventual assertion of S5, we obtain a positive lower bound before
choosing the size, matching order or output basis.
-/

set_option autoImplicit false
namespace Paper.RouteNonunital
open Filter Asymptotics Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.BasisTrace (rotateChannel rotated)
open Paper.ArticleWindow (cutoff)
open Paper.OracleInput (randomBits rows)
open Paper.EffectSampler (Tape)
noncomputable section

variable {Φ : QMap} {d : ℕ}

/-- The full complex trace identity fixes the order of the two indices
in the effect. It holds even before restricting to density matrices. -/
theorem output_trace (Φ : QMap) (ρ : Mat Qubit) :
    (outputEffect Φ * ρ).trace = Φ ρ 0 0 := by
  rw [Matrix.trace_mul_comm]
  conv_rhs => rw [elementary_expand ρ]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,outputEffect,Matrix.of_apply,
    map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem hermitian (h : CPTP Φ) : (outputEffect Φ).IsHermitian := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff _).mp h
  rw [action_effect]
  exact effect0_isHermitian N

/-- The S5 spectral definition uses only responses of the linear map
to the four matrix units. -/
def effective (h : CPTP Φ) : ℝ :=
  let e := (hermitian h).eigenvalues
  1 - (max (e 0) (e 1) - min (e 0) (e 1))

theorem effective_eq (h : CPTP Φ) {N : QubitChannel} (ha : action N = Φ) :
    effective h = gammaEff N := by
  have same {A B : Mat Qubit} (ha : A.IsHermitian) (hb : B.IsHermitian) (e : A = B) :
      ha.eigenvalues = hb.eigenvalues := by subst B; rfl
  have he : outputEffect Φ = effect0 N := by rw [← ha,action_effect]
  unfold effective
  rw [same (hermitian h) (effect0_isHermitian N) he]
  rfl

theorem noise_content (h : CPTP Φ) :
    IsGreatest {g : ℝ | ∃ q,
      NoiseContent.IndependentPart (fun ρ => (Φ ρ 0 0).re) g q} (effective h) := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff _).mp h
  rw [effective_eq h (N := N) rfl]
  exact NoiseContent.noise_content N

/-- The S7 bound evaluated on the image of the maximally mixed state. -/
def lowerBound (Φ : QMap) : ℝ :=
  let t := fun i => (sigma i * Φ (((1/2 : ℝ) : ℂ) • (1 : Mat Qubit))).trace.re
  1 - Real.sqrt (1 - normSq3 t)

theorem lowerBound_eq {N : QubitChannel} (he : action N = Φ) :
    lowerBound Φ = Article.uniformRate N := by subst Φ; rfl

/-- The lower bound is uniform over every Kraus presentation of one
fixed map and every physical output basis. -/
theorem basis_bound (h : CPTP Φ) (hn : Φ 1 ≠ 1) :
    0 < lowerBound Φ ∧ lowerBound Φ ≤ effective h ∧
      ∀ N : QubitChannel, action N = Φ → ∀ V : Gate Qubit,
        lowerBound Φ ≤ gammaEff (rotateChannel N V) := by
  obtain ⟨M,_,rfl⟩ := (cptp_iff _).mp h
  have hp := (BlochRate.nonunital_all_bases M hn).1
  rw [effective_eq h (N := M) rfl]
  refine ⟨hp,(bloch_contraction_and_S55 M).2,?_⟩
  intro N he V
  have hn' : action N 1 ≠ 1 := by rw [he]; exact hn
  have hb := (BlochRate.nonunital_all_bases N hn').2
  rw [lowerBound_eq he]
  refine hb.trans (ciInf_le ?_ V)
  exact ⟨0,by rintro y ⟨x,rfl⟩; exact (Heterogeneous.channel_bounds _).1.1⟩

/-- A different basis and a different Kraus presentation at every site
are allowed when taking the minimum in S7. -/
theorem product_bound (h : CPTP Φ) (hn : Φ 1 ≠ 1) {L : ℕ} [Nonempty (Site L)]
    (N : Site L → QubitChannel) (ha : ∀ i, action (N i) = Φ) (V : Site L → Gate Qubit) :
    0 < lowerBound Φ ∧ lowerBound Φ ≤ EffectSampler.common (rotated N V) := by
  obtain ⟨hp,_,hb⟩ := basis_bound h hn
  exact ⟨hp,Finset.le_inf' _ _ (fun i _ => hb (N i) (ha i) (V i))⟩

/-- Mean TV and charged time for the supplied S1 ceiling and for the
integer width computed from the reciprocal accuracy request. -/
def AtWidths (Φ : QMap) (L d K T j B q : ℕ) (C c ε : ℝ) : Prop :=
  ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    Accurate Φ σ L d K T j B q (cutoff L C c ε) ε ∧
    Accurate Φ σ L d K T j B q (rows L K (512*⌈1/ε⌉₊)) ε

/-- The channel may vary with the size. Either sufficient rate in S1
or in the main text gives a guarantee for the same program. -/
theorem readout (hd : 550 ≤ d) :
    ∃ (C c Z : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < Z ∧ 0 < K ∧
    ∀ T j, ∃ B q : ℕ, ∀ L : ℕ, 1 ≤ L → ∀ (Φ : QMap) (h : CPTP Φ) (ε : ℝ),
      0 < ε → ε ≤ 1 →
      (L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*effective h ∨
        Z * log (↑(L*L)/ε) / ↑(L*L) ≤ effective h) →
      AtWidths Φ L d K T j B q C c ε := by
  obtain ⟨C,c,K,hC,hc,hK,H⟩ := channel hd
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  refine ⟨C,c,Z,K,hC,hc,hZ,hK,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := H T j
  refine ⟨B,q,?_⟩
  intro L hL Φ h ε he hu hr σ hσ
  obtain ⟨N,ha,_,_,_,hs⟩ := hp hσ hL Φ h
  apply hs he hu
  rw [← effective_eq h ha]
  rcases hr with hl | hs | hm
  · exact Or.inl hl
  · exact Or.inr hs
  exact (CyclePrecision.rate_of_sufficient hZ hL he (Or.inr hm)).imp_right
    ((hz ε he hu).trans ·)

/-- For a fixed nonunital map the S1 count threshold holds eventually
whenever the logarithm of inverse accuracy is sublinear. A single
starting size covers all maps with the same positive lower bound. -/
theorem subexponential (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
    ∀ T j, ∃ B q : ℕ, ∀ (Φ : QMap) (h : CPTP Φ), Φ 1 ≠ 1 →
    let r := lowerBound Φ
    0 < r ∧ r ≤ effective h ∧
      (∀ N : QubitChannel, action N = Φ → ∀ V : Gate Qubit,
        r ≤ gammaEff (rotateChannel N V)) ∧
      ∀ ε : ℕ → ℝ, (∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1) →
      (fun n => log (1/ε n)) =o[atTop] (fun n : ℕ => (n:ℝ)) →
      ∀ᶠ L : ℕ in atTop,
        let δ := ε (L*L)
        log (4*C/δ)/c ≤ ↑(L*L)*r ∧
        ∀ (Ψ : QMap) (hΨ : CPTP Ψ), r ≤ effective hΨ → AtWidths Ψ L d K T j B q C c δ := by
  obtain ⟨C,c,_,K,hC,hc,_,hK,H⟩ := readout hd
  refine ⟨C,c,K,hC,hc,hK,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := H T j
  refine ⟨B,q,fun Φ h hn => ?_⟩
  obtain ⟨hr,hg,hv⟩ := basis_bound h hn
  intro r
  refine ⟨hr,hg,hv,fun ε he hs => ?_⟩
  have ht := BlochRate.threshold_limit (zero_lt_one.trans_le hC) c (he.mono fun _ h => h.1) hs
  have hl : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  filter_upwards [eventually_ge_atTop 1,hl.eventually he,
    hl.eventually (ht.eventually_le_const hr)] with L hL he' hδ
  intro δ
  have hn : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have hb : log (4*C/δ)/c ≤ ↑(L*L)*r := by
    rw [mul_comm _ r]
    exact (div_le_iff₀ hn).mp hδ
  exact ⟨hb,fun Ψ hΨ hh => hp L hL Ψ hΨ δ he'.1 he'.2 (Or.inr (Or.inl
    (hb.trans (mul_le_mul_of_nonneg_left hh hn.le))))⟩

theorem log_inverse_power (a : ℝ) :
    (fun n : ℕ => log (1 / (n:ℝ)^(-a))) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_left a
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Function.comp_apply,one_div,log_inv,log_rpow hp,neg_mul,neg_neg]

/-- Eliminate the accuracy parameter from the time and random-bit
bounds for any fixed positive real exponent. The polynomial is chosen
before the channel. The starting side length may depend on the channel. -/
theorem inverse_power (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
    ∀ T j, ∃ B q : ℕ, ∀ a : ℝ, 0 < a → ∃ b p : ℕ,
    ∀ (Φ : QMap), CPTP Φ → Φ 1 ≠ 1 → ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let ε := (n:ℝ)^(-a)
      let m := ⌈1/ε⌉₊
      Fintype.card (Tape L m) = 2 ^ randomBits n (512*m) ∧
      randomBits n (512*m) ≤ b*n^p ∧ (B:ℝ)*((n:ℝ)+2/ε+1)^q ≤ ↑(b*n^p) ∧
      AtWidths Φ L d K T j B q C c ε ∧
      ∀ N : QubitChannel, action N = Φ → ∀ V : Gate Qubit,
        AtWidths (action (rotateChannel N V)) L d K T j B q C c ε := by
  obtain ⟨C,c,K,hC,hc,hK,H⟩ := subexponential hd
  refine ⟨C,c,K,hC,hc,hK,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := H T j
  refine ⟨B,q,fun a ha => ?_⟩
  let k := ⌈a⌉₊ + 1
  obtain ⟨b,p,hb⟩ := ReviewS8square.resource_bound B q k (Nat.succ_pos _)
  refine ⟨b,p,fun Φ h hn => ?_⟩
  obtain ⟨_,hr,hv,hs⟩ := hp Φ h hn
  have he (n : ℕ) (hn : 1 ≤ n) : 0 < (n:ℝ)^(-a) ∧ (n:ℝ)^(-a) ≤ 1 := by
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _,
      rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr ha.le)⟩
  have he' := (eventually_ge_atTop (1:ℕ)).mono he
  filter_upwards [eventually_ge_atTop 1,hs _ he' (log_inverse_power a)] with L hL hδ
  intro n ε m
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : a ≤ (k:ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hi : 1/ε ≤ (n:ℝ)^k := by
    unfold ε
    rw [rpow_neg (zero_le_one.trans hn'),one_div,inv_inv,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn' hk
  obtain ⟨hf,ht⟩ := hb n ε hn (he n hn).1 (he n hn).2 hi
  refine ⟨OracleInput.seed_size _ _,hf,ht,hδ.2 Φ h hr,?_⟩
  intro N ha V
  apply hδ.2 _ (action_cptp _)
  rw [effective_eq (action_cptp _) rfl]
  exact hv N ha V

end
end Paper.RouteNonunital
