import Paper.RouteQuantifiersLimits
import Paper.SquareFar

/-!
# The distinction between subsequence and eventual rate bounds

A valid depolarizing rate can vanish while alternating between zero
and 1/L on square grids. This example tests a scalar inference about
rates. No computational lower bound for the noiseless sizes is assumed
or proved.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers
open Real Filter Topology Asymptotics
open Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewS8square (Queries Access Sampled)
noncomputable section

def alternatingRate (L : ℕ) : ℝ := if L % 2 = 0 then 0 else (L:ℝ)⁻¹

private theorem alternating_bounds (L : ℕ) :
    0 ≤ alternatingRate L ∧ alternatingRate L ≤ 1 ∧ alternatingRate L ≤ (L:ℝ)⁻¹ := by
  unfold alternatingRate
  split
  · exact ⟨le_rfl,zero_le_one,by positivity⟩
  · have hL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact ⟨by positivity,inv_le_one_of_one_le₀ hL,le_rfl⟩

def alternatingChannel (L : ℕ) : QubitChannel :=
  depolarizingChannel (alternatingRate L) (alternating_bounds L).1 (alternating_bounds L).2.1

theorem alternating_effective (L : ℕ) :
    gammaEff (alternatingChannel L) = alternatingRate L :=
  (table1_depolarizing (alternating_bounds L).1 (alternating_bounds L).2.1).1

private theorem scaled_log_zero :
    Tendsto (fun L : ℕ => logScale L * L) atTop (𝓝 0) := by
  have ht := SquareFar.log_over_n.const_mul 2
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hp : (0:ℝ) < L := Nat.cast_pos.mpr hL
  rw [logScale,size,Nat.cast_mul,log_mul hp.ne' hp.ne']
  field_simp
  ring

/-- Even the strict subsequence bound for every positive coefficient
together with a vanishing rate cannot yield an eventual big-O bound. -/
theorem oscillating_rates :
    Tendsto (fun L => gammaEff (alternatingChannel L)) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 < c → ∃ᶠ L in atTop, gammaEff (alternatingChannel L) < c * logScale L) ∧
      ¬ (fun L => gammaEff (alternatingChannel L)) =O[atTop] logScale := by
  simp only [alternating_effective]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    (fun L => (alternating_bounds L).1) (fun L => (alternating_bounds L).2.2),?_,?_⟩
  · intro c hc
    refine frequently_atTop.mpr ?_
    intro m
    let L := 2*m+2
    have he : L % 2 = 0 := by unfold L; omega
    have hL : 2 ≤ L := by unfold L; omega
    have hn : 1 < size L := by
      unfold size
      exact_mod_cast (show 1 < L*L by nlinarith)
    refine ⟨L,by omega,?_⟩
    rw [alternatingRate,if_pos he,logScale]
    exact mul_pos hc (div_pos (log_pos hn) (zero_lt_one.trans hn))
  · intro h
    obtain ⟨c,hc⟩ := h.bound
    have ht := (scaled_log_zero.const_mul c).eventually_lt_const (by simp : c*0 < 1)
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hc.and ht)
    let L := 2*m+1
    have he : L % 2 ≠ 0 := by unfold L; omega
    have hL : 1 ≤ L := by unfold L; omega
    have hp : (0:ℝ) < L := Nat.cast_pos.mpr hL
    have hn := size_ge_one hL
    have hg : 0 ≤ logScale L := div_nonneg (log_nonneg hn) (zero_le_one.trans hn)
    obtain ⟨hu,hv⟩ := hm L (by omega)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (alternating_bounds L).1,
      abs_of_nonneg hg,alternatingRate,if_neg he] at hu
    have hb := mul_le_mul_of_nonneg_right hu hp.le
    rw [inv_mul_cancel₀ hp.ne',mul_assoc] at hb
    exact not_lt_of_ge hb hv

/-- One regular dyadic service can be used at all accuracies. This
is a consistency witness for the input assumption, independent of any
algorithm for producing digits of arbitrary real numbers. -/
theorem common_access (σ : ℕ → Fin 4) (d : ℕ) (N : ℕ → QubitChannel) :
    ∃ o : ∀ L, Queries σ L d, ∀ L ε, Access 16 1 (N L) (o L) ε := by
  choose o a ho ha hm using fun L : ℕ =>
    EffectSampler.Service.exists_regular σ d (L := L) (fun _ => N L)
  exact ⟨o,fun L ε => ⟨ho L,hm L,a L ⌈1/ε⌉₊,fun S => ha L S _⟩⟩

/-- Along one common sequence of sizes the implemented sampler can
reach every fixed inverse power on the same regular service. -/
theorem oscillating_success {σ : ℕ → Fin 4} {d : ℕ} (hd : 550 ≤ d) (hσ : Cyclic σ) :
    ∃ o : ∀ L, Queries σ L d,
      (∀ L ε, Access 16 1 (alternatingChannel L) (o L) ε) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a : ℝ, 0 < a → ∃ K B q : ℕ, 0 < K ∧
        ∀ᶠ i in atTop, Sampled K B q (alternatingChannel (s i)) (o (s i))
          (size (s i) ^ (-a)) := by
  obtain ⟨o,ho⟩ := common_access σ d alternatingChannel
  exact ⟨o,ho,all_powers_subsequence (o := o) (T := 16) (j := 1) hd hσ
    (fun _ _ => Eventually.of_forall fun L => ho L _) oscillating_rates.2.2⟩

end
end Paper.RouteQuantifiers
