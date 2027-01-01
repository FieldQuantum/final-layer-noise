import Paper.EffectServiceLog
import Paper.EffectTableCounter
import Paper.OracleInputFineCost

/-!
# Strip-dependent runtime of the product-effect service sampler

At either sufficient rate, all service calls, basis preprocessing and
public arithmetic can be absorbed in a polynomial in n. Only the strip
dimension contributes the additional exponential. The accuracy input
may include a fixed multiplier for a downstream estimator.
-/

set_option autoImplicit false
namespace Paper.EffectSampler.Service
open Real Paper.Circuit Paper.ChannelsConcrete Paper.CycleCircuit
open Paper.TensorCost Paper.CycleColumns
open Paper.EffectPrecision (RawEffect)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Sufficient)
open Paper.OracleInput (bits rows gateBits rows_le replyBudget bootWidth adaptCost adaptWidth
  serviceBound adapt_polynomial strip_exponent)

variable {σ : ℕ → Fin 4} {L d T j : ℕ} {γ ε Z : ℝ}
  {o : Service σ L d} {U : Gates σ L d} {M : Site L → QubitChannel}

def fixedCost (d K R T j n : ℕ) :=
  let A := serviceBound R T j n
  64*opCost ((R+d+K+17)*n) +
    (replyBudget A (R*n) d n + n*RawEffect.budget A (R*n)) +
    EffectOne.budget A (R*n)

def baseCost (d K R T j n : ℕ) :=
  fixedCost d K R T j n + 4*sampleBudget 0 n d (R*n) (R*n)

open PolynomialIn in
theorem base_polynomial (d K R T j : ℕ) :
    PolynomialIn (fun n _ => baseCost d K R T j n) := by
  have hr := (const R).mul sites
  have ha : PolynomialIn (fun n _ => serviceBound R T j n) :=
    (const T).mul (((sites.add hr).add (const 1)).pow j)
  have hu := (const 64).mul ((const 16384).mul
    ((((const (R+d+K+17)).mul sites).add (const 1)).pow 2))
  have hg := ha.add (adapt_polynomial ha (hr.add (const 1)))
  have hz := (((const 16).mul (const d)).mul sites).mul (hg.add hg)
  have he := sites.mul ((const 4).mul (ha.add (adapt_polynomial ha hr)))
  exact ((hu.add (hz.add he)).add (EffectOne.budget_polynomial ha hr)).add
    ((const 4).mul (sample d (const 0) hr hr))

theorem Model.invoke_tight (h : o.Model U M T j) (hσ : Cyclic σ) (hL : 1 ≤ L)
    (hd : 4 ≤ d) (K m : ℕ) (s : Tape L m) :
    let n := L*L
    let b := bits n (512*m)
    let r := gateBits L d (512*m)
    let D := stripDim L d (rows L K (512*m))
    (o.invoke K m s).2 ≤ 4*sampleBudget D L d r b + EffectOne.budget (allowance d T j n m) b := by
  by_cases hl : L = 1
  · subst L
    simp only [invoke,control_eq,params,h.codes_eq,decide_true,ite_true]
    exact (one_cost (h.supplied m).valid s _).trans (Nat.le_add_left _ _)
  simp only [invoke,control_eq,params,h.codes_eq,h.gates_eq,decide_eq_true_eq,if_neg hl]
  exact (EffectTableSampler.sample_total_cost hσ (by omega) hd
    (h.supplied m).valid (h.supplied m).answers (rows_le _ _ _) s).trans (Nat.le_add_right _ _)

theorem Model.time_split (h : o.Model U M T j) (hσ : Cyclic σ) (hL : 1 ≤ L)
    (hd : 4 ≤ d) (K m : ℕ) (s : Tape L m) :
    let n := L*L
    let A := allowance d T j n m
    let b := bits n (512*m)
    let r := gateBits L d (512*m)
    let D := stripDim L d (rows L K (512*m))
    o.time K m s ≤
      64*opCost (bootWidth L d K (512*m)) +
        (replyBudget A (r+10) d n + n*RawEffect.budget A b) +
        EffectOne.budget A b + 4*sampleBudget D L d r b := by
  simp only [time,control_eq,params]
  apply (Nat.add_le_add (control_tight L d K m).2 (Nat.add_le_add
    (Nat.add_le_add (h.gateTime_le m) (h.effectTime_le m)) (h.invoke_tight hσ hL hd K m s))).trans
  exact (show ∀ x y z t : ℕ, x+(y+(z+t)) ≤ x+y+t+z by intros; omega) _ _ _ _

private theorem factor_strip (d K R T j n D : ℕ) :
    fixedCost d K R T j n + 4*sampleBudget D n d (R*n) (R*n) ≤
      baseCost d K R T j n * (D+1)^2 := by
  rw [baseCost,add_mul]
  apply Nat.add_le_add
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · unfold sampleBudget
    exact le_of_eq (by ring)

theorem Model.rate_time (h : o.Model U M T j) (hσ : Cyclic σ) (hL : 1 ≤ L)
    (hd : 4 ≤ d) (hZ : 0 < Z) (he : 0 < ε) (he' : ε ≤ 1) (hg : γ ≤ 1)
    (hr : Sufficient Z (L*L) γ ε) (K a : ℕ) (s : Tape L (a*⌈1/ε⌉₊)) :
    let m := a*⌈1/ε⌉₊
    let n := L*L
    let R := linearFactor d a Z
    let D := stripDim L d (rows L K (512*m))
    o.time K m s ≤ baseCost d K R T j n * (D+1)^2 := by
  intro m n R D
  have hn : L ≤ n := Nat.le_mul_of_pos_right L hL
  have hq : request d n m ≤ R*n := request_linear d a hZ (Nat.mul_pos hL hL) he he' hg hr
  have hw : bootWidth L d K (512*m) ≤ (R+d+K+17)*n := boot_linear d K a hZ hL he he' hg hr
  have ha : allowance d T j n m ≤ serviceBound R T j n := by
    unfold allowance serviceBound
    gcongr
  have hb : bits n (512*m) ≤ R*n := (Nat.le_succ _).trans ((effect_request d n m).trans hq)
  have hh : gateBits L d (512*m)+10+2 ≤ R*n := hq
  have h1 : gateBits L d (512*m)+10 ≤ R*n := by omega
  have h2 : gateBits L d (512*m) ≤ R*n := by omega
  apply (h.time_split hσ hL hd K m s).trans
  apply le_trans _ (factor_strip d K R T j n D)
  unfold fixedCost replyBudget RawEffect.budget EffectOne.budget adaptCost adaptWidth
    opCost sampleBudget width
  dsimp only
  gcongr

/-- The coefficient and exponent are chosen before the grid, cyclic
permutation, exact input, answering strategy, accuracy and random tape. -/
theorem methods (d K a T j : ℕ) (hd : 4 ≤ d) (hZ : 0 < Z) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ →
      ∀ (L : ℕ) (γ ε : ℝ) (U : Gates σ L d) (M : Site L → QubitChannel)
        (o : Service σ L d), 1 ≤ L → 0 < ε → ε ≤ 1 → γ ≤ 1 →
        Sufficient Z (L*L) γ ε → o.Model U M T j →
      let m := a*⌈1/ε⌉₊
      let n := L*L
      let w := rows L K (512*m)
      request d n m ≤ linearFactor d a Z * n ∧
      (w:ℝ) ≤ 4*K*(2+log ((n:ℝ)/ε)/log 2 + extra a) ∧
      ∀ s : Tape L m, o.time K m s ≤ B*(n+1)^q*2^(4*(d+1)*(w+2*d+1)) := by
  obtain ⟨B,q,hc⟩ := base_polynomial d K (linearFactor d a Z) T j
  refine ⟨B*4,q,?_⟩
  intro σ hσ L γ ε U M o hL he he' hg hr ho m n w
  refine ⟨request_linear d a hZ (Nat.mul_pos hL hL) he he' hg hr,
    rows_log hL K a he he',fun s => ?_⟩
  apply (ho.rate_time hσ hL hd hZ he he' hg hr K a s).trans
  have hp := hc n 0
  rw [Nat.add_zero] at hp
  exact (Nat.mul_le_mul hp (strip_exponent L d w)).trans (le_of_eq (by ring))

end Paper.EffectSampler.Service
