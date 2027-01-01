import Paper.SingleQubit
import Paper.EffectRaw
import Paper.LabelWordsCore
import Paper.CycleColumnsPolynomial

/-!
# The one-site physical sampler

Every matching on a one-site lattice is empty. One real reply for the
top-left effect entry therefore suffices, even for an arbitrary channel.
The implementation uses the first word of the full two-array input.
The reply length bound A also pays for obtaining the reply.
-/

set_option autoImplicit false
namespace Paper.EffectOne
open FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.EffectPrecision Paper.CycleColumns
open Paper.ReadoutSeeds (Seed Words)
open Paper.OracleInput (adapt adapt_spec adaptCost quantize bits)
open Paper.LabelWords (empirical empirical_equiv empirical_fst)

variable {σ : ℕ → Fin 4} {d A b : ℕ}
  {M : Site 1 → QubitChannel} {H : Site 1 → RawEffect}

theorem empty_edges (σ : ℕ → Fin 4) (d : ℕ) : edges σ 1 d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact (edges_proper he).1 (Subsingleton.elim _ _)

theorem state_eq (U : Gates σ 1 d) : state σ 1 d U = ketZero (Site 1) := by
  have aux (es : List (Site 1 × Site 1)) (he : es = [])
      (V : Fin es.length → Gate EdgeSpace) :
      applyGateList (zipGates es V) (ketZero (Site 1)) = ketZero (Site 1) := by
    subst es
    rfl
  exact aux _ (empty_edges σ d) U

/-- A nonnegative threshold larger than every word gives the same decision
as clipping it to the word-space size. This avoids constructing a power. -/
def machine (A b : ℕ) (H : Site 1 → RawEffect) (seed : Seed 1 b) :
    (Site 1 → Bool) × ℕ :=
  let t := adapt A b (H (0,0)).tl
  let u := TensorCost.Bit.le (b+2) t.1.toNat (seed.1 (0,0)).val
  (fun _ => u.1, A + t.2 + u.2 + 64*(b+3))

def budget (A b : ℕ) := A + adaptCost A b + 96*(b+3)

theorem machine_spec (hE : ∀ i, RawEffect.Encodes A (H i))
    (hH : ∀ i, RawEffect.Answers (b+1) (M i) (H i)) (seed : Seed 1 b) :
    (machine A b H seed).1 =
      SingleQubit.sample b (quantize b (H (0,0)).tl) (seed.1 (0,0)) ∧
    (machine A b H seed).2 ≤ budget A b := by
  obtain ⟨ha,ca⟩ := adapt_spec (hE (0,0)).1 b
  have hw : (quantize b (H (0,0)).tl).natAbs < 2^(b+2) := (hH (0,0)).valid.width.1
  have hc := (seed.1 (0,0)).isLt
  have hd := hc.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ b+2 by omega))
  obtain ⟨he,ce⟩ := TensorCost.Bit.le_spec
    (show (quantize b (H (0,0)).tl).toNat < 2^(b+2) by omega) hd
  simp only [machine, ha, he, budget]
  constructor
  · funext i
    simp only [SingleQubit.sample, SingleQubit.threshold, min_le_iff, not_le.mpr hc, or_false]
  · omega

theorem machine_cost (hE : ∀ i, RawEffect.Encodes A (H i))
    (hH : ∀ i, RawEffect.Answers (b+1) (M i) (H i)) (seed : Seed 1 b) :
    (machine A b H seed).2 ≤ budget A b :=
  (machine_spec hE hH seed).2

noncomputable def law (A b : ℕ) (H : Site 1 → RawEffect) :=
  empirical (fun seed : Seed 1 b => (machine A b H seed).1)

local instance : Unique (Site 1) where
  default := (0,0)
  uniq _ := Subsingleton.elim _ _

theorem law_eq (hE : ∀ i, RawEffect.Encodes A (H i))
    (hH : ∀ i, RawEffect.Answers (b+1) (M i) (H i)) :
    law A b H = SingleQubit.law b (quantize b (H (0,0)).tl) := by
  let a := quantize b (H (0,0)).tl
  unfold law
  simp only [fun seed => (machine_spec hE hH seed).1]
  refine (empirical_fst (Y := Words 1 b) (fun v : Words 1 b =>
    SingleQubit.sample b a (v (0,0)))).trans ?_
  refine (empirical_equiv (SingleQubit.sample b a)
    (Equiv.funUnique (Site 1) (Fin (2^b)))).trans ?_
  funext y
  simp only [empirical, SingleQubit.law, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem machine_tv_sharp (U : Gates σ 1 d) (hE : ∀ i, RawEffect.Encodes A (H i))
    (hH : ∀ i, RawEffect.Answers (b+1) (M i) (H i)) :
    tv (hybridNoisyBorn M (state σ 1 d U)) (law A b H) ≤ 1 / (2:ℝ)^b := by
  let V : FinitePrecision.Gates 1 0 := fun j => Fin.elim0 j
  have he : hybridNoisyBorn M (state σ 1 d U) =
      noisyBorn (M (0,0)) (circuitState 1 0 V) := by
    rw [state_eq, SingleQubit.state_eq, ← hybridNoisyBorn_const]
    exact congrArg (fun N => hybridNoisyBorn N (ketZero (Site 1)))
      (funext fun i => congrArg M (Subsingleton.elim i (0,0)))
  rw [he, law_eq hE hH]
  exact SingleQubit.tv_le _ V b _ (hH (0,0)).1.quantized

theorem machine_tv (U : Gates σ 1 d) (hE : ∀ i, RawEffect.Encodes A (H i))
    (hH : ∀ i, RawEffect.Answers (b+1) (M i) (H i)) :
    tv (hybridNoisyBorn M (state σ 1 d U)) (law A b H) ≤ 140 / (2:ℝ)^b :=
  (machine_tv_sharp U hE hH).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem budget_polynomial {P B : ℕ → ℕ → ℕ} (hP : PolynomialIn P) (hB : PolynomialIn B) :
    PolynomialIn (fun n m => budget (P n m) (B n m)) := by
  open PolynomialIn in
  exact (hP.add ((const 16384).mul
    ((((hB.add hP).add (const 6)).add (const 1)).pow 2))).add
      ((const 96).mul (hB.add (const 3)))

end Paper.EffectOne
