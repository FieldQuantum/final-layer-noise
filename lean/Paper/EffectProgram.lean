import Paper.EffectMean
import Paper.RotationTableCyclePolynomial
import Paper.EffectOne
import Paper.EffectTableSamplerPolynomial

/-!
# Binary sampler for arbitrary product effects and dyadic gate inputs

The true matrices are confined to the specification. The finite program
takes signed binary words for four effect components per site, real and
imaginary gate entries, and two independent arrays of random words.
-/
set_option autoImplicit false
namespace Paper.EffectSampler
open Real Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.Heterogeneous
open Paper.EffectPrecision Paper.CycleCircuit
open Paper.ReadoutSeeds (Seed Table)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (Label)
open Paper.OracleInput (bits gateBits rows)

open MeasureTheory
open Paper.CyclePrecision (Ensemble Raw Input Answers)
open Paper.SpecialUnitary (embed productHaar measurable_embed)
open Paper.OracleInput (WidthConstant)
variable {σ : ℕ → Fin 4} {L d b w r K m A : ℕ} {H : Site L → Code}
  {M : Site L → QubitChannel} {U : Gates σ L d} {ε C c : ℝ}
open Paper.OracleInput (EncodedCode ValidCode gateReply rows_le setupBudget replyCost)
open Paper.EffectTableSampler (sample)

abbrev Effects (L : ℕ) := Site L → RawEffect
abbrev Tape (L m : ℕ) := Seed L (bits (L*L) (512*m))

structure Supplied (U : Gates σ L d) (M : Site L → QubitChannel) (A m : ℕ)
    (z : Raw σ L d) (a : Effects L) : Prop where
  gates : ∀ k, ValidCode (gateBits L d (512*m) + 10 + 2) (U k) (z k)
  words : ∀ k, EncodedCode A (z k)
  effects : ∀ i, RawEffect.Answers (bits (L*L) (512*m)+1) (M i) (a i)
  sizes : ∀ i, RawEffect.Encodes A (a i)

def gateData (A m : ℕ) (z : Raw σ L d) : Input σ L d :=
  fun k => gateReply A (gateBits L d (512*m)+10) (z k)

def measurements (A m : ℕ) (a : Effects L) : Site L → Code :=
  fun i => (RawEffect.read A (bits (L*L) (512*m)) (a i)).1

variable {z : Raw σ L d} {a : Effects L}

theorem Supplied.valid (h : Supplied U M A m z a) (i : Site L) :
    (measurements A m a i).Valid (M i) (bits (L*L) (512*m)) :=
  RawEffect.read_valid (h.sizes i) (h.effects i)

theorem Supplied.answers (h : Supplied U M A m z a) :
    Answers U (gateBits L d (512*m)+10) (gateData A m z) :=
  fun k => (h.gates k).gateReply_close (h.words k)

def assembly (A K m : ℕ) (z : Raw σ L d) (a : Effects L) (s : Tape L m) :
    (Site L → Bool) × ℕ :=
  let q := sample (gateBits L d (512*m)) (rows L K (512*m))
    (measurements A m a) (gateData A m z) s
  let costs := replyCost A (gateBits L d (512*m)+10) z +
    ∑ i, (RawEffect.read A (bits (L*L) (512*m)) (a i)).2
  (q.1, costs + q.2)

def singleton (h : L = 1) (A m : ℕ) (a : Effects L) (s : Tape L m) :
    (Site L → Bool) × ℕ :=
  (h.symm ▸ EffectOne.machine A (bits (1*1) (512*m)) (h ▸ a) (h ▸ s))

/-- The size-one case only needs the probability of obtaining zero.
This branch also avoids asking for a nonexistent incident gate. -/
def program (A K m : ℕ) (z : Raw σ L d) (a : Effects L) (s : Tape L m) :
    (Site L → Bool) × ℕ :=
  let y := if h : L = 1 then singleton h A m a s
    else assembly A K m z a s
  (y.1,setupBudget d K A (L*L) (512*m) + y.2)

/-- Exact counting measure over the complete fixed-length seed. -/
noncomputable def law (A K m : ℕ) (z : Raw σ L d) (a : Effects L) : Samples L :=
  LabelWords.empirical (fun s => (program A K m z a s).1)

theorem count_law (A K m : ℕ) (z : Raw σ L d) (a : Effects L) (x : Site L → Bool) :
    law A K m z a x =
    ((univ.filter fun s : Tape L m => (program A K m z a s).1 = x).card : ℝ) /
      (2:ℝ)^OracleInput.randomBits (L*L) (512*m) := by
  unfold law LabelWords.empirical Tape
  rw [OracleInput.seed_size]
  norm_cast

theorem program_tv [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (h : Supplied U M A m z a) (K : ℕ) :
    tv (hybridNoisyBorn M (state σ L d U)) (law A K m z a) ≤
      retainedTV σ L d (rows L K (512*m)) (common M)
        (shift hσ hL hd (measurements A m a) * U) +
          ↑(L*L)*(140 / (2:ℝ)^bits (L*L) (512*m)) := by
  have ht : L ≠ 1 := by omega
  have hw := rows_le L K (512*m)
  obtain ⟨ha,hc,_⟩ := CycleEffectTable.machine_complete hσ hL hd h.valid h.answers
  simp only [law,program,dif_neg ht,assembly,
    EffectTableSampler.sample_eq hσ hL hd h.valid h.answers hw]
  exact table_tv hσ hL hd h.valid ha hc _

theorem singleton_tv {U : Gates σ 1 d} {M : Site 1 → QubitChannel}
    {z : Raw σ 1 d} {a : Effects 1} (h : Supplied U M A m z a) (K : ℕ) :
    tv (hybridNoisyBorn M (state σ 1 d U)) (law A K m z a) ≤
      140 / (2:ℝ)^bits 1 (512*m) :=
  by
    simp only [law,program,dif_pos rfl,singleton]
    have hh := EffectOne.machine_tv U h.sizes h.effects
    unfold EffectOne.law at hh
    exact hh

theorem law_measurable {f : Ensemble σ L d → Raw σ L d} (hf : Measurable f)
    (A K m : ℕ) (a : Effects L) (x : Site L → Bool) :
    Measurable (fun S => law A K m (f S) a x) :=
  (measurable_of_countable (fun z => law A K m z a x)).comp hf

/-- A single family of measurable oracle calls at integer precisions,
with a fixed choice of local effect replies independent of the circuit. -/
theorem program_mean [Nonempty (Site L)] {f : Ensemble σ L d → Raw σ L d}
    (hσ : Cyclic σ) (hd : 4 ≤ d) (h : GroupAssembly.Scale σ d C c)
    (hK : WidthConstant C c K) (hL : 1 ≤ L) (hε : 0 < ε) (hm : 1 ≤ ε*m)
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*common M)
    (hf : Measurable f) (hs : ∀ S, Supplied (embed S) M A m (f S) a) :
    Integrable (fun S => tv (target M S) (law A K m (f S) a)) (productHaar (Index σ L d)) ∧
      (∫ S, tv (target M S) (law A K m (f S) a) ∂productHaar (Index σ L d)) ≤ ε := by
  have hq := law_measurable hf A K m a
  by_cases hl : L = 1
  · subst L
    refine actual_mean (G := fun _ => ε) (integrable_const _) (by simp) hq (fun S => ?_)
    refine (singleton_tv (hs S) K).trans ?_
    have hb := finite_budget 1 hε hm
    simp only [Nat.cast_one, one_mul] at hb
    linarith
  have hL' : 2 ≤ L := by omega
  obtain ⟨hi,he⟩ := envelope_mean h hK hL (common_bounds M) hε hm (hr.resolve_left hl)
    (shift hσ hL' hd (measurements A m a))
  exact actual_mean hi he hq (fun S => program_tv hσ hL' hd (hs S) K)

end Paper.EffectSampler
