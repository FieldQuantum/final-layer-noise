import Paper.EffectServiceInput
import Paper.EffectServiceSetup

/-!
# Executable service sampler for heterogeneous binary effects

The sampler uses the actual lengths of each of the returned words.
The gate and effect accuracy requests, random tape and program are
independent of the constants in the running-time guarantee. Every call
and every conversion is charged once as its code is placed in the cache.
-/

set_option autoImplicit false
namespace Paper.EffectSampler.Service
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.CycleCircuit Paper.EffectPrecision
open Paper.DepthGeometry (Cyclic)
open Paper.ReadoutSeeds (Seed)
open Paper.OracleInput (bits gateBits rows EncodedCode)
open Paper.EffectTableSampler (sample costAt)

variable {σ : ℕ → Fin 4} {L d m A T j b : ℕ} {U : Gates σ L d}
  {M : Site L → QubitChannel} {o : Service σ L d}

def one (w : ℕ) (H : Site L → Code) (s : Seed L b) : (Site L → Bool) × ℕ :=
  let t := fun i => TensorCost.Bit.le (w+2) (H i).a.toNat (s.1 i).val
  (fun i => (t i).1,∑ i, ((t i).2 + 64*(w+3)))

theorem one_cost {H : Site 1 → Code} {N : Site 1 → QubitChannel}
    (hh : ∀ i, (H i).Valid (N i) b) (s : Seed 1 b) (A : ℕ) :
    (one b H s).2 ≤ EffectOne.budget A b := by
  have hc (i : Site 1) :
      (TensorCost.Bit.le (b+2) (H i).a.toNat (s.1 i).val).2 + 64*(b+3) ≤ 96*(b+3) := by
    have ha := (hh i).width.1
    have hs := (s.1 i).isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ b+2 by omega))
    have ht := (TensorCost.Bit.le_spec (show (H i).a.toNat < 2^(b+2) by omega) hs).2
    omega
  unfold one
  apply (sum_le_sum (s := univ) fun i _ => hc i).trans
  simp [Site,EffectOne.budget]

/-- Read the integer codes at the requested precisions, then use either
the one-site comparator or the rotated gate and five-label sampler. -/
def invoke (o : Service σ L d) (K m : ℕ) (s : Tape L m) : (Site L → Bool) × ℕ :=
  let q := (control L d K m).1
  let H := o.codes q.b q.effectRequest
  if q.single then one q.b H s
  else sample q.r q.history H (o.gates q.gateRound q.gateRequest) s

def draw (o : Service σ L d) (K m : ℕ) (s : Tape L m) : Site L → Bool :=
  (o.invoke K m s).1

def time (o : Service σ L d) (K m : ℕ) (s : Tape L m) : ℕ :=
  let u := control L d K m
  let q := u.1
  u.2 + ((o.gateTime q.gateRound q.gateRequest + o.effectTime q.b q.effectRequest) +
    (o.invoke K m s).2)

noncomputable def distribution (o : Service σ L d) (K m : ℕ) : Samples L :=
  LabelWords.empirical (o.draw K m)

theorem Model.draw_eq (h : o.Model U M T j) (K m : ℕ) (s : Tape L m) :
    o.draw K m s =
      (program (allowance d T j (L*L) m) K m (o.transcript m) (o.effects m) s).1 := by
  by_cases hl : L = 1
  · subst L
    change o.draw K m s =
      (EffectOne.machine (allowance d T j (1*1) m) _ (o.effects m) s).1
    simp only [draw,invoke,control_eq,params,h.codes_eq,decide_true,ite_true]
    funext i
    rw [Subsingleton.elim i (0,0)]
    rfl
  simp only [draw,invoke,control_eq,params,h.codes_eq,h.gates_eq,decide_eq_true_eq,
    if_neg hl,program,dif_neg hl,assembly]

theorem Model.distribution_eq (h : o.Model U M T j) (K m : ℕ) :
    o.distribution K m = law (allowance d T j (L*L) m) K m (o.transcript m) (o.effects m) := by
  unfold distribution law
  rw [funext (h.draw_eq K m)]

theorem Model.draw_eq_of_encoded (h : o.Model U M T j) (K m : ℕ)
    (hg : ∀ k, EncodedCode A (o.transcript m k))
    (he : ∀ i, RawEffect.Encodes A (o.effects m i)) (s : Tape L m) :
    o.draw K m s = (program A K m (o.transcript m) (o.effects m) s).1 :=
  (h.draw_eq K m s).trans
    (program_eq_of_encoded (h.supplied m).words hg (h.supplied m).sizes he K m s)

theorem Model.distribution_eq_of_encoded (h : o.Model U M T j) (K m : ℕ)
    (hg : ∀ k, EncodedCode A (o.transcript m k))
    (he : ∀ i, RawEffect.Encodes A (o.effects m i)) :
    o.distribution K m = law A K m (o.transcript m) (o.effects m) :=
  (h.distribution_eq K m).trans
    (law_eq_of_encoded (h.supplied m).words hg (h.supplied m).sizes he K m)

theorem Model.invoke_cost (h : o.Model U M T j) (hσ : Cyclic σ) (hL : 1 ≤ L)
    (hd : 4 ≤ d) (K m : ℕ) (s : Tape L m) :
    (o.invoke K m s).2 ≤ costAt d K (L*L) m +
      EffectOne.budget (allowance d T j (L*L) m) (bits (L*L) (512*m)) := by
  by_cases hl : L = 1
  · subst L
    simp only [invoke,control_eq,params,h.codes_eq,decide_true,ite_true]
    exact (one_cost (h.supplied m).valid s _).trans (Nat.le_add_left _ _)
  simp only [invoke,control_eq,params,h.codes_eq,h.gates_eq,decide_eq_true_eq,if_neg hl]
  exact (EffectTableSampler.sample_costAt hσ (by omega) hd
    (h.supplied m).valid (h.supplied m).answers K s).trans (Nat.le_add_right _ _)

theorem Model.time_le (h : o.Model U M T j) (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d)
    (K m : ℕ) (s : Tape L m) :
    o.time K m s ≤ budget d K (allowance d T j (L*L) m) (L*L) m := by
  simp only [time,control_eq,params,budget,assemblyBudget]
  rw [Nat.add_assoc (_ + _) (costAt _ _ _ _) _]
  exact Nat.add_le_add (control_spec L d K m _).2 (Nat.add_le_add
    (Nat.add_le_add (h.gateTime_le m) (h.effectTime_le m)) (h.invoke_cost hσ hL hd K m s))

/-- Uniform in the cyclic order, exact matrices, answers and seed. -/
theorem polynomial (d K T j : ℕ) (hd : 4 ≤ d) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L m : ℕ), 1 ≤ L →
      ∀ (U : Gates σ L d) (M : Site L → QubitChannel) (o : Service σ L d),
      o.Model U M T j → ∀ s : Tape L m, o.time K m s ≤ B*(L*L+m+1)^q := by
  obtain ⟨B,q,h⟩ := budget_polynomial d K (allowance_polynomial d T j)
  exact ⟨B,q,fun _ hσ _ _ hL _ _ _ ho s => (ho.time_le hσ hL hd K _ s).trans (h _ _)⟩

end Paper.EffectSampler.Service
