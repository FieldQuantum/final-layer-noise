import Paper.ReviewBlockorderIdeal
import Paper.EffectServiceResult

/-!
# S5 with an externally specified history width

The auxiliary program accepts an integer width.  Setting this width to
the computed row bound recovers the executable oracle sampler, including
its query and bit costs.  All widths below that bound share the same
polynomial time certificate.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble Raw)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler
open Paper.EffectSampler.Service (control control_eq control_spec params one)
open Paper.OracleInput (bits gateBits rows rows_le)
open Paper.EffectTableSampler (sample costAt)
open Paper.TensorCost (stripDim sampleBudget)

variable {σ : ℕ → Fin 4} {L d w K A m T j : ℕ} {U : Gates σ L d}
  {M : Site L → QubitChannel} {o : Service σ L d} {z : Raw σ L d} {a : Effects L}

def run (o : Service σ L d) (K m w : ℕ) (s : Tape L m) : (Site L → Bool) × ℕ :=
  let u := control L d K m
  let q := u.1
  let H := o.codes q.b q.effectRequest
  let y := if q.single then one q.b H s
    else sample q.r w H (o.gates q.gateRound q.gateRequest) s
  (y.1, u.2 + ((o.gateTime q.gateRound q.gateRequest + o.effectTime q.b q.effectRequest) + y.2))

theorem run_rows (o : Service σ L d) (K m : ℕ) (s : Tape L m) :
    run o K m (rows L K (512*m)) s = (o.draw K m s,o.time K m s) := by
  simp only [run,Service.time,Service.draw,Service.invoke,control_eq,params]

theorem run_cost (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d) (ho : o.Model U M T j)
    (hw : w ≤ rows L K (512*m)) (s : Tape L m) :
    (run o K m w s).2 ≤ budget d K (allowance d T j (L*L) m) (L*L) m := by
  by_cases hl : L = 1
  · subst L
    have he : run o K m w s = run o K m (rows 1 K (512*m)) s := by
      simp only [run,control_eq,params,decide_true,ite_true]
    rw [he,run_rows]
    exact ho.time_le hσ hL hd K m s
  simp only [run,control_eq,params,ho.codes_eq,ho.gates_eq,decide_eq_true_eq,if_neg hl,
    budget,assemblyBudget]
  rw [Nat.add_assoc (_ + _) (costAt _ _ _ _) _]
  refine Nat.add_le_add (control_spec L d K m _).2
    (Nat.add_le_add (Nat.add_le_add (ho.gateTime_le m) (ho.effectTime_le m)) ?_)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine (EffectTableSampler.sample_cost hσ (by omega) hd (ho.supplied m).valid
    (ho.supplied m).answers (hw.trans (rows_le _ _ _)) s).trans ?_
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  refine le_trans ?_ (CycleColumns.labelCostAt_bound L d K (512*m))
  unfold LabelWords.budget sampleBudget stripDim
  gcongr
  norm_num

theorem run_polynomial (d K T j : ℕ) (hd : 4 ≤ d) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L m w : ℕ), 1 ≤ L →
      w ≤ rows L K (512*m) → ∀ (U : Gates σ L d) (M : Site L → QubitChannel)
      (o : Service σ L d), o.Model U M T j → ∀ s : Tape L m,
      (run o K m w s).2 ≤ B*(L*L+m+1)^q := by
  obtain ⟨B,q,h⟩ := budget_polynomial d K (allowance_polynomial d T j)
  exact ⟨B,q,fun _ hσ _ _ _ hL hw _ _ _ ho s => (run_cost hσ hL hd ho hw s).trans (h _ _)⟩

noncomputable section

def output (o : Service σ L d) (K m w : ℕ) : Samples L :=
  LabelWords.empirical (fun s => (run o K m w s).1)

theorem output_rows (o : Service σ L d) (K m : ℕ) :
    output o K m (rows L K (512*m)) = o.distribution K m := by
  simp only [output,run_rows,Service.distribution]

def fromWords (A K m w : ℕ) (z : Raw σ L d) (a : Effects L) : Samples L :=
  if L = 1 then law A K m z a
  else LabelWords.empirical (fun s : Tape L m =>
    (sample (gateBits L d (512*m)) w (measurements A m a) (gateData A m z) s).1)

theorem output_eq (h : o.Model U M T j) (K m w : ℕ) :
    output o K m w = fromWords (allowance d T j (L*L) m) K m w
      (o.transcript m) (o.effects m) := by
  by_cases hl : L = 1
  · subst L
    rw [fromWords,if_pos rfl,← h.distribution_eq,← output_rows]
    simp only [output,run,control_eq,params,decide_true,ite_true]
  simp only [output,run,control_eq,params,decide_eq_true_eq,if_neg hl,h.codes_eq,
    h.gates_eq,fromWords]

theorem output_measurable {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (ha : ∀ S, (o S).effects m = a)
    (hs : ∀ S, (o S).Model (embed S) M T j) (K w : ℕ) (x : Site L → Bool) :
    Measurable (fun S => output (o S) K m w x) := by
  simp only [fun S => output_eq (hs S) K m w,ha]
  exact (measurable_of_countable (fun z : Raw σ L d =>
    fromWords (allowance d T j (L*L) m) K m w z a x)).comp (ho.transcript m)

theorem words_tv [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (h : Supplied U M A m z a) (K : ℕ) (hw : w ≤ L) :
    tv (hybridNoisyBorn M (state σ L d U)) (fromWords A K m w z a) ≤
      retainedTV σ L d w (common M) (shift hσ hL hd (measurements A m a) * U) +
        ↑(L*L)*(140 / (2:ℝ)^bits (L*L) (512*m)) := by
  obtain ⟨ha,hc,_⟩ := CycleEffectTable.machine_complete hσ hL hd h.valid h.answers
  simp only [fromWords,if_neg (show L ≠ 1 by omega),
    EffectTableSampler.sample_eq hσ hL hd h.valid h.answers hw]
  exact table_tv hσ hL hd h.valid ha hc _

end
end Paper.ReviewBlockorder
