import Paper.EmpiricalCalibrationTable
import Paper.EmpiricalInvisible
import Paper.ProtocolWeightTerminal

/-!
# Independent gate and idle faults, arXiv SM 2813–2865

A gate may have several wires and the idling probabilities need not be
isotropic. Local normalized laws with positive no-fault mass give the device
used by the conditional sampling protocol. A single genuinely noisy location
suffices for the conditioning event to have positive probability.
-/
set_option autoImplicit false
namespace Paper.NewHardware
open Finset FinalLayer Paper.Empirical Paper.Empirical.Conditional
open Paper.Empirical.USTC Paper.ProtocolWeight
noncomputable section

structure Location (A : Type) [Fintype A] where
  mass : A → ℝ
  zero : A
  phase : Finset A
  identity : zero ∈ phase
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1
  clear : 0 < mass zero

/-- The parameters are probabilities, before converting them to percentages. -/
def GateRate (p : ℝ) : Prop :=
  p ∈ values single_31 33 ∨ p ∈ values coupler_31 8 ∨ p ∈ values idle_31 8 ∨
  p ∈ values single_83 33 ∨ p ∈ values coupler_83 8 ∨ p ∈ values idle_83 8 ∨
  p = 0.001 ∨ p = 0.0035 ∨ p = 0

theorem gate_valid {p : ℝ} (h : GateRate p) : 0 ≤ p ∧ p < 1 := by
  obtain ⟨a,b,c,_⟩ := rates31
  obtain ⟨d,e,f,_⟩ := rates83
  have h' : 0 ≤ p ∧ p ≤ 1/2 := by
    rcases h with h | h | h | h | h | h | rfl | rfl | rfl
    · exact a.2.1 _ h
    · exact b.2.1 _ h
    · exact c.2.1 _ h
    · exact d.2.1 _ h
    · exact e.2.1 _ h
    · exact f.2.1 _ h
    all_goals norm_num
  exact ⟨h'.1, h'.2.trans_lt (by norm_num)⟩

def gate (V : Type) [DecidableEq V] [Fintype V] [Nonempty V]
    {p : ℝ} (h : GateRate p) : Location (Word V) where
  mass := pauliWeight p
  zero := fun _ => 0
  phase := diagonal V
  identity := diagonal_zero
  nonneg := pauliWeight_nonneg ⟨(gate_valid h).1,(gate_valid h).2.le⟩
  total := pauliWeight_sum p
  clear := by simpa only [pauliWeight,if_pos rfl] using sub_pos.mpr (gate_valid h).2

theorem gate_noisy (V : Type) [DecidableEq V] [Fintype V] [Nonempty V]
    {p : ℝ} (h : GateRate p) (hp : 0 < p) :
    (gate V h).mass (gate V h).zero < 1 := by
  simp [gate, pauliWeight, hp]

def idle {e : Idle.Entry} (he : e ∈ Idle.inputs) : Location PLabel where
  mass := ![idleI (Idle.decay e.t₁) (Idle.decay e.t₂),idleX (Idle.decay e.t₁),
    idleX (Idle.decay e.t₁),idleZ (Idle.decay e.t₁) (Idle.decay e.t₂)]
  zero := 0
  phase := {0,3}
  identity := by simp
  nonneg := by
    obtain ⟨x,z,i⟩ := Idle.input_rates he
    intro a
    fin_cases a
    · exact i
    · exact x
    · exact x
    · exact z
  total := by rw [Fin.sum_univ_four]; exact idle_sum _ _
  clear := by
    change 0 < idleI (Idle.decay e.t₁) (Idle.decay e.t₂)
    have hx : 0 < Idle.decay e.t₁ := Real.exp_pos _
    have hy : 0 < Idle.decay e.t₂ := Real.exp_pos _
    unfold idleI idleX idleZ
    linarith

theorem idle_noisy {e : Idle.Entry} (he : e ∈ Idle.inputs) :
    (idle he).mass (idle he).zero < 1 := by
  change idleI (Idle.decay e.t₁) (Idle.decay e.t₂) < 1
  obtain ⟨ht,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp Idle.input_sizes.2.2 e he)
  have hx : 0 < idleX (Idle.decay e.t₁) := by
    apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hz := (Idle.input_rates he).2.1
  unfold idleI
  linarith

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    (l : ∀ i, Location (A i))

theorem clear_bounds (h : ∃ i, (l i).mass (l i).zero < 1) :
    0 < product (fun i => (l i).mass) (fun i => (l i).zero) ∧
    product (fun i => (l i).mass) (fun i => (l i).zero) < 1 := by
  classical
  refine ⟨prod_pos fun i _ => (l i).clear, ?_⟩
  obtain ⟨i,hi⟩ := h
  have hu (j : I) : (l j).mass (l j).zero ≤ 1 :=
    (single_le_sum (f := (l j).mass) (fun a _ => (l j).nonneg a)
      (mem_univ (l j).zero)).trans_eq (l j).total
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact (mul_le_of_le_one_right (l i).clear.le
    (prod_le_one (fun j _ => (l j).clear.le) fun j _ => hu j)).trans_lt hi

def device (d : Fin 41) (layer : I → Fin 81)
    (hs : ∀ i, (layer i).val ≤ 2 * d.val)
    (h : ∃ i, (l i).mass (l i).zero < 1) : Device A where
  depth := d
  layer := layer
  schedule := hs
  p := fun i => (l i).mass
  z := fun i => (l i).zero
  phase := fun i => (l i).phase
  identity := fun i => (l i).identity
  nonneg := fun i => (l i).nonneg
  total := fun i => (l i).total
  clear := (clear_bounds l h).1
  fault := (clear_bounds l h).2

theorem record_law [DecidableEq I] [∀ i, DecidableEq (A i)]
    (d : Fin 41) (layer : I → Fin 81) (hs : ∀ i, (layer i).val ≤ 2*d.val)
    (h : ∃ i, (l i).mass (l i).zero < 1) :
    let m := device l d layer hs h
    (∀ a, m.plan.p a = ∏ i, (l i).mass (a i)) ∧
    (∑ a, m.plan.p a) = 1 ∧ 0 < m.plan.α ∧ m.plan.α < 1 ∧
    m.plan.h = ∏ i, if (layer i).val = 2*d.val then
      ∑ a ∈ (l i).phase, (l i).mass a else (l i).mass (l i).zero := by
  intro m
  exact ⟨fun _ => rfl,m.plan.total,m.clear,m.fault,m.terminal_mass⟩

end
end Paper.NewHardware
