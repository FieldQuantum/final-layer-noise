import Paper.CyclePrecisionServices

/-!
# End-to-end oracle program

The executable entry point uses only the schedule, the public input
sizes, the integer width coefficient, an access interface and two
uniform random words per site. In particular it is independent of
the service polynomial and of the exact physical parameters.

The bit count is an instrumentation of this execution. Its gate-time
sum charges each cache read once. The count is not fed back into
the algorithm, so it need not be evaluated to produce a sample.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision.Service
open Finset FinalLayer Paper.Circuit Paper.OracleInput Paper.ReadoutSeeds
open Paper.CycleCircuit Paper.CycleColumns Paper.TensorCost

variable {σ : ℕ → Fin 4} {L d K M A B T j : ℕ} {γ : ℝ}
variable {o : Service σ L d} {U : Gates σ L d}

def control (o : Service σ L d) (K M : ℕ) : Header × ℕ × ℕ × ℕ :=
  let prep := configure L d K M
  let q := prep.1
  let re := (o.rate q.noiseRequest).read q.b
  let t := threshold (bootWidth L d K M) re.1 q.limit
  (q,t.1,prep.2+t.2,re.2)

def invoke (o : Service σ L d) (K M : ℕ) (seed : Tape L M) : (Site L → Bool) × ℕ :=
  let u := o.control K M
  let q := u.1
  bitFromInput q.r (o.gates q.r q.gateRequest) q.history u.2.1 q.fair seed

def draw (o : Service σ L d) (K M : ℕ) (seed : Tape L M) : Site L → Bool :=
  (o.invoke K M seed).1

def time (o : Service σ L d) (K M : ℕ) (seed : Tape L M) : ℕ :=
  let u := o.control K M
  let q := u.1
  u.2.2.1 + randomBits (L*L) M + o.gateTime q.r q.gateRequest + u.2.2.2 +
    (o.invoke K M seed).2

noncomputable def distribution (o : Service σ L d) (K M : ℕ) (x : Site L → Bool) :=
  ((univ.filter fun seed : Tape L M => o.draw K M seed = x).card : ℝ) /
    Fintype.card (Tape L M)

theorem header_eq (o : Service σ L d) (K M : ℕ) :
    (o.control K M).1 = header L d K M := (configure_spec L d K M).1

theorem Model.ticket (h : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) :
    (o.control K M).2.1 = ticketsFor L (allowance d T j (L*L) M) M (o.scalar M) := by
  have hn := h.rate_bound M
  have hh := threshold_spec hγ hγ' hn.valid hn.lengths (boot_fits L d K M)
  simp only [control,(configure_spec L d K M).1,header,(hn.read_spec (bits (L*L) M)).1,ticketsFor,scalar]
  exact hh.1

theorem Model.control_cost (h : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) :
    let A := allowance d T j (L*L) M
    (o.control K M).2.2.1 ≤ setupBudget d K A (L*L) M ∧
    (o.control K M).2.2.2 ≤ A + adaptCost A (bits (L*L) M) := by
  intro A
  have hn := h.rate_bound M
  have hh := (threshold_spec hγ hγ' hn.valid hn.lengths (boot_fits L d K M)).2
  simp only [control,(configure_spec L d K M).1,header,(hn.read_spec (bits (L*L) M)).1]
  refine ⟨(Nat.add_le_add (configure_spec L d K M).2 hh).trans ?_,
    (hn.read_spec (bits (L*L) M)).2⟩
  rw [← Nat.add_mul,setupBudget]
  have hw : opCost (bootWidth L d K M) ≤ opCost (setupWidth d K A (L*L) M) := by
    unfold opCost
    have := bootWidth_le L d K M A
    gcongr
  exact Nat.mul_le_mul (by decide) hw

theorem Model.invoke_eq (h : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (K M : ℕ) (seed : Tape L M) :
    o.invoke K M seed =
      program (allowance d T j (L*L) M) K M (o.transcript M) (o.scalar M) seed := by
  simp only [invoke,header_eq,header,h.ticket hγ hγ',h.gates_eq,program]

theorem Model.distribution_eq (h : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K M : ℕ) :
    o.distribution K M =
      programLaw (allowance d T j (L*L) M) K M (o.transcript M) (o.scalar M) := by
  funext x
  simp only [distribution,draw,h.invoke_eq hγ hγ',programLaw]

theorem Model.time_le (h : o.Model U γ T j) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (K M : ℕ) (seed : Tape L M) :
    o.time K M seed ≤ totalBudget d K (allowance d T j (L*L) M) (L*L) M := by
  obtain ⟨hc,hs⟩ := h.control_cost hγ hγ' K M
  simp only [time,header_eq,header,h.invoke_eq hγ hγ',totalBudget]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right hc _) (h.gateTime_le M)) hs)
    (bitFromInput_costAt (h.supplied M).answers K (clip_le _ _) (Nat.div_le_self _ 2) seed)

theorem polynomial (d K T j : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (γ : ℝ) (o : Service σ L d), 0 ≤ γ → γ ≤ 1 →
      o.Model U γ T j → ∀ seed : Tape L M, o.time K M seed ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,h⟩ := service_polynomial d K T j
  exact ⟨B,q,fun _ _ _ _ _ _ hg hg' hs seed =>
    (hs.time_le hg hg' K _ seed).trans (h _ _)⟩

end Paper.CyclePrecision.Service
