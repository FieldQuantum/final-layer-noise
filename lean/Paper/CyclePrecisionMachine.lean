import Paper.OracleInputControl
import Paper.CycleColumnsBinary
import Paper.CyclePrecisionTV

/-!
# A single integer sampler on supplied dyadic answers

Every gate occurrence is processed once and cached at the requested
precision. The scalar mask rate is likewise read once. Only the uniform
seed is random in the conditional output law. The label charges and
the query charges refer to the same execution, including the choice of
window, all masks, and all prefixes.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset FinalLayer Paper.Circuit Paper.ReadoutSeeds Paper.Sampler
open Paper.CycleCircuit Paper.OracleInput Paper.TensorCost Paper.CycleColumns

variable {σ : ℕ → Fin 4} {L d K M A : ℕ} {γ : ℝ}

abbrev Raw (σ : ℕ → Fin 4) (L d : ℕ) := Index σ L d → RawCode
abbrev Tape (L M : ℕ) := Seed L (bits (L*L) M)

structure Supplied (U : Gates σ L d) (γ : ℝ) (A M : ℕ)
    (z : Raw σ L d) (a : Dyad) : Prop where
  entries : ∀ k, ValidCode (gateBits L d M+2) (U k) (z k)
  lengths : ∀ k, EncodedCode A (z k)
  noise : Valid (bits (L*L) M+1) γ a
  scalar : Encoded A a

def wire (A M : ℕ) (z : Raw σ L d) : Input σ L d :=
  fun k => gateReply A (gateBits L d M) (z k)

def ticketsFor (L A M : ℕ) (a : Dyad) : ℕ :=
  let b := bits (L*L) M
  clip b (adapt A b a).1

variable {U : Gates σ L d} {z : Raw σ L d} {a : Dyad}

theorem Supplied.answers (h : Supplied U γ A M z a) :
    Answers U (gateBits L d M) (wire A M z) :=
  fun k => (h.entries k).gateReply_close (h.lengths k)

theorem Supplied.ticket_eq (h : Supplied U γ A M z a) :
    ticketsFor L A M a = clip (bits (L*L) M) (quantize (bits (L*L) M) a) := by
  simp only [ticketsFor, (adapt_spec h.scalar _).1]

/-- The bit charge in the second component covers table assembly
and simulation. See bitCharge for the remaining bit operations. -/
def program (A K M : ℕ) (z : Raw σ L d) (a : Dyad) (seed : Tape L M) :
    (Site L → Bool) × ℕ :=
  CycleColumns.bitFromInput (gateBits L d M) (wire A M z) (rows L K M) (ticketsFor L A M a)
    (2^bits (L*L) M/2) seed

/-- The sum over entries instruments each cache load once. -/
def bitCharge (A K M : ℕ) (z : Raw σ L d) (a : Dyad) (seed : Tape L M) : ℕ :=
  setupBudget d K A (L*L) M + randomBits (L*L) M +
  replyCost A (gateBits L d M) z + (A + (adapt A (bits (L*L) M) a).2) +
  (program A K M z a seed).2

theorem bitCharge_le (h : Supplied U γ A M z a) (K : ℕ) (seed : Tape L M) :
    bitCharge A K M z a seed ≤ totalBudget d K A (L*L) M :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (replyCost_le h.lengths
    (input_count σ L d) (gateBits L d M)))
    (Nat.add_le_add_left (adapt_spec h.scalar _).2 A))
    (bitFromInput_costAt h.answers K (clip_le _ _) (Nat.div_le_self _ 2) seed)

/-- The cost is uniform over the layout, gate matrices, numerical
answers and random bits. Only d,K and the oracle's running-time
coefficient and degree enter into the resulting constants. -/
theorem time_uniform (d K T j : ℕ) :
    ∃ B k : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (γ : ℝ) (z : Raw σ L d) (a : Dyad),
      Supplied U γ (allowance d T j (L*L) M) M z a →
      ∀ seed : Tape L M, bitCharge (allowance d T j (L*L) M) K M z a seed ≤
        B*(L*L + M + 1)^k := by
  obtain ⟨B,k,h⟩ := service_polynomial d K T j
  exact ⟨B,k,fun _ _ _ _ _ _ _ hs seed => (bitCharge_le hs K seed).trans (h _ _)⟩

theorem program_fits (h : Supplied U γ A M z a) (K : ℕ) :
    SamplerFits (stage (wire A M z)).1 d (gateBits L d M) (rows L K M)
      (bits (L*L) M) (ticketsFor L A M a) (2^bits (L*L) M/2) :=
  sampler_fits (stage_accurate h.answers) (rows_le _ _ _) (clip_le _ _) (Nat.div_le_self _ 2)

/-- Conditional output law as an exact finite count. -/
noncomputable def programLaw (A K M : ℕ) (z : Raw σ L d) (a : Dyad) (x : Site L → Bool) :=
  ((univ.filter fun seed : Tape L M => (program A K M z a seed).1 = x).card : ℝ) /
    Fintype.card (Tape L M)

theorem programLaw_eq (h : Supplied U γ A M z a) (K : ℕ) :
    programLaw A K M z a =
      law (build (wire A M z)) (rows L K M) (bits (L*L) M)
        (ticketsFor L A M a) (2^bits (L*L) M/2) :=
  funext (fun x => bitFromInput_law h.answers (rows_le L K M)
    (clip_le _ _) (Nat.div_le_self _ 2) x)

theorem programLaw_fill (h : Supplied U γ A M z a) (K : ℕ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    tv (FinitePrecision.fill γ (1/2) (marginalDist (born σ L d U))) (programLaw A K M z a) ≤
      retainedTV σ L d (rows L K M) γ U + ↑(L*L) * (3 / (2:ℝ)^bits (L*L) M) := by
  rw [programLaw_eq h K, h.ticket_eq]
  exact pointwise_fair (build_accurate h.answers) _ hγ hγ' (bits_pos _ _) h.noise.quantized

open Paper.ChannelsConcrete in
theorem programLaw_tv (h : Supplied U γ A M z a) (K : ℕ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d U)) (programLaw A K M z a) ≤
      retainedTV σ L d (rows L K M) γ U + ↑(L*L) * (3 / (2:ℝ)^bits (L*L) M) := by
  rw [SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture]
  exact programLaw_fill h K hγ hγ'

end Paper.CyclePrecision
