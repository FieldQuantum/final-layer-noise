import Paper.ReleaseHalf

/-!
# An integer reference for the finite algorithm

The reference selects the requested branch and computes only its output
using integer transition weights. It omits the runtime counter. This
allows testing the bit sampler on a small number of sites with deep
circuits using the same tape and the same signed input words.

No complexity claim is made for the reference. The column sweep in the
cost theorem remains the implementation charged by ReleaseEncoding.sample.
-/
set_option autoImplicit false
namespace Paper.ReleaseReference
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput (bits gateBits rows rows_le encodeReply clip quantize clip_le)
open Paper.NewBranch (table Batch pack pack_accept extend extend_model reply_extend)
open Paper.RouteCostModel (reply)
open Paper.SpecialUnitary (embed)
open Paper.ReleaseEncoding (Tables Codes integers Sound Accurate)
open Paper.ReleaseUniform (Plan)
open Paper.UniformAccuracy (FullTape)

variable {σ : ℕ → Fin 4} {L d K A T j M : ℕ} {γ : ℝ} {X : Ensemble σ L d}

def threshold (o : Service σ L d) (M : ℕ) :=
  let b := bits (L*L) M
  clip b (quantize b (o.scalar M))

def simulate (o : Service σ L d) (K M g : ℕ) (s : Tape L M) : Site L → Bool :=
  let z := fun k => ReleaseHalf.gate (gateBits L d M) (o.transcript M k)
  ReleaseSparse.simulate (2^gateBits L d M) (build z) (rows L K M) g (2^bits (L*L) M / 2) s

theorem direct {o : Service σ L d} (h : o.Model (embed X) γ T j)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (K M : ℕ) (s : Tape L M) :
    (OperationalCost.run o K M none s).1 = simulate o K M (threshold o M) s := by
  have hs := h.supplied M
  have hw : wire (OracleInput.allowance d T j (L*L) M) M (o.transcript M) =
      fun k => encodeReply (gateBits L d M) (o.transcript M k) :=
    funext fun k => (hs.lengths k).gateReply_eq _
  rw [(OperationalCost.run_simulates o K M s).1]
  change (o.invoke K M s).1 = _
  rw [h.invoke_eq h₀ h₁,program,hs.ticket_eq,
    CycleColumns.bitFromInput_eq hs.answers (rows_le L K M) (clip_le _ _) (Nat.div_le_self _ 2) s,
    hw]
  rw [simulate, ReleaseHalf.gate_eq, ReleaseSparse.simulate_eq]
  rfl

theorem auxiliary {o : Service σ L d} (h : o.Model (embed X) γ T j)
    (K M A : ℕ) (s : Tape L M) :
    (NewSquareTicket.run o K M A s).1 = simulate o K M (NewBasicTicket.g A (L*L) M) s := by
  have hw : wire (OracleInput.allowance d T j (L*L) M) M (o.transcript M) =
      fun k => encodeReply (gateBits L d M) (o.transcript M k) :=
    funext fun k => ((h.supplied M).lengths k).gateReply_eq _
  rw [NewSquareTicket.run_eq,(NewSquareTicket.ticket_spec h.entries K M _
    (NewBasicTicket.g_le A _ _) s).1,hw]
  rw [simulate, ReleaseHalf.gate_eq, ReleaseSparse.simulate_eq]
  rfl

def useTable (K M : ℕ) (y : Batch σ L d) (s : Tape L M) : Site L → Bool :=
  simulate (table y) K M (threshold (table y) M) s

def usePair (K A : ℕ) (y : Batch σ L d) (s : UniformAccuracy.PairTape L) : Site L → Bool :=
  if s.1 then useTable K 4 y s.2.1
  else simulate (table y) K 4 (NewBasicTicket.g A (L*L) 4) s.2.2

theorem table_eq {y : Batch σ L d} (h : NewBranch.Accept (embed X) γ M (T+16) (j+1) y)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (K : ℕ) (s : Tape L M) :
    (NewBranch.sample K M y s).1 = useTable K M y s := by
  have hm := extend_model h h₀ h₁ (by omega) (by omega)
  rw [← reply_extend M γ X y,NewBranch.sample_eq,direct hm h₀ h₁]
  rfl

theorem pair_eq {y : Batch σ L d} (h : NewBranch.Accept (embed X) γ 4 (T+16) (j+1) y)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (K A : ℕ) (s : UniformAccuracy.PairTape L) :
    (UniformAccuracy.blend (table y) K A s).1 = usePair K A y s := by
  have hm := extend_model h h₀ h₁ (by omega) (by omega)
  rw [← reply_extend 4 γ X y, ReleaseUniform.blend_table]
  simp only [UniformAccuracy.blend,direct hm h₀ h₁,auxiliary hm]
  rfl

def draw (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    Site L → Bool :=
  let z := ReleaseEncoding.load T j y
  if p.high then usePair K A z.2 s.2 else useTable K p.M z.1 s.1

/-- Equality for every tape, with no noise threshold and no integration. -/
theorem draw_eq (T j K A : ℕ) (p : Plan) {y : Tables σ L d p.M} (s : FullTape L p.M)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (h : Sound X γ y) :
    (ReleaseEncoding.sample T j K A p y s).1 = draw T j K A p y s := by
  simp only [ReleaseEncoding.sample,ReleaseUniform.run,ReleaseEncoding.load,draw,
    table_eq (pack_accept T j h₀ h₁ h.1) h₀ h₁,pair_eq (pack_accept T j h₀ h₁ h.2) h₀ h₁]

end Paper.ReleaseReference
