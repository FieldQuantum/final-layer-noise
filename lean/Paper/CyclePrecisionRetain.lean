import Paper.CyclePrecisionResult

/-!
# Integer sampling with a supplied retained set

The cache and the retained sweep are charged together. This variant
uses no mask-rate oracle and one random word per retained site. The
supplied set T is available before the gate queries are answered.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset FinalLayer Paper.Circuit Paper.ReadoutSeeds Paper.Sampler
open Paper.CycleCircuit Paper.OracleInput Paper.TensorCost Paper.CycleColumns

variable {σ : ℕ → Fin 4} {L d K M A r b w : ℕ}

abbrev KeptTape (T : Finset (Site L)) (M : ℕ) := ↥T → Fin (2^bits (L*L) M)

theorem kept_seed (T : Finset (Site L)) (M : ℕ) :
    Fintype.card (KeptTape T M) = 2^(T.card * bits (L*L) M) := by
  simp only [KeptTape,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← pow_mul]
  rw [Nat.mul_comm T.card]

structure Available (U : Gates σ L d) (A M : ℕ) (z : Raw σ L d) : Prop where
  entries : ∀ k, ValidCode (gateBits L d M+2) (U k) (z k)
  lengths : ∀ k, EncodedCode A (z k)

variable {U : Gates σ L d} {z : Raw σ L d}

theorem Available.answers (h : Available U A M z) :
    Answers U (gateBits L d M) (wire A M z) :=
  fun k => (h.entries k).gateReply_close (h.lengths k)

/-- Cache the gate data once, then run the column-based binary sweep. -/
def kept (A K M : ℕ) (z : Raw σ L d) (T : Finset (Site L)) (seed : KeptTape T M) :
    (↥T → Bool) × ℕ :=
  let b := bits (L*L) M
  let W := digitsIn L d (gateBits L d M) b
  let p := stage (wire A M z)
  let y := bitRetain W p.1 T (rows L K M) b seed
  (y.1, p.2 * opCost W + y.2)

def keptCharge (A K M : ℕ) (z : Raw σ L d) (T : Finset (Site L)) (seed : KeptTape T M) :=
  setupBudget d K A (L*L) M + T.card * bits (L*L) M +
  replyCost A (gateBits L d M) z + (kept A K M z T seed).2

theorem stage_and_retain {u : Input σ L d} (h : Answers U r u) (T : Finset (Site L))
    (hw : w ≤ L) (seed : ↥T → Fin (2^b)) :
    let W := digitsIn L d r b
    (stage u).2 * opCost W + (bitRetain W (stage u).1 T w b seed).2 ≤
      sampleBudget (stripDim L d w) L d r b := by
  intro W
  have hs := stage_accurate h
  have hb := (bitRetain_refines (table_bounds hs) T hw seed).2
  have ht : (stage u).2 + (retain (stage u).1 T w b seed).2 ≤ wordBudget L d w :=
    le_trans (Nat.add_le_add (stage_cost u)
      (Nat.add_le_add (sweep_spec hs T w seed le_rfl).2 (Nat.mul_le_mul_left 64
        (Nat.le_self_pow (by decide) _)))) (budget_le _ _ _)
  apply (Nat.add_le_add_left hb _).trans
  rw [← Nat.add_mul]
  exact (Nat.mul_le_mul ht (opCost_mono (digits_lt_width L d r b).le)).trans
    (sampleBudget_bound _ _ _ _ _)

theorem keptCharge_le (h : Available U A M z) (K : ℕ) (T : Finset (Site L))
    (seed : KeptTape T M) :
    keptCharge A K M z T seed ≤ totalBudget d K A (L*L) M := by
  have ht := card_le_univ T
  rw [show Fintype.card (Site L) = L*L by simp [Site]] at ht
  have hb : T.card * bits (L*L) M ≤ randomBits (L*L) M := Nat.mul_le_mul_right _
    (show T.card ≤ 2*(L*L) by omega)
  exact Nat.add_le_add
    ((Nat.add_le_add (Nat.add_le_add_left hb _) (replyCost_le h.lengths
      (input_count σ L d) (gateBits L d M))).trans (Nat.le_add_right _ _))
    ((stage_and_retain h.answers T (rows_le L K M) seed).trans (costAt_bound _ _ _ _))

theorem keptTime (d K T₀ j : ℕ) :
    ∃ B k : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (z : Raw σ L d), Available U (allowance d T₀ j (L*L) M) M z →
      ∀ (T : Finset (Site L)) (seed : KeptTape T M),
        keptCharge (allowance d T₀ j (L*L) M) K M z T seed ≤ B*(L*L+M+1)^k := by
  obtain ⟨B,k,h⟩ := service_polynomial d K T₀ j
  exact ⟨B,k,fun _ _ _ _ _ hz T seed => (keptCharge_le hz K T seed).trans (h _ _)⟩

noncomputable def keptLaw (A K M : ℕ) (z : Raw σ L d) (T : Finset (Site L)) (x : ↥T → Bool) :=
  ((univ.filter fun seed : KeptTape T M => (kept A K M z T seed).1 = x).card : ℝ) /
    Fintype.card (KeptTape T M)

theorem keptLaw_eq (h : Available U A M z) (K : ℕ) (T : Finset (Site L)) :
    keptLaw A K M z T =
    (rule (stage (wire A M z)).1 (bits (L*L) M)).law T (rows L K M) :=
  funext (fun x => binary_retain_law (stage_accurate h.answers) T (rows_le L K M) _ x)

theorem keptLaw_tv (h : Available U A M z) (K : ℕ) (T : Finset (Site L)) :
    tv (marginalDist (born σ L d U) T) (keptLaw A K M z T) ≤
    tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T (rows L K M)) +
      ↑(L*L) * (2 / (2:ℝ)^bits (L*L) M) := by
  rw [keptLaw_eq h]
  exact retained_tv (stage_accurate h.answers) T _

end Paper.CyclePrecision
