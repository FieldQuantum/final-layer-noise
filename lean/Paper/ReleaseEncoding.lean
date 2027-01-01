import Paper.ReleaseUniform
import Paper.NewBranchWords

/-!
# Finite signed input for both branches of Theorem 2

The precision of each scalar is determined by the circuit layout and the
control word. The input stores a sign and a fixed-width magnitude. A
negative zero is harmless. No real-valued gate or rate occurs in the
program. Existence of suitable words uses the paper's dyadic input model.
-/
set_option autoImplicit false
namespace Paper.ReleaseEncoding
open MeasureTheory Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.NewBranch Paper.ReleaseUniform
open Paper.RouteCostModel (Call digits)
open Paper.SpecialUnitary (embed)
variable {σ : ℕ → Fin 4} {L d M p : ℕ} {γ : ℝ}

/-- A sign bit plus p+2 magnitude bits for a request at p binary places. -/
abbrev Signed (p : ℕ) := Bool × Fin (2^(p+2))

def decode (w : Signed p) : ℤ :=
  if w.1 then -((w.2.val:ℕ) : ℤ) else (w.2.val:ℤ)

def encode (p : ℕ) (x : ℤ) : Signed p :=
  (decide (x < 0), ⟨x.natAbs % 2^(p+2),Nat.mod_lt _ (by positivity)⟩)

theorem roundtrip {x : ℤ} (h : x.natAbs < 2^(p+2)) : decode (encode p x) = x := by
  simp only [encode,decode,Nat.mod_eq_of_lt h,decide_eq_true_eq,Int.natCast_natAbs]
  split
  · rw [abs_of_neg (by assumption),neg_neg]
  · rw [abs_of_nonneg (by omega)]

abbrev Codes (σ : ℕ → Fin 4) (L d M : ℕ) :=
  (i : Call σ L d) → Signed (digits M i + 1)

def integers (y : Codes σ L d M) : Words σ L d := fun i => decode (y i)

def length (σ : ℕ → Fin 4) (L d M : ℕ) :=
  ∑ i : Call σ L d, (digits M i + 1 + 3)

scoped instance codesFintype : Fintype (Codes σ L d M) :=
  @Pi.instFintype (Call σ L d) (fun i => Signed (digits M i + 1))
    _ _ (fun _ => inferInstance)

theorem alphabet (σ : ℕ → Fin 4) (L d M : ℕ) :
    Fintype.card (Codes σ L d M) = 2 ^ length σ L d M := by
  unfold Codes length
  rw [@Fintype.card_pi (Call σ L d) (fun i => Signed (digits M i + 1))
    _ _ (fun _ => inferInstance), ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,← pow_succ']

def Accurate (X : Ensemble σ L d) (γ : ℝ) (y : Codes σ L d M) : Prop :=
  Within (embed X) γ M (integers y)

def Observed (y : Ensemble σ L d → Codes σ L d M) : Prop :=
  ∀ i, Measurable (fun X => integers (y X) i)

/-- Existence is for the same finite alphabet used by the program.
It does not assume the simulation error or runtime as a premise. -/
theorem exists_codes (σ : ℕ → Fin 4) (L d M : ℕ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    ∃ y : Ensemble σ L d → Codes σ L d M, Observed y ∧ ∀ X, Accurate X γ (y X) := by
  obtain ⟨z,hz,hs⟩ := words_exist σ L d M h₀ h₁
  let y : Ensemble σ L d → Codes σ L d M :=
    fun X i => encode (digits M i + 1) (z X i)
  have he (X) : integers (y X) = z X := by
    funext i
    exact roundtrip (signed_bits (exact_bound (embed X) h₀ h₁ i) (hs X i)).1
  refine ⟨y,fun i => ?_,fun X => ?_⟩
  · simp only [he]
    exact hz i
  · rw [Accurate,he]
    exact hs X

abbrev Tables (σ : ℕ → Fin 4) (L d M : ℕ) :=
  Codes σ L d M × Codes σ L d 4

def load (T j : ℕ) (y : Tables σ L d M) : Inputs σ L d :=
  (pack T j M (integers y.1), pack T j 4 (integers y.2))

def Sound (X : Ensemble σ L d) (γ : ℝ) (y : Tables σ L d M) : Prop :=
  Accurate X γ y.1 ∧ Accurate X γ y.2

def RegularTables (y : Ensemble σ L d → Tables σ L d M) : Prop :=
  Observed (fun X => (y X).1) ∧ Observed (fun X => (y X).2)

theorem exists_tables (σ : ℕ → Fin 4) (L d M : ℕ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    ∃ y : Ensemble σ L d → Tables σ L d M, RegularTables y ∧ ∀ X, Sound X γ (y X) := by
  obtain ⟨z,hz,hz'⟩ := exists_codes σ L d M h₀ h₁
  obtain ⟨v,hv,hv'⟩ := exists_codes σ L d 4 h₀ h₁
  exact ⟨fun X => (z X,v X),⟨hz,hv⟩,fun X => ⟨hz' X,hv' X⟩⟩

theorem load_valid (T j : ℕ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {X : Ensemble σ L d} {y : Tables σ L d M} (hy : Sound X γ y) :
    Valid X γ M (T+16) (j+1) (load T j y) :=
  ⟨(pack_accept T j h₀ h₁ hy.1).widen (le_max_left _ _) (le_max_left _ _),
   (pack_accept T j h₀ h₁ hy.2).widen (le_max_left _ _) (le_max_left _ _)⟩

theorem load_data (T j : ℕ) {y : Ensemble σ L d → Tables σ L d M}
    (hy : RegularTables y) : Data (fun X => load T j (y X)) :=
  ⟨pack_regular T j M hy.1,pack_regular T j 4 hy.2⟩

end Paper.ReleaseEncoding
