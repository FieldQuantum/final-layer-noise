import Paper.UniformOverlap
import Paper.NewMainCutoff
import Paper.NewSampler
import Paper.NewBasicBudget

/-!
# One tolerance-independent coefficient for the printed strong rate

This is an additional sampler. It charges a finite prefix test and both
candidate computations, including all random bits. The original direct
algorithm still has its own log (2/ε) theorem. No exact real comparison,
advice depending on ε, or test on the unknown true noise is performed.
-/
set_option autoImplicit false
namespace Paper.UniformAccuracy
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (WidthConstant randomBits)
open Paper.AccuracyInput (Represents read first_exists)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (empirical empirical_fst empirical_equiv)
variable {σ : ℕ → Fin 4} {L d K A k T j : ℕ} {C c γ ε Z : ℝ}

abbrev FullTape (L M : ℕ) := Tape L M × PairTape L

def run (o : Service σ L d) (K A k : ℕ) (b : ℕ → Bool) (h : ∃ j, b j = true)
    (s : FullTape L (read b h).1) : (Site L → Bool) × ℕ :=
  let z := NewMain.prefix b k
  let r := read b h
  let f := OperationalCost.run o K r.1 none s.1
  let g := blend o K A s.2
  (if z.1 then g.1 else f.1, z.2 + (r.2 + f.2) + g.2 + 1)

theorem run_card (h : Simulation σ d K Z) (L M : ℕ) :
    Fintype.card (FullTape L M) =
      2 ^ (randomBits (L*L) M + (1+randomBits (L*L) 4+randomBits (L*L) 4)) := by
  unfold FullTape
  rw [Fintype.card_prod,
      h.seed L M, blend_card h L, ← pow_add]

theorem direct_law (o : Service σ L d) (K A : ℕ) (b : ℕ → Bool) (h : ∃ j, b j = true)
    (hp : (NewMain.prefix b k).1 = false) :
    empirical (fun s => (run o K A k b h s).1) =
    empirical (fun s => (OperationalCost.run o K (read b h).1 none s).1) := by
  simp only [run, hp, Bool.false_eq_true, ↓reduceIte]
  exact empirical_fst (Y := PairTape L) (fun s => (OperationalCost.run o K (read b h).1 none s).1)

private theorem empirical_snd {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq Z] (f : Y → Z) :
    empirical (fun s : X × Y => f s.2) = empirical f :=
  (empirical_equiv (fun r : Y × X => f r.1) (Equiv.prodComm X Y)).trans (empirical_fst f)

theorem blend_law (o : Service σ L d) (K A : ℕ) (b : ℕ → Bool) (h : ∃ j, b j = true)
    (hp : (NewMain.prefix b k).1 = true) :
    empirical (fun s => (run o K A k b h s).1) =
    empirical (fun s => (blend o K A s).1) := by
  simp only [run, hp, ↓reduceIte]
  exact empirical_snd (X := Tape L (read b h).1) (fun s => (blend o K A s).1)

def Time (d K A k T j B q D r : ℕ) : Prop :=
  ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ ε : ℝ} (U : Gates σ L d) (o : Service σ L d),
    0 ≤ γ → γ ≤ 1 → o.Model U γ T j →
    ∀ (he : 0 < ε) (b : ℕ → Bool) (hb : Represents b ε)
      (s : FullTape L (read b (first_exists hb he)).1),
      ((run o K A k b (first_exists hb he) s).2 : ℝ) ≤
        ↑(8*k+1) + (40*(2/ε+1)^2 + 3*B*(↑(L*L)+2/ε+1)^q) + ↑(D*(L*L+5)^r) + 1

theorem run_time (d K A k T j : ℕ) :
    ∃ B q D r : ℕ, Time d K A k T j B q D r := by
  obtain ⟨B,q,t⟩ := NewBasic.every_tape d K T j
  obtain ⟨D,r,u⟩ := blend_time d K A T j
  refine ⟨B,q,D,r,?_⟩
  intro σ L γ ε U o h₀ h₁ ho he b hb s
  simp only [run,NewMain.prefix_cost,Nat.cast_add,Nat.cast_one]
  exact add_le_add_right (add_le_add (add_le_add_left
    (t U o h₀ h₁ ho he b hb s.1) _) (Nat.cast_le.mpr (u h₀ h₁ U o ho s.2))) _

end Paper.UniformAccuracy
