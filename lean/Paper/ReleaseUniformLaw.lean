import Paper.ReleasePlan
import Paper.ReleaseRates

/-!
# Output law of the two-table program

For the mean bound we extend only the table selected by the prefix.
For the price bound we extend both, without requiring any agreement at
shared cells. The extensions are mathematical witnesses. Neither one is
part of the finite input or used in execution.
-/
set_option autoImplicit false
namespace Paper.ReleaseUniform
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.NewBranch
open Paper.UniformAccuracy (FullTape blend Guarantee)
open Paper.AccuracyInput (Represents first_exists read)
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (empirical)
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
variable {σ : ℕ → Fin 4} {L d M K A k T j : ℕ} {b : ℕ → Bool} {γ ε R : ℝ}

def Valid (X : Ensemble σ L d) (γ : ℝ) (M T j : ℕ) (z : Inputs σ L d) : Prop :=
  Accept (embed X) γ M (max T 16) (max j 1) z.1 ∧
  Accept (embed X) γ 4 (max T 16) (max j 1) z.2

def Data (z : Ensemble σ L d → Inputs σ L d) : Prop :=
  Regular (fun X => (z X).1) ∧ Regular (fun X => (z X).2)

theorem inputs_exist (σ : ℕ → Fin 4) (L d M T j : ℕ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    ∃ z : Ensemble σ L d → Inputs σ L d, Data z ∧ ∀ X, Valid X γ M T j (z X) := by
  obtain ⟨y,hy,hy'⟩ := inhabited_inputs σ L d M h₀ h₁
  obtain ⟨v,hv,hv'⟩ := inhabited_inputs σ L d 4 h₀ h₁
  exact ⟨fun X => (y X,v X),⟨hy,hv⟩,fun X =>
    ⟨(hy' X).widen (le_max_right _ _) (le_max_right _ _),
     (hv' X).widen (le_max_right _ _) (le_max_right _ _)⟩⟩

theorem blend_extend (K A : ℕ) (γ : ℝ) (X : Ensemble σ L d)
    (v : Batch σ L d) (s : UniformAccuracy.PairTape L) :
    blend (table v) K A s = blend (extend 4 γ X v) K A s := by
  simpa only [reply_extend] using blend_table (extend 4 γ X v) K A s

noncomputable def selected (p : Plan) (γ : ℝ) (X : Ensemble σ L d)
    (z : Inputs σ L d) : Service σ L d :=
  if p.high then extend 4 γ X z.2 else extend p.M γ X z.1

theorem selected_model (p : Plan) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {X : Ensemble σ L d}
    {z : Inputs σ L d} (hz : Valid X γ p.M T j z) :
    (selected p γ X z).Model (embed X) γ (max T 16) (max j 1) := by
  unfold selected
  split
  · exact extend_model hz.2 h₀ h₁ (le_max_right _ _) (le_max_right _ _)
  · exact extend_model hz.1 h₀ h₁ (le_max_right _ _) (le_max_right _ _)

theorem selected_regular (p : Plan) (γ : ℝ) {z : Ensemble σ L d → Inputs σ L d}
    (hz : Data z) : Service.Regular (fun X => selected p γ X (z X)) := by
  cases e : p.high <;> simp only [selected,e,Bool.false_eq_true,↓reduceIte]
  · exact extend_regular hz.1 p.M γ
  · exact extend_regular hz.2 4 γ

/-- This is a pointwise output identity, including both encodings at a
dyadic cutoff. Only the selected branch determines the output. -/
theorem output (K A k : ℕ) (hb : ∃ j, b j = true)
    (γ : ℝ) (X : Ensemble σ L d) (z : Inputs σ L d) (s : FullTape L (read b hb).1) :
    (run K A (plan k b hb) z s).1 =
      (UniformAccuracy.run (selected (plan k b hb) γ X z) K A k b hb s).1 := by
  cases e : (NewMain.prefix b k).1 <;>
    simp only [run,plan,UniformAccuracy.run,selected,e,Bool.false_eq_true,↓reduceIte]
  · rw [sample_extend _ _ γ X]
  · rw [blend_extend _ _ γ X]

theorem measurable_run (K A k : ℕ) (hb : ∃ j, b j = true)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {o : Ensemble σ L d → Service σ L d} (ho : Service.Regular o)
    (hs : ∀ X, (o X).Model (embed X) γ T j)
    (s : FullTape L (read b hb).1) :
    Measurable (fun X => (UniformAccuracy.run (o X) K A k b hb s).1) := by
  cases e : (NewMain.prefix b k).1 <;>
    simp only [UniformAccuracy.run,e,Bool.false_eq_true,↓reduceIte]
  · exact NewSampler.draw_measurable h₀ h₁ ho hs K _ s.1
  · cases h : s.2.1 <;> simp only [blend,h,Bool.false_eq_true,↓reduceIte]
    · exact NewSquareTicket.draw_measurable ho.entries (fun X => (hs X).entries) K 4 A s.2.2.2
    · exact NewSampler.draw_measurable h₀ h₁ ho hs K 4 s.2.2.1

noncomputable def error (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (K A : ℕ) (p : Plan)
    (X : Ensemble σ L d) (z : Inputs σ L d) : ℝ :=
  tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
    (empirical (fun s : FullTape L p.M => (run K A p z s).1))

/-- The same covered event supports both the mean bound and arbitrary
Markov confidence levels. The tables may disagree on repeated queries. -/
theorem risk (H : Guarantee d K A k (max T 16) (max j 1) R)
    (hσ : Cyclic σ) (hL : 1 ≤ L) (he : 0 < ε) (hu : ε ≤ 1)
    (hr : R * log (1/ε) / ↑(L*L) ≤ γ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hb : Represents b ε) {z : Ensemble σ L d → Inputs σ L d} (hz : Data z)
    (hv : ∀ X, Valid X γ (read b (first_exists hb he)).1 T j (z X)) :
    let p := plan k b (first_exists hb he)
    ReleaseRates.Risk (productHaar (Index σ L d)) (fun X => error h₀ h₁ K A p X (z X)) ε := by
  intro p
  let o := fun X => selected p γ X (z X)
  have ho : Service.Regular o := selected_regular p γ hz
  have hs (X) : (o X).Model (embed X) γ (max T 16) (max j 1) :=
    selected_model p h₀ h₁ (hv X)
  obtain ⟨hi,hm⟩ := (H hσ L γ ε hL he hu hr h₀ h₁ b hb).2 o ho hs
  simp only [error,p,fun X => output K A k (first_exists hb he) γ X (z X)]
  exact ReleaseRates.of_mean (RouteBudget.tv_measurable (target_measurable h₀ h₁)
    (NewBlend.measurable_empirical (measurable_run K A k (first_exists hb he) h₀ h₁ ho hs)))
    (fun _ => RouteBudget.tv_nonnegative _ _) hi hm

end Paper.ReleaseUniform
