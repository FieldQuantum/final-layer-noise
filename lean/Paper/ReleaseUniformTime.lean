import Paper.ReleaseUniformLaw

/-!
# A single worst-case polynomial for two finite tables

Each run pays for the cutoff, scan, main sweep, the two auxiliary
sweeps, all their random bits, and both selectors. This price bound
is valid even outside the region in which accuracy is guaranteed.
-/
set_option autoImplicit false
namespace Paper.ReleaseUniform
open Real
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.NewBranch
open Paper.AccuracyInput (Represents first_exists read)
open Paper.SpecialUnitary (embed)
open Paper.UniformAccuracy (FullTape blend)
variable {σ : ℕ → Fin 4} {d L p T j : ℕ} {ε γ P n : ℝ}

theorem charge (k D r : ℕ) (hP : 0 < P) (hn : 1 ≤ n) (he : 0 < ε) (hu : ε ≤ 1) :
    ↑(8*k+1) + P*(n/ε)^p + (D:ℝ)*(n+5)^r + 1 ≤
      ((8*(k:ℝ)+2) + P + D*6^r) * (n/ε)^(max p r) := by
  have hl : n ≤ n/ε := (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by linarith) hu)
  have hx := hn.trans hl
  have h₁ : 1 ≤ (n/ε)^(max p r) := one_le_pow₀ hx
  have h₂ := pow_le_pow_right₀ hx (le_max_left p r)
  have h₃ : (n+5)^r ≤ (6:ℝ)^r * (n/ε)^(max p r) := by
    calc
      _ ≤ (6*(n/ε))^r := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right p r))
        (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 8*k+2)
  have h₅ := mul_le_mul_of_nonneg_left h₂ hP.le
  have h₆ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg D)
  push_cast
  linarith only [h₄,h₅,h₆]

def Time (d K A k T j : ℕ) (C : ℝ) (q : ℕ) : Prop :=
  ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 ≤ γ → γ ≤ 1 →
    ∀ (he : 0 < ε), ε ≤ 1 → ∀ (b : ℕ → Bool) (hb : Represents b ε),
    let p := plan k b (first_exists hb he)
    ∀ (X : Ensemble σ L d) (z : Inputs σ L d), Valid X γ p.M T j z →
      ∀ s : FullTape L p.M, ((run K A p z s).2 : ℝ) ≤ C*(↑(L*L)/ε)^q

/-- The pricing and the replies can be chosen adversarially on a
particular circuit. No measurability or physical rate floor is needed. -/
theorem polynomial (d K A k T j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, Time d K A k T j C q := by
  obtain ⟨P,hP,p,hmain⟩ := finite_time d K (max T 16) (max j 1)
    (le_max_right _ _) (le_max_right _ _)
  obtain ⟨D,r,haux⟩ := UniformAccuracy.blend_time d K A (max T 16) (max j 1)
  refine ⟨(8*(k:ℝ)+2)+P+D*6^r,by positivity,max p r,?_⟩
  intro σ L γ ε hL h₀ h₁ he hu b hb u X z hz s
  have hm : (u.scanCost:ℝ) + ((sample K u.M z.1 s.1).2:ℝ) ≤ P*(↑(L*L)/ε)^p :=
    hmain le_rfl le_rfl hL h₀ h₁ he hu b hb X z.1 hz.1 s.1
  have hg : ((blend (table z.2) K A s.2).2:ℝ) ≤ (D:ℝ)*(↑(L*L)+5)^r := by
    rw [blend_extend K A γ X]
    have ho := extend_model hz.2 h₀ h₁ (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast haux h₀ h₁ (embed X) _ ho s.2
  have ht : u.testCost = 8*k+1 := NewMain.prefix_cost _ _
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  apply le_trans _ (charge (p := p) k D r hP hn he hu)
  simp only [run,Nat.cast_add,Nat.cast_one,ht]
  exact add_le_add_right (add_le_add (add_le_add_left hm _) hg) _

end Paper.ReleaseUniform
