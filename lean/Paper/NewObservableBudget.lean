import Paper.ArticleBinaryAccuracy
import Paper.ArticleServices

/-!
# Binary tolerance and constants for product-basis estimation

The real accuracy is a specification parameter. The code scans a binary
fraction once. For the main-text estimator it multiplies the resulting
reciprocal bound by three, without computing the digits of ε / 3.
-/

set_option autoImplicit false
namespace Paper.NewObservable
open Real MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Sufficient)
open Paper.ArticleEvaluator (Evaluation Guarantee execute)
open Paper.TensorCost

def triple (m : ℕ) : ℕ × ℕ := Bit.mul (m+2) 3 m

theorem triple_spec (m : ℕ) :
    (triple m).1 = 3*m ∧ (triple m).2 ≤ 128*(m+3)^2 := by
  have h3 : 3 < 2^(m+2) :=
    lt_of_lt_of_le (show 3 < 2^2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : m < 2^(m+2) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact Bit.mul_spec h3 hm

noncomputable section

/-- A single real polynomial envelope for the tolerance scan, the optional
tripling operation, and all remaining program operations. -/
def bound (n B q : ℕ) (ε : ℝ) : ℝ :=
  40*(2/ε+1)^2 + 128*(2/ε+3)^2 + B*((n:ℝ)+2/ε+1)^q

theorem bound_of_budget {n B q m scan work : ℕ} {ε : ℝ}
    (hm : (m:ℝ) ≤ 2/ε)
    (hs : scan ≤ 40*(m+1)^2 + 128*(m+3)^2)
    (hw : work ≤ B*(n+m+1)^q) :
    (scan:ℝ) + work ≤ bound n B q ε := by
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.add_le_add hs hw)
  push_cast at h
  refine h.trans ?_
  unfold bound
  gcongr

/-- A per-tape time bound including preparation of the tolerance, a
rational output word, and the expectation of its absolute trace error. -/
def Evaluated {Ω I R : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype R]
    (μ : Measure Ω) (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : Evaluation (I → Bool)) (n m M scan B q : ℕ) (ε δ : ℝ) : Prop :=
  Guarantee μ N V ψ run f g n M (B*(n+m+1)^q) δ ∧
    ∀ a r, (scan:ℝ) + (execute n M (run a) g r).2 ≤ bound n B q ε

theorem evaluated {Ω I R : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype R]
    {μ : Measure Ω} {N : I → QubitChannel} {V : I → Gate Qubit}
    {ψ : Ω → State I} {run : Ω → R → (I → Bool) × ℕ} {f : (I → Bool) → ℝ}
    {g : Evaluation (I → Bool)} {n m M scan B q : ℕ} {ε δ : ℝ}
    (hm : (m:ℝ) ≤ 2/ε)
    (hs : scan ≤ 40*(m+1)^2 + 128*(m+3)^2)
    (h : Guarantee μ N V ψ run f g n M (B*(n+m+1)^q) δ) :
    Evaluated μ N V ψ run f g n m M scan B q ε δ :=
  ⟨h,fun a r => bound_of_budget hm hs (h.1 a r).2.2.2.2⟩

variable {n d K : ℕ} {R Z γ ε : ℝ}

/-- The arXiv statement prints the divided form of the threshold. -/
theorem rate_iff (hn : 1 ≤ n) :
    Z * log (2/ε) / n ≤ γ ↔ Z * log (2/ε) ≤ (n:ℝ) * γ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),mul_comm γ]

/-- Increasing the sufficient coefficient preserves both forms of the
hypothesis, also for n = 1. -/
theorem sufficient_mono (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1)
    (hz : Z ≤ R) (hr : Sufficient R n γ ε) : Sufficient Z n γ ε := by
  rcases hr with h|h
  · have hp := log_nonneg (show 1 ≤ 2/ε from (le_div_iff₀ he).mpr (by linarith))
    exact Or.inl ((mul_le_mul_of_nonneg_right hz hp).trans h)
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp := log_nonneg (show 1 ≤ (n:ℝ)/ε from (le_div_iff₀ he).mpr (by linarith))
    exact Or.inr ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz hp) (Nat.cast_nonneg _)).trans h)

theorem binary_mono (h : Article.BinaryGuarantee d K Z) (hz : Z ≤ R) :
    Article.BinaryGuarantee d K R := by
  intro T j
  obtain ⟨B,q,H⟩ := h T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' hr
  exact H hσ L γ ε hL he he' (sufficient_mono (Nat.mul_pos hL hL) he he' hz hr)

end
end Paper.NewObservable
