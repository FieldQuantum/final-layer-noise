import Paper.ShallowMomentStep

/-! # A lower bound on shallow all-to-all one-site bias

For any fixed sequence of perfect matchings, not averaged over schedules,
the expected square of the Z bias is at least (1/5)(2/5)^(d-1) at depth d ≥ 1.
The gates at distinct occurrences are independent SU(4) Haar draws.
-/
set_option autoImplicit false
namespace Paper.ShallowMoment
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.SpecialUnitary Paper.AllToAll
open Paper.CircuitDisintegration (wordZ)
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

/-- Each induction step uses the whole table of moments of the earlier circuit. -/
theorem pauli_lower (σ : Schedule V (d+1)) (i : V) (a : PLabel) (ha : a ≠ 0) :
    (1/5 : ℝ) * (2/5)^d ≤
      pauliRun (edges σ) (productOn univ zeroSite) (marked i a) := by
  induction d generalizing i a with
  | zero =>
    rw [edges_succ,edges_zero,List.append_nil,first _ _ ha,pow_zero,mul_one]
  | succ d ih =>
    let τ : Schedule V (d+1) := Fin.init σ
    let M : Layer V := σ (Fin.last _)
    have he : edges σ = edges τ ++ M.val.toList := by
      simpa only [τ,M,Fin.snoc_init_self] using edges_last τ M
    have hn : ∀ p, 0 ≤ pauliRun (edges τ) (productOn univ zeroSite) p :=
      run_nonneg _ (fun p => prod_nonneg fun j _ => by unfold zeroSite; split <;> norm_num)
    rw [he,pauliRun,List.foldl_append,pow_succ,← mul_assoc,mul_comm _ (2/5:ℝ)]
    exact step M hn (ih τ) i ha

/-- Fixed-schedule lower bound at positive depth. Transfer from U(4) to SU(4)
uses only the phase invariance of the unrounded Born probabilities. -/
theorem single_site_strong (σ : Schedule V (d+1)) (i : V) :
    (1/5 : ℝ) * (2/5)^d ≤
      ∫ U, walsh (bornProb (state (edges σ) (embed U))) {i} ^ 2
        ∂productHaar (Fin (edges σ).length) := by
  have h : wordZ {i} = marked i 3 := by funext j; simp [wordZ,marked]
  rw [su_word_square _ (proper_edges σ),h]
  exact pauli_lower σ i _ (by decide)

/-- Convenient single exponential including depth zero. -/
theorem single_site (σ : Schedule V d) (i : V) :
    (1/5 : ℝ)^d ≤
      ∫ U, walsh (bornProb (state (edges σ) (embed U))) {i} ^ 2
        ∂productHaar (Fin (edges σ).length) := by
  cases d with
  | zero =>
    rw [su_word_square _ (proper_edges σ),edges_zero,pow_zero]
    change 1 ≤ ∏ j, zeroSite (wordZ {i} j)
    exact le_of_eq (prod_eq_one fun j _ => by
      by_cases h : j = i <;> simp [wordZ,zeroSite,h]).symm
  | succ d =>
    apply le_trans _ (single_site_strong σ i)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      (by norm_num)

end
end Paper.ShallowMoment
