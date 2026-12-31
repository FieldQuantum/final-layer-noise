import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# SM S11. Intervals for two archived numerical summaries

The inputs below are decimal transcriptions from the two Exp7b JSON
files pinned by the project. All comparisons are rational. They describe
the archived sample means and do not model uncertainty in the data.
-/

set_option autoImplicit false
namespace Paper.NewFinite.Records

/-- Positive common settings in exp7b_channels_256c.json, width one.
The row index selects a nominal mean replacement count. Columns are
amplitude damping, depolarization, generalized amplitude damping and
bit flip. Each entry is the stored pair (n γ_eff, retained TV). -/
def points : Fin 5 → Fin 4 → ℚ × ℚ :=
  ![![(1,0.3000863909955981),(1.0000000000000018,0.30057449353568255),
      (1.0000000000000018,0.29897692378416163),(1,0.29854527205123016)],
    ![(2,0.2397574093524566),(1.9999999999999982,0.23793734759665025),
      (2.0000000000000018,0.23715578750244157),(1.9999999999999982,0.2382643669467739)],
    ![(4,0.15017523305379676),(4.000000000000002,0.1509309605992321),
      (4.000000000000002,0.1507329318126202),(4,0.14995351887841316)],
    ![(6,0.09343243530674598),(6,0.09511894872886877),
      (6,0.09400777454542841),(6.000000000000002,0.09355336335465067)],
    ![(8.000000000000002,0.05693028792041914),(8,0.05794921427752964),
      (8.000000000000002,0.0584323634191124),(8.000000000000002,0.05744511180563621)]]

def rates : Fin 5 → ℚ := ![1,2,4,6,8]

private def lower : Fin 5 → ℚ := ![0.298545,0.2371557,0.149953,0.093432,0.056930]

private theorem frame :
    ∀ i j, |(points i j).1 - rates i| < 0.000000000000003 ∧
      lower i ≤ (points i j).2 ∧ (points i j).2 < lower i + 0.002602 := by
  decide +kernel

/-- The observed spread lies between 0.002601 and 0.002602. The
horizontal coordinates themselves are only approximately equal. -/
theorem matched :
    (∀ i j k, |(points i j).1 - rates i| < 0.000000000000003 ∧
      |(points i j).2 - (points i k).2| < 0.002602) ∧
    0.002601 < (points 1 0).2 - (points 1 2).2 := by
  constructor
  · intro i j k
    obtain ⟨h,hj,hj'⟩ := frame i j
    obtain ⟨_,hk,hk'⟩ := frame i k
    exact ⟨h,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · decide +kernel

/-- The five positive tilted-damping coordinates in the same panel fall
off the common grid. Dephasing contributes only at zero. -/
theorem tilted :
    let x : Fin 5 → ℚ := ![0.6295738510605986,1.2690801373437637,2.583592135001261,
      3.9584054212077024,5.416994755741637]
    ∀ i j, 0 < x i ∧ 0.04 < |x i - rates j| := by
  decide +kernel

/-- exp7b_single_site_512c.json. Panel labels use the ratio to A0, whereas
the annotation uses the fraction of the reduction from A0 to A4. -/
theorem square_labels :
    let a : ℚ := 0.20095249909332186
    let b : ℚ := 0.16406711771374793
    let c : ℚ := 0.13485784610316565
    let d : ℚ := 0.0951553185234297
    0 < d ∧ d < c ∧ c < b ∧ b < a ∧
    |a-0.2010| < 0.00005 ∧ |b-0.1641| < 0.00005 ∧ |d-0.0952| < 0.00005 ∧
    |100*b/a-81.6| < 0.05 ∧ |100*c/a-67.1| < 0.05 ∧ |100*d/a-47.4| < 0.05 ∧
    |100*(a-b)/(a-d)-34.9| < 0.05 := by
  decide +kernel

end Paper.NewFinite.Records
