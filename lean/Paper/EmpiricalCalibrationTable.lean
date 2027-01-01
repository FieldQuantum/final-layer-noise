import Paper.EmpiricalUSTCData
import Paper.EmpiricalIdleTable

/-!
# SM S9. Simultaneous check of the eighteen calibration entries

Each row contains the single, pair, idle, directional and average
readout errors as percentages. The archived rates and the uniform
Sycamore parameters are empirical inputs. The conclusion checks
rounding with a strict half-unit bound on every entry.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration

open Paper.Empirical.USTC
noncomputable section

def columnValues (single pair idle e₀ e₁ : ℝ) : Fin 6 → ℝ :=
  ![single,pair,idle,e₀,e₁,(e₀+e₁)/2]

def zuchongzhi31 : Fin 6 → ℝ :=
  columnValues (percent (values single_31 33)) (percent (values coupler_31 8))
    (percent (values idle_31 8)) (percent (values e0_31 1)) (percent (values e1_31 1))

def zuchongzhi83 : Fin 6 → ℝ :=
  columnValues (percent (values single_83 33)) (percent (values coupler_83 8))
    (percent (values idle_83 8)) (percent (values e0_83 1)) (percent (values e1_83 1))

def sycamore67 : Fin 6 → ℝ :=
  columnValues (100 * 0.001) (100 * 0.0035) (Idle.percent Idle.inputs)
    (100 * 0.013) (100 * 0.013)

def agrees (v printed : Fin 6 → ℝ) : Prop :=
  ∀ i, |v i - printed i| < 0.00005

private theorem cell {xs : List ℕ} {k n a : ℕ} {r : ℝ}
    (h : Accurate xs k n a) (he : (a : ℝ)/10000 = r) :
    |percent (values xs k) - r| < 0.00005 := by
  rw [← he,show (0.00005:ℝ) = 1/20000 by norm_num]
  exact h.2.2

theorem table31 :
    agrees zuchongzhi31 ![0.0815,0.4276,0.1809,0.4458,1.0858,0.7658] := by
  obtain ⟨a,b,c,d,e,_⟩ := rates31
  intro i
  fin_cases i
  · exact cell a (r := 0.0815) (by norm_num)
  · exact cell b (r := 0.4276) (by norm_num)
  · exact cell c (r := 0.1809) (by norm_num)
  · exact cell d (r := 0.4458) (by norm_num)
  · exact cell e (r := 1.0858) (by norm_num)
  · have h := readout31
    norm_num [zuchongzhi31,columnValues] at h ⊢
    exact h

theorem table83 :
    agrees zuchongzhi83 ![0.1010,0.3538,0.1393,0.5080,1.1966,0.8523] := by
  obtain ⟨a,b,c,d,e,_⟩ := rates83
  intro i
  fin_cases i
  · exact cell a (r := 0.1010) (by norm_num)
  · exact cell b (r := 0.3538) (by norm_num)
  · exact cell c (r := 0.1393) (by norm_num)
  · exact cell d (r := 0.5080) (by norm_num)
  · exact cell e (r := 1.1966) (by norm_num)
  · have h := readout83
    norm_num [zuchongzhi83,columnValues] at h ⊢
    exact h

theorem table67 :
    agrees sycamore67 ![0.1000,0.3500,0.0915,1.3000,1.3000,1.3000] := by
  intro i
  fin_cases i <;> first | exact Idle.sycamore_rounding | norm_num [sycamore67,columnValues]

theorem calibration_table :
    agrees zuchongzhi31 ![0.0815,0.4276,0.1809,0.4458,1.0858,0.7658] ∧
    agrees zuchongzhi83 ![0.1010,0.3538,0.1393,0.5080,1.1966,0.8523] ∧
    agrees sycamore67 ![0.1000,0.3500,0.0915,1.3000,1.3000,1.3000] :=
  ⟨table31,table83,table67⟩

end
end Paper.Empirical.Calibration
