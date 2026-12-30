import Paper.EmpiricalResources

/-!
# Figure 4. Odd code distances at the measured crossings

These rational inputs are the decimal encodings in the archived logical
crossing summary. The points and regression model are empirical. Their
resource consequences below are exact, including the rates before rounding.
-/

set_option autoImplicit false

namespace Paper.Empirical.QEC

inductive Size
  | l16 | l20 | l24 | l28 | l32 | l40 | l48 | l64

structure Row where
  side : ℕ
  gate : ℚ
  readout : ℚ
  d214 : ℕ
  d10 : ℕ

def table : Size → Row
  | .l16 => ⟨16, 0.0010261064395697503, 0.005760726908672582, 15, 3⟩
  | .l20 => ⟨20, 0.0006574919762271784, 0.0037208252521611167, 17, 5⟩
  | .l24 => ⟨24, 0.0004441021956855064, 0.002380458770427442, 19, 5⟩
  | .l28 => ⟨28, 0.0003184822325326074, 0.0017540093828346654, 19, 5⟩
  | .l32 => ⟨32, 0.00023884613968163306, 0.001434089498794131, 21, 5⟩
  | .l40 => ⟨40, 0.00016682790632095576, 0.0009343326286667042, 21, 5⟩
  | .l48 => ⟨48, 0.00010965145290630443, 0.0006550890911081288, 23, 7⟩
  | .l64 => ⟨64, 0.000059640993340361583, 0.00034996018066217485, 25, 7⟩

def sizes : List Size := [.l16,.l20,.l24,.l28,.l32,.l40,.l48,.l64]

def meanScaled (rate : Row → ℚ) : ℚ :=
  (sizes.map fun i => ((table i).side : ℚ)^2 * rate (table i)).sum / sizes.length

private theorem distance {Λ p : ℚ} (hΛ : 5 / 3 ≤ Λ) {d : ℕ}
    (h : 3 ≤ d ∧ d % 2 = 1 ∧ gateRate Λ d ≤ p ∧
      (d = 3 ∨ p < gateRate Λ (d-2))) : firstDistance (gateRate Λ) p d := by
  obtain ⟨hd,ho,hp,hprev⟩ := h
  by_cases he : d = 3
  · exact ⟨hd,Nat.odd_iff.mpr ho,hp,fun _ he' _ hlt => by omega⟩
  have hle : 3 ≤ d-2 := by omega
  have h' : Odd (d-2) := Nat.odd_iff.mpr (by omega)
  have hstep : d - 2 + 2 = d := by omega
  rw [← hstep] at hp ⊢
  exact first_gate hΛ hle h' (hprev.resolve_left he) hp

theorem distances (i : Size) :
    firstDistance (gateRate 2.14) (table i).gate (table i).d214 ∧
    firstDistance (gateRate 10) (table i).gate (table i).d10 ∧
    firstDistance (cycleRate 10) (table i).readout 3 := by
  refine ⟨distance (by norm_num) ?_,distance (by norm_num) ?_,
    le_rfl,⟨1,rfl⟩,?_,fun _ he _ hlt => by omega⟩
  all_goals cases i <;> decide +kernel

theorem rounded_fits :
    0.25495 < meanScaled Row.gate ∧ meanScaled Row.gate < 0.25496 ∧
    1.45194 < meanScaled Row.readout ∧ meanScaled Row.readout < 1.45195 := by
  decide +kernel

theorem observed_4096 :
    firstDistance (gateRate 2.14) (table .l64).gate 25 ∧
    firstDistance (gateRate 10) (table .l64).gate 7 ∧
    firstDistance (cycleRate 10) (table .l64).readout 3 :=
  distances .l64

end Paper.Empirical.QEC
