import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Rat.Cast.Order

/-!
# SM S10. Reported summaries of the connected Haar tests

All entries below are the archived decimal means or circuit-level
standard errors. These rational comparisons check the numerical claims
for the listed data. They assert no population law relating different
physical channels at positive noise.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Readout

/-- Exp6 with a three-row intact window, then Exp7b at separation five. -/
theorem intact :
    let baseline : ℚ := 0.1003578595481888
    let one : ℚ := 0.06397665803078857
    let scattered : ℚ := 0.06460374727485517
    let whole : ℚ := 0.04331853278742725
    |baseline-0.1004| < 0.00005 ∧ |(0.0011388540568026961 : ℚ)-0.0011| < 0.00005 ∧
    |one-0.0640| < 0.00005 ∧ |(0.0009041290685688857 : ℚ)-0.0009| < 0.00005 ∧
    |scattered-0.0646| < 0.00005 ∧ |(0.000912533602278748 : ℚ)-0.0009| < 0.00005 ∧
    |whole-0.0433| < 0.00005 ∧ |(0.0007465162315142607 : ℚ)-0.0007| < 0.00005 ∧
    0.36 < (baseline-one)/baseline ∧ (baseline-one)/baseline < 0.37 ∧
    |(0.05699890229684827 : ℚ)-0.0570| < 0.00005 ∧
    |(0.007100665703485727 : ℚ)-0.0071| < 0.00005 := by
  decide +kernel

structure Comparison where
  strength : ℚ
  depol : ℚ
  thermal : ℚ
  damping : ℚ

/-- Exp7b on 4 by 4 circuits with window 2. -/
def mixed : Fin 6 → Comparison :=
  ![⟨0,0.3290253563705892,0.3290253563705892,0.3290253563705892⟩,
    ⟨0.0625,0.20225795275257458,0.20296387124436746,0.20425292152749724⟩,
    ⟨0.125,0.125962596473492,0.127774532904739,0.1310481236395648⟩,
    ⟨0.25,0.05159747328103942,0.05411643857680274,0.05891662686741378⟩,
    ⟨0.375,0.022646720369150563,0.024612010716957955,0.02876963598539107⟩,
    ⟨0.5,0.010351771975730829,0.011619795214787412,0.014627348563333215⟩]

/-- Exp7b Kraus check on 3 by 4 circuits with window 1. -/
def kraus : Fin 4 → Comparison :=
  ![⟨0,0.2956575543053307,0.2956575543053307,0.2956575543053307⟩,
    ⟨0.125,0.1449018215289113,0.14663307965959024,0.14965757013552836⟩,
    ⟨0.25,0.07324775121355856,0.07614383255268262,0.08159976138323669⟩,
    ⟨0.5,0.01910995920632466,0.021178383877180164,0.02594512306950041⟩]

abbrev Order (row : Comparison) :=
  if row.strength = 0 then row.depol = row.thermal ∧ row.thermal = row.damping
  else 0 < row.strength ∧ row.depol < row.thermal ∧ row.thermal < row.damping

theorem ordering :
    |(mixed 0).depol - 0.3290| < 0.00005 ∧
    (∀ i, Order (mixed i)) ∧ (∀ i, Order (kraus i)) := by
  decide +kernel

/-- Exp4c uses 64 circuits for the observable experiment, distinct from
the channel experiment above. -/
theorem biases :
    let tv : ℚ := 0.014609324197455212
    let pair : ℚ := 0.0006643454871225604
    let majority : ℚ := 0.0002397170472092456
    |2*tv - 0.0292| < 0.00005 ∧ |pair-0.00066| < 0.000005 ∧
    |majority-0.00024| < 0.000005 ∧ 40 * pair < 2*tv ∧ 120 * majority < 2*tv := by
  decide +kernel

end Paper.ReviewIterate.Readout
