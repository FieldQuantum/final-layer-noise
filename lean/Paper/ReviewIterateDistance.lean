import Paper.ReviewIterateCrossing

/-!
# Figure 4b–c. Rate fits and distances from the interpolated data

The bounds in this file use the measured half-error counts and the
real log-log interpolation itself. The rounded suppression factors and
resource model are treated as inputs.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Crossing
open Paper.Empirical Paper.Empirical.QEC
noncomputable section

def total (g : Bool) (f : Trace → ℕ) (xs : List Size) : ℕ :=
  (xs.map fun i => f (trace g i)).sum

def scaled (g : Bool) (xs : List Size) : ℝ :=
  (xs.map fun i => (sites i : ℝ) * star g i).sum

def average (g : Bool) : ℝ := scaled g sizes / sizes.length

theorem total_bounds (g : Bool) (xs : List Size) :
    (total g Trace.lower xs : ℝ) ≤ 100000 * scaled g xs ∧
    100000 * scaled g xs ≤ (total g Trace.upper xs : ℝ) := by
  induction xs with
  | nil => simp [total,scaled]
  | cons i xs ih =>
    obtain ⟨hl,hu⟩ := enclosure g i
    have hn := (locate g i).1
    unfold axis at hl hu
    rw [div_le_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ (by positivity)] at hu
    simp only [total, scaled, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    constructor
    · linarith only [ih.1, hl]
    · linarith only [ih.2, hu]

/-- The empirical coefficients round to 0.255 and 1.45 respectively. -/
theorem fits :
    0.25489 < average true ∧ average true < 0.25500 ∧
    1.45179 < average false ∧ average false < 1.45215 := by
  obtain ⟨hl,hu⟩ := total_bounds true sizes
  obtain ⟨hl',hu'⟩ := total_bounds false sizes
  rw [show total true Trace.lower sizes = 203917 by decide +kernel] at hl
  rw [show total true Trace.upper sizes = 203992 by decide +kernel] at hu
  rw [show total false Trace.lower sizes = 1161435 by decide +kernel] at hl'
  rw [show total false Trace.upper sizes = 1161712 by decide +kernel] at hu'
  simp only [average, show sizes.length = 8 by rfl]
  push_cast at hl hu hl' hu' ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem endpoints :
    0.001025 < star true .l16 ∧ star true .l16 < 0.001027 ∧
    0.0000596 < star true .l64 ∧ star true .l64 < 0.0000597 := by
  obtain ⟨hl,hu⟩ := enclosure true .l16
  obtain ⟨hl',hu'⟩ := enclosure true .l64
  norm_num [axis,sites,trace,table] at hl hu hl' hu'
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def firstReal (cost : ℕ → ℚ) (p : ℝ) (d : ℕ) : Prop :=
  3 ≤ d ∧ Odd d ∧ (cost d : ℝ) ≤ p ∧
    ∀ e : ℕ, 3 ≤ e → Odd e → e < d → p < (cost e : ℝ)

def boundary (g : Bool) (i : Size) (f : Trace → ℕ) : ℚ :=
  (f (trace g i) : ℚ) / (100000 * sites i)

theorem cast_boundary (g : Bool) (i : Size) (f : Trace → ℕ) :
    (boundary g i f : ℝ) = axis i (f (trace g i)) := by
  simp [boundary, axis]

abbrev Good (i : Size) (Λ : ℚ) (d : ℕ) :=
  3 ≤ d ∧ d % 2 = 1 ∧
  gateRate Λ d ≤ boundary true i Trace.lower ∧
  (d = 3 ∨ boundary true i Trace.upper < gateRate Λ (d-2))

private theorem gate {i : Size} {Λ : ℚ} {d : ℕ}
    (hΛ : 5/3 ≤ Λ) (h : Good i Λ d) :
    firstReal (gateRate Λ) (star true i) d := by
  obtain ⟨hd,ho,hl,hu⟩ := h
  obtain ⟨hs,hs'⟩ := enclosure true i
  rw [← cast_boundary true i Trace.lower] at hs
  rw [← cast_boundary true i Trace.upper] at hs'
  refine ⟨hd,Nat.odd_iff.mpr ho,le_trans (by exact_mod_cast hl) hs,?_⟩
  intro e he heo hed
  have hprev := hu.resolve_left (by omega)
  have hdo : Odd (d-2) := Nat.odd_iff.mpr (by omega)
  have hem := Nat.odd_iff.mp heo
  have ht := hprev.trans_le (gate_antitone hΛ he heo hdo (by omega))
  exact hs'.trans_lt (by exact_mod_cast ht)

/-- All 24 minimal distance calculations hold without rounding a crossing. -/
theorem distances (i : Size) :
    firstReal (gateRate 2.14) (star true i) (table i).d214 ∧
    firstReal (gateRate 10) (star true i) (table i).d10 ∧
    firstReal (cycleRate 10) (star false i) 3 := by
  have hs := (enclosure false i).1
  rw [← cast_boundary false i Trace.lower] at hs
  have hro : cycleRate 10 3 ≤ boundary false i Trace.lower := by
    cases i <;> decide +kernel
  refine ⟨gate (by norm_num) ?_,gate (by norm_num) ?_,
    le_rfl,⟨1,rfl⟩,le_trans (by exact_mod_cast hro) hs,fun _ he _ hlt => by omega⟩
  all_goals cases i <;> decide +kernel

theorem overhead :
    firstReal (gateRate 2.14) (star true .l64) 25 ∧
    physicalQubits 4096 25 = 5120000 ∧
    firstReal (gateRate 10) (star true .l64) 7 ∧
    physicalQubits 4096 7 = 401408 ∧
    firstReal (cycleRate 10) (star false .l64) 3 ∧
    physicalQubits 4096 3 = 73728 :=
  ⟨(distances .l64).1,by decide,(distances .l64).2.1,by decide,
    (distances .l64).2.2,by decide⟩

end
end Paper.ReviewIterate.Crossing
