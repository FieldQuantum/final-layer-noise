import Paper.EmpiricalIdleBound

/-!
# SM S9. Weighted idle rate for the 67-qubit circuit

The inputs below list physical row, column, idle count, T1 and echo T2.
Time units are 100 ns. The counts come from the three matching schedules
at 40 cycles. The coherence readings are the values transcribed in
patch_calibration.py. The arithmetic and channel checks are conditional
on these experimental inputs.
-/

set_option autoImplicit false
namespace Paper.Empirical.Idle

structure Entry where
  row : ℕ
  col : ℕ
  count : ℕ
  t₁ : ℕ
  t₂ : ℕ
  deriving DecidableEq

def valid (e : Entry) : Bool :=
  decide (0 < e.t₁ ∧ 0 < e.t₂ ∧ e.t₂ ≤ 2*e.t₁)

def bound (f : ℕ → ℕ) (e : Entry) := e.count * (f e.t₁ + 2*f e.t₂)

def units (f : ℕ → ℕ) (xs : List Entry) := (xs.map (bound f)).sum

def inputs : List Entry := [
  ⟨1, 4, 20, 191, 203⟩,
  ⟨1, 5, 20, 215, 153⟩,
  ⟨2, 3, 20, 190, 178⟩,
  ⟨2, 4, 0, 191, 202⟩,
  ⟨2, 5, 10, 192, 196⟩,
  ⟨2, 7, 30, 173, 239⟩,
  ⟨3, 2, 20, 280, 268⟩,
  ⟨3, 3, 0, 293, 270⟩,
  ⟨3, 4, 0, 183, 192⟩,
  ⟨3, 5, 0, 183, 186⟩,
  ⟨3, 6, 10, 190, 277⟩,
  ⟨3, 7, 0, 164, 215⟩,
  ⟨3, 8, 20, 141, 180⟩,
  ⟨4, 1, 30, 193, 218⟩,
  ⟨4, 2, 10, 234, 251⟩,
  ⟨4, 3, 10, 224, 229⟩,
  ⟨4, 4, 10, 222, 229⟩,
  ⟨4, 5, 10, 189, 179⟩,
  ⟨4, 6, 10, 191, 162⟩,
  ⟨4, 7, 10, 203, 231⟩,
  ⟨4, 8, 10, 149, 197⟩,
  ⟨4, 9, 30, 162, 119⟩,
  ⟨5, 2, 20, 175, 207⟩,
  ⟨5, 3, 10, 216, 180⟩,
  ⟨5, 4, 10, 236, 344⟩,
  ⟨5, 5, 20, 177, 201⟩,
  ⟨5, 6, 20, 143, 164⟩,
  ⟨5, 7, 10, 186, 87⟩,
  ⟨5, 8, 10, 192, 148⟩,
  ⟨5, 9, 10, 183, 255⟩,
  ⟨5, 10, 20, 198, 194⟩,
  ⟨6, 0, 30, 199, 189⟩,
  ⟨6, 1, 10, 218, 194⟩,
  ⟨6, 2, 0, 168, 207⟩,
  ⟨6, 3, 0, 189, 228⟩,
  ⟨6, 4, 0, 213, 202⟩,
  ⟨6, 5, 10, 247, 172⟩,
  ⟨6, 6, 10, 154, 168⟩,
  ⟨6, 7, 0, 207, 150⟩,
  ⟨6, 8, 0, 193, 172⟩,
  ⟨6, 9, 0, 195, 228⟩,
  ⟨6, 10, 20, 211, 250⟩,
  ⟨7, 1, 20, 214, 201⟩,
  ⟨7, 2, 0, 207, 243⟩,
  ⟨7, 3, 0, 191, 230⟩,
  ⟨7, 4, 0, 194, 196⟩,
  ⟨7, 5, 10, 229, 239⟩,
  ⟨7, 6, 10, 168, 226⟩,
  ⟨7, 7, 0, 227, 218⟩,
  ⟨7, 8, 0, 195, 282⟩,
  ⟨7, 9, 20, 207, 313⟩,
  ⟨8, 2, 20, 170, 236⟩,
  ⟨8, 3, 0, 187, 189⟩,
  ⟨8, 4, 0, 184, 241⟩,
  ⟨8, 5, 10, 182, 217⟩,
  ⟨8, 6, 10, 185, 143⟩,
  ⟨8, 7, 0, 207, 268⟩,
  ⟨8, 8, 20, 182, 194⟩,
  ⟨9, 3, 20, 199, 247⟩,
  ⟨9, 4, 0, 221, 256⟩,
  ⟨9, 5, 10, 156, 187⟩,
  ⟨9, 6, 10, 125, 180⟩,
  ⟨9, 7, 20, 198, 270⟩,
  ⟨10, 4, 20, 181, 266⟩,
  ⟨10, 5, 10, 214, 209⟩,
  ⟨10, 6, 30, 163, 209⟩,
  ⟨11, 5, 30, 222, 349⟩]

theorem input_sizes :
    inputs.length = 67 ∧ (inputs.map Entry.count).sum = 760 ∧ inputs.all valid = true := by
  decide +kernel

theorem input_units :
    units lower inputs = 2782899377260 ∧ units upper inputs = 2782901593100 := by
  decide +kernel

noncomputable section

def occurrence (e : Entry) : ℝ :=
  let a := decay e.t₁
  let b := decay e.t₂
  e.count * (idleX a + idleX a + idleZ a b)

def percent (xs : List Entry) : ℝ :=
  100 * (xs.map occurrence).sum / ((xs.map Entry.count).sum : ℝ)

theorem input_rates {e : Entry} (he : e ∈ inputs) :
    let a := decay e.t₁
    let b := decay e.t₂
    0 ≤ idleX a ∧ 0 ≤ idleZ a b ∧ 0 ≤ idleI a b := by
  obtain ⟨h₁,h₂,h⟩ := of_decide_eq_true (List.all_eq_true.mp input_sizes.2.2 e he)
  exact idle_relaxation (τ := 24) (T₁ := 100 * e.t₁) (T₂ := 100 * e.t₂)
    (by norm_num) (by positivity) (by positivity) (by
      have hv : (e.t₂ : ℝ) ≤ 2 * e.t₁ := by exact_mod_cast h
      linarith)

theorem occurrence_bound {e : Entry} (he : valid e = true) :
    4 * (scale : ℝ) * occurrence e ∈
      Set.Icc (bound lower e : ℝ) (bound upper e : ℝ) := by
  obtain ⟨h₁,h₂,_⟩ := of_decide_eq_true he
  have hx := scaled_loss _ h₁
  have hy := scaled_loss _ h₂
  have hh :
      4 * (scale : ℝ) * occurrence e = e.count *
        (scale * (1-decay e.t₁) + 2 * (scale * (1-decay e.t₂))) := by
    dsimp only [occurrence,idleX,idleZ]
    ring
  rw [hh,bound,bound]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left
    (add_le_add hx.1 (mul_le_mul_of_nonneg_left hy.1 (by norm_num))) (by positivity),
    mul_le_mul_of_nonneg_left
    (add_le_add hx.2 (mul_le_mul_of_nonneg_left hy.2 (by norm_num))) (by positivity)⟩

theorem total_bound {xs : List Entry} (h : xs.all valid = true) :
    4 * (scale : ℝ) * (xs.map occurrence).sum ∈
      Set.Icc (units lower xs : ℝ) (units upper xs : ℝ) := by
  induction xs with
  | nil => simp [units]
  | cons e xs ih =>
    obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp h
    have hb := occurrence_bound he
    have ht := ih hs
    simp only [units,List.map_cons,List.sum_cons,mul_add,Nat.cast_add]
    exact ⟨add_le_add hb.1 ht.1,add_le_add hb.2 ht.2⟩

theorem sycamore_interval : 0.09154274 < percent inputs ∧ percent inputs < 0.09154282 := by
  have h := total_bound input_sizes.2.2
  rw [input_units.1,input_units.2,Set.mem_Icc] at h
  rw [percent,input_sizes.2.1]
  norm_num [scale] at h ⊢
  constructor <;> linarith

theorem sycamore_rounding : |percent inputs - 0.0915| < 0.00005 := by
  rw [abs_lt]
  constructor <;> linarith [sycamore_interval]

end
end Paper.Empirical.Idle
