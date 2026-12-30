import Paper.EmpiricalCalibration

/-!
# SM S9. Exact arithmetic for the 31- and 83-qubit calibration tables

All rates used in the two archives lie on the dyadic grid of spacing
2⁻⁵³. This is checked externally by patch_pins.py on every value. We
count a rate once for each physical location on which it is used.
The certificate uses integers, and the result concerns real means.
-/

set_option autoImplicit false
namespace Paper.Empirical.USTC

def denominator : ℕ := 2^53

/-- k occurrences of each listed rate. -/
noncomputable def values (xs : List ℕ) (k : ℕ) : List ℝ :=
  xs.flatMap fun (x : ℕ) => List.replicate k ((x:ℝ)/denominator)

/-- A percentage reported to four places after the decimal point. -/
def check (xs : List ℕ) (k n printed : ℕ) : Bool :=
  decide (0 < n ∧ xs.length * k = n) &&
  xs.all (fun x => decide (2*x ≤ denominator)) &&
  decide (2*printed*(denominator*n) < 2000000*(xs.sum*k) + denominator*n ∧
    2000000*(xs.sum*k) < (2*printed+1)*(denominator*n))

noncomputable section

def percent (xs : List ℝ) := 100*xs.sum / xs.length

theorem values_length (xs : List ℕ) (k : ℕ) :
    (values xs k).length = xs.length * k := by
  induction xs with
  | nil => simp [values]
  | cons x xs ih =>
    rw [values,List.flatMap_cons,List.length_append,List.length_replicate]
    change k + (values xs k).length = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem values_sum (xs : List ℕ) (k : ℕ) :
    (values xs k).sum = ((xs.sum*k : ℕ) : ℝ) / denominator := by
  induction xs with
  | nil => simp [values]
  | cons x xs ih =>
    rw [values,List.flatMap_cons,List.sum_append,List.sum_replicate]
    change k • ((x:ℝ)/denominator) + (values xs k).sum = _
    rw [ih,List.sum_cons,nsmul_eq_mul]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
    ring

theorem values_range (xs : List ℕ) (k : ℕ)
    (h : xs.all (fun x => decide (2*x ≤ denominator)) = true) :
    ∀ y ∈ values xs k, y ∈ Set.Icc (0:ℝ) (1/2) := by
  intro y hy
  obtain ⟨x,hx,hmem⟩ := List.mem_flatMap.mp hy
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hmem
  have hn : 2*x ≤ denominator := of_decide_eq_true (List.all_eq_true.mp h x hx)
  have hd : (0:ℝ) < denominator := by norm_num [denominator]
  refine ⟨by positivity,(div_le_iff₀ hd).mpr ?_⟩
  have hh : 2*(x:ℝ) ≤ denominator := by exact_mod_cast hn
  linarith

/-- A certificate entails the stated number of physical locations,
a conservative per-rate upper bound, and rounding to nearest with
half a unit excluded at both ends. -/
def Accurate (xs : List ℕ) (k n printed : ℕ) : Prop :=
  (values xs k).length = n ∧
  (∀ y ∈ values xs k, y ∈ Set.Icc (0:ℝ) (1/2)) ∧
  |percent (values xs k) - (printed : ℝ)/10000| < 1/20000

theorem accurate {xs : List ℕ} {k n printed : ℕ} (h : check xs k n printed = true) :
    Accurate xs k n printed := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,he⟩,hb⟩,hl,hu⟩ := h
  refine ⟨(values_length _ _).trans he,values_range _ _ hb,?_⟩
  have hd : (0:ℝ) < denominator := by norm_num [denominator]
  have h₁ : 2*(printed:ℝ)*((denominator:ℝ)*n) <
      2000000*((xs.sum:ℝ)*k)+(denominator:ℝ)*n := by exact_mod_cast hl
  have h₂ : 2000000*((xs.sum:ℝ)*k) <
      (2*(printed:ℝ)+1)*((denominator:ℝ)*n) := by exact_mod_cast hu
  rw [percent,values_length,he,values_sum,Nat.cast_mul,abs_lt]
  have hn' : (0:ℝ) < n := by positivity
  rw [← mul_div_assoc,div_div]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (mul_pos hd hn')]
    linarith only [h₁]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ (mul_pos hd hn')]
    linarith only [h₂]

theorem assignment_valid {a b : List ℕ} {n y z : ℕ} (h₀ : Accurate a 1 n y)
    (h₁ : Accurate b 1 n z) {x r : ℝ} (hx : x ∈ values a 1) (hr : r ∈ values b 1) :
    0 ≤ x ∧ 0 ≤ r ∧ x + r ≤ 1 := by
  obtain ⟨hl,hu⟩ := h₀.2.1 _ hx
  obtain ⟨hl',hu'⟩ := h₁.2.1 _ hr
  exact ⟨hl,hl',by linarith⟩

theorem joint_mean {a b : List ℕ} {n y z : ℕ}
    (h₀ : Accurate a 1 n y) (h₁ : Accurate b 1 n z) :
    percent (values (a ++ b) 1) =
      (percent (values a 1) + percent (values b 1))/2 := by
  have hv : values (a ++ b) 1 = values a 1 ++ values b 1 := List.flatMap_append
  rw [hv,percent,percent,percent,List.sum_append,List.length_append,h₀.1,h₁.1,Nat.cast_add]
  rw [← two_mul]
  ring

end
end Paper.Empirical.USTC
