import Paper.EmpiricalWeakRoundingCorners
import Paper.ReviewIterateHardware

/-!
# Figure 3. XEB comparisons on the twenty-five displayed device depths

For the stored decimal intervals the 31-qubit mean rounds to 0.634.
The manuscript reports 0.635 as a sampled estimate. The other device
means round to the reported thousandths. These are arithmetic
conclusions conditional on the empirical endpoint data.
-/

set_option autoImplicit false
namespace Paper.Empirical.WeakRounding

open Paper.Empirical.Fit Paper.ReviewIterate.Hardware

theorem check31 : Cert weakLo31 weakHi31 intactLo31 intactHi31 634 := by
  decide +kernel

theorem check83 : Cert weakLo83 weakHi83 intactLo83 intactHi83 348 := by
  decide +kernel

theorem check67 : Cert weakLo67 weakHi67 intactLo67 intactHi67 557 := by
  decide +kernel

/-- Apply a certificate to all patch products compatible with the
specified weak-readout endpoints and no-readout decimal scores. -/
theorem from_patches {R : Type} [Fintype R] [DecidableEq R]
    {n t : ℕ} {lo hi ol oh : Fin n → ℕ} (h : Cert lo hi ol oh t)
    {a b v z : Fin n → Fin 20 → R → ℝ}
    (hw : Directed lo hi (fun d => Calibration.twenty fun j => circuitLo (a d j) (b d j))
      (fun d => Calibration.twenty fun j => circuitHi (a d j) (b d j)))
    (hz : Directed ol oh (fun d => Calibration.twenty fun j => ∏ i, z d j i)
      (fun d => Calibration.twenty fun j => ∏ i, z d j i))
    (hv : ∀ d j i, v d j i ∈ Set.Icc (a d j i) (b d j i)) :
    let x := fun d => Calibration.twenty fun j => ∏ i, v d j i
    let y := fun d => Calibration.twenty fun j => ∏ i, z d j i
    (∀ d, |x d - y d| < 0.008) ∧ round (1000 * avg x) = (t : ℤ) :=
  ⟨cycle_gap h (weak_products hw hv) (intact_products z hz),nearest h (weak_products hw hv)⟩

theorem gap31 {x y : Fin 6 → ℝ} (hx : Within weakLo31 weakHi31 x)
    (hy : Within intactLo31 intactHi31 y) :
    ∀ i, |x i - y i| < 0.008 := cycle_gap check31 hx hy

theorem gap83 {x y : Fin 10 → ℝ} (hx : Within weakLo83 weakHi83 x)
    (hy : Within intactLo83 intactHi83 y) :
    ∀ i, |x i - y i| < 0.008 := cycle_gap check83 hx hy

theorem gap67 {x y : Fin 9 → ℝ} (hx : Within weakLo67 weakHi67 x)
    (hy : Within intactLo67 intactHi67 y) :
    ∀ i, |x i - y i| < 0.008 := cycle_gap check67 hx hy

theorem round31 {x : Fin 6 → ℝ} (hx : Within weakLo31 weakHi31 x) :
    |avg x - 0.634| < 0.0005 ∧ round (1000 * avg x) = 634 ∧ 0.0005 < |avg x - 0.635| := by
  have h : |avg x - 0.634| < 0.0005 := by
    convert half_unit check31 hx using 2
    norm_num
  refine ⟨h,by simpa using nearest check31 hx,?_⟩
  have h' := (abs_lt.mp h).2
  exact lt_of_lt_of_le (by linarith only [h'] : (0.0005:ℝ) < -(avg x - 0.635)) (neg_le_abs _)

theorem round83 {x : Fin 10 → ℝ} (hx : Within weakLo83 weakHi83 x) :
    |avg x - 0.348| < 0.0005 ∧ round (1000 * avg x) = 348 := by
  refine ⟨?_,by simpa using nearest check83 hx⟩
  convert half_unit check83 hx using 2
  norm_num

theorem round67 {x : Fin 9 → ℝ} (hx : Within weakLo67 weakHi67 x) :
    |avg x - 0.557| < 0.0005 ∧ round (1000 * avg x) = 557 := by
  refine ⟨?_,by simpa using nearest check67 hx⟩
  convert half_unit check67 hx using 2
  norm_num

/-- Apply the result directly to functions of cycle count. These are the
same axes as in the hardware fit. The four-cycle point is excluded. -/
theorem displayed {w31 w83 w67 z31 z83 z67 : ℕ → ℝ}
    (hw31 : Within weakLo31 weakHi31 (w31 ∘ ustc))
    (hw83 : Within weakLo83 weakHi83 (w83 ∘ ustc83))
    (hw67 : Within weakLo67 weakHi67 (w67 ∘ sycamore))
    (hz31 : Within intactLo31 intactHi31 (z31 ∘ ustc))
    (hz83 : Within intactLo83 intactHi83 (z83 ∘ ustc83))
    (hz67 : Within intactLo67 intactHi67 (z67 ∘ sycamore)) :
    (∀ i, |w31 (ustc i) - z31 (ustc i)| < 0.008) ∧
    (∀ i, |w83 (ustc83 i) - z83 (ustc83 i)| < 0.008) ∧
    (∀ i, |w67 (sycamore i) - z67 (sycamore i)| < 0.008) ∧
    round (1000 * avg (w31 ∘ ustc)) = 634 ∧
    round (1000 * avg (w83 ∘ ustc83)) = 348 ∧
    round (1000 * avg (w67 ∘ sycamore)) = 557 :=
  ⟨gap31 hw31 hz31,gap83 hw83 hz83,gap67 hw67 hz67,
   (round31 hw31).2.1,(round83 hw83).2,(round67 hw67).2⟩

end Paper.Empirical.WeakRounding
