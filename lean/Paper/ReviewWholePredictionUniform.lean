import Paper.ReviewWholePredictionScan
import Paper.ReviewWholePredictionPatch

/-!
# S9. A pointwise sampler driven by two independent continuous uniforms

This connects the finite shortcut law to a deterministic function of its
two variates. A failure is represented by none. On the two half-open
unit intervals failure is impossible, and the probability of every output
is computed under the product of the two uniform measures.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Prediction

open Finset MeasureTheory Paper.ReviewIterate Paper.ReviewTensor
open scoped Classical
noncomputable section

section Inverse

variable {J Z : Type}

private theorem step_measurable (w : J → ℝ) (xs : List J) (j : J)
    {f : ℝ → ℝ} (hf : Continuous f) :
    MeasurableSet {u | Sampling.right w xs (f u) = some j} := by
  induction xs generalizing f with
  | nil => simp [Sampling.right]
  | cons k ks ih =>
    have he : {u | Sampling.right w (k :: ks) (f u) = some j} =
        ({u | f u < w k} ∩ {u : ℝ | k = j}) ∪
        ({u | f u < w k}ᶜ ∩ {u | Sampling.right w ks (f u - w k) = some j}) := by
      ext u
      by_cases h : f u < w k <;> simp [Sampling.right,h]
    have hm : MeasurableSet {u | f u < w k} := (isOpen_lt hf continuous_const).measurableSet
    have hc : MeasurableSet {u : ℝ | k = j} := by by_cases h : k = j <;> simp [h]
    rw [he]
    exact (hm.inter hc).union (hm.compl.inter (ih (hf.sub continuous_const)))

variable [Fintype J]

def inverse (w : J → ℝ) (xs : List J) (u : ℝ) :=
  Sampling.right w xs (u * (∑ k, w k))

private theorem inverse_measurable (w : J → ℝ) (xs : List J) (j : J) :
    MeasurableSet {u | inverse w xs u = some j} :=
  step_measurable w xs j (continuous_id.mul continuous_const)

private theorem inverse_map [DecidableEq Z] (w : J → ℝ) (xs : List J) (f : J → Z) (z : Z) :
    MeasurableSet {u | (inverse w xs u).map f = some z} ∧
    unitDraw.real {u | (inverse w xs u).map f = some z} =
      ∑ j, if f j = z then scanLaw w xs j else 0 := by
  let S := fun j => {u | inverse w xs u = some j} ∩ {u : ℝ | f j = z}
  have hm (j : J) : MeasurableSet (S j) :=
    (inverse_measurable w xs j).inter (by by_cases h : f j = z <;> simp [h])
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (Option.some.inj (a.1.symm.trans b.1))
  have he : {u | (inverse w xs u).map f = some z} = ⋃ j, S j := by
    ext u
    cases h : inverse w xs u <;> simp [S,h]
  rw [he,measureReal_iUnion_fintype hd hm]
  refine ⟨MeasurableSet.iUnion hm,sum_congr rfl fun j _ => ?_⟩
  by_cases h : f j = z <;> simp [S,h,scanLaw,inverse]

private theorem inverse_bind (w : J → ℝ) (xs : List J) (f : J → ℝ → Option Z) (z : Z)
    (hf : ∀ j, MeasurableSet {v | f j v = some z}) :
    (unitDraw.prod unitDraw).real {uv | (inverse w xs uv.1).bind (fun j => f j uv.2) = some z} =
      ∑ j, scanLaw w xs j * unitDraw.real {v | f j v = some z} := by
  let S := fun j => {u | inverse w xs u = some j} ×ˢ {v | f j v = some z}
  have hm (j : J) : MeasurableSet (S j) := (inverse_measurable w xs j).prod (hf j)
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (Option.some.inj (a.1.symm.trans b.1))
  have he : {uv : ℝ × ℝ | (inverse w xs uv.1).bind (fun j => f j uv.2) = some z} =
      ⋃ j, S j := by
    ext uv
    cases h : inverse w xs uv.1 <;> simp [S,h]
  rw [he,measureReal_iUnion_fintype hd hm]
  exact sum_congr rfl fun j _ => measureReal_prod_prod _ _

end Inverse

section Run
variable {Ω A B J C : Type} [Fintype Ω] [Fintype J] (V : View Ω A B J C)
  (P : Ω → ℝ) (words : List Ω) (lasts : List J)

/-- Keep the first variate's observed prefix. In the active branch the
second variate draws the whole last block before restricting it. -/
def run (uv : ℝ × ℝ) : Option (B × C × A) :=
  (inverse P words uv.1).bind fun x =>
    if erased V then some (read V x) else
      (inverse (t V P (V.middle x)) lasts uv.2).map fun j =>
        (V.middle x,V.keep j,V.first x)

theorem run_probability (z : B × C × A) :
    (unitDraw.prod unitDraw).real {uv | run V P words lasts uv = some z} =
      scanDriver V P words lasts z := by
  unfold run scanDriver
  by_cases he : erased V
  · simp only [if_pos he]
    rw [inverse_bind P words (fun x _ => some (read V x)) z
      (by intro x; by_cases h : read V x = z <;> simp [h])]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : read V x = z <;> simp [h]
  · simp only [if_neg he]
    let f (x : Ω) (v : ℝ) := (inverse (t V P (V.middle x)) lasts v).map
      fun j => (V.middle x,V.keep j,V.first x)
    have hm (x : Ω) := inverse_map (t V P (V.middle x)) lasts
      (fun j => (V.middle x,V.keep j,V.first x)) z
    rw [inverse_bind P words f z (fun x => (hm x).1)]
    exact sum_congr rfl fun x _ => congrArg (scanLaw P words x * ·) (hm x).2

variable {P words lasts} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
  (hw : Enumerates words) (hl : Enumerates lasts)
include hp hs hw hl

theorem run_success {uv : ℝ × ℝ} (hu : uv.1 ∈ Set.Ico (0 : ℝ) 1)
    (hv : uv.2 ∈ Set.Ico (0 : ℝ) 1) : ∃ z, run V P words lasts uv = some z := by
  obtain ⟨x,j,hx,hj,_⟩ := scans_succeed V hp hs hw hl hu hv
  change inverse P words uv.1 = some x at hx
  change inverse (t V P (V.middle x)) lasts uv.2 = some j at hj
  rw [run,hx,Option.some_bind]
  split
  · exact ⟨_,rfl⟩
  · rw [hj]
    exact ⟨_,rfl⟩

/-- For any actual return value the proposal support condition holds
pointwise, without an exceptional set of uniform draws. -/
theorem run_supported {uv : ℝ × ℝ} (hu : uv.1 ∈ Set.Ico (0 : ℝ) 1)
    (hv : uv.2 ∈ Set.Ico (0 : ℝ) 1) {z : B × C × A}
    (hz : run V P words lasts uv = some z) : 0 < driver V P z := by
  obtain ⟨x,hx,hpx⟩ := scan_success (w := P) (by rw [hs]; exact zero_lt_one) hw hu
  change inverse P words uv.1 = some x at hx
  rw [run,hx,Option.some_bind] at hz
  obtain ⟨ha,hb⟩ := input_support V hp x hpx
  by_cases he : erased V
  · rw [if_pos he] at hz
    obtain rfl := Option.some.inj hz
    rw [driver,if_pos he,exact]
    have h := single_le_sum (f := fun y => if read V y = read V x then P y else 0)
      (fun y _ => ite_nonneg (hp y) le_rfl) (mem_univ x)
    simp only [if_true] at h
    exact hpx.trans_le h
  · obtain ⟨j,hj,hpj⟩ := scan_success (w := t V P (V.middle x)) hb hl hv
    change inverse (t V P (V.middle x)) lasts uv.2 = some j at hj
    rw [if_neg he,hj] at hz
    change some (V.middle x,V.keep j,V.first x) = some z at hz
    obtain rfl := Option.some.inj hz
    rw [driver_eq_block V hp,block]
    dsimp only
    rw [if_pos hb]
    exact mul_pos ha (div_pos (tail_support V hp _ _ hpj) hb)

/-- Both the target and proposal may have zeros. At the actual output
the array formula equals their likelihood ratio, including its zero
value if the target does not support that output. -/
theorem run_ratio {uv : ℝ × ℝ} (hu : uv.1 ∈ Set.Ico (0 : ℝ) 1)
    (hv : uv.2 ∈ Set.Ico (0 : ℝ) 1) {z : B × C × A}
    (hz : run V P words lasts uv = some z) :
    ratio V P z = exact V P z / driver V P z :=
  matched_ratio V hp z (run_supported V hp hs hw hl hu hv hz).ne'

theorem run_block (z : B × C × A) :
    (unitDraw.prod unitDraw).real {uv | run V P words lasts uv = some z} = block V P z := by
  rw [run_probability,scan_driver V hp hs hw hl,driver_eq_block V hp]

end Run

/-- The two-uniform implementation, in the original physical row window. -/
theorem run_proposal {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}
    (e : X ↪ Circuit.Site L) (T : Finset X) (r w : ℕ)
    {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1)
    {words : List (X → Bool)} {lasts : List (Split.Bits (lastRow e r w))}
    (hw : Enumerates words) (hl : Enumerates lasts) (z : Split.Bits T) :
    (unitDraw.prod unitDraw).real {uv |
      run (wireView (Split.early e T r w) (Split.late e T r) (lastRow e r w)) P words lasts uv
        = some (Split.cut T (Split.early e T r w) (Split.late e T r) z)} = proposal P e T w z := by
  rw [run_probability,scan_driver _ hp hs hw hl]
  exact congrFun (row_proposal e T r w hp hs hRows) z

end
end Paper.Empirical.Patch.Prediction
