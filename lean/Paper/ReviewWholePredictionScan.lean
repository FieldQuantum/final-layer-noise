import Paper.ReviewWholePrediction
import Paper.ReviewIterateSampling
import Paper.ReviewTensorCoupling

/-!
# S9. Exact inverse draws for the two sampling steps

The strict test after subtracting a weight is the right-sided inverse
draw. For a uniform variate on [0,1) the interval of each entry has
length proportional to its weight. At a cumulative breakpoint the scan
skips all zero weights. These are exact real-arithmetic statements.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Prediction

open Finset MeasureTheory Paper.ReviewIterate Paper.ReviewTensor
open scoped Classical
noncomputable section

section Scan

variable {J : Type} {w : J → ℝ}

private theorem scan_mem {ys : List J} {u : ℝ} {j : J}
    (h : Sampling.right w ys u = some j) : j ∈ ys := by
  induction ys generalizing u with
  | nil => simp [Sampling.right] at h
  | cons k ks ih =>
    rw [Sampling.right] at h
    split at h
    · exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem scan_pos (ys : List J) {u : ℝ}
    (h₀ : 0 ≤ u) (h₁ : u < Sampling.mass w ys) :
    ∃ j, Sampling.right w ys u = some j ∧ 0 < w j := by
  induction ys generalizing u with
  | nil => exact (not_le.mpr h₁ h₀).elim
  | cons j js ih =>
    rw [Sampling.right]
    split
    · next h => exact ⟨j,rfl,h₀.trans_lt h⟩
    · next h =>
        rw [Sampling.mass] at h₁
        exact ih (sub_nonneg.mpr (le_of_not_gt h)) (by linarith)

private theorem scan_iff (hw : ∀ j, 0 ≤ w j) (xs ys : List J) (j : J)
    (hn : (xs ++ j :: ys).Nodup) {u : ℝ} (hu : 0 ≤ u) :
    Sampling.right w (xs ++ j :: ys) u = some j ↔
      Sampling.mass w xs ≤ u ∧ u < Sampling.mass w xs + w j := by
  obtain ⟨_,hy,hd⟩ := List.nodup_append.mp hn
  have hx : j ∉ xs := fun h => hd h List.mem_cons_self
  have hny := (List.nodup_cons.mp hy).1
  rcases lt_or_ge u (Sampling.mass w xs) with h | h
  · rw [Sampling.right_first xs _ hu h]
    exact iff_of_false (fun he => hx (scan_mem he)) (fun he => not_le.mpr h he.1)
  rw [Sampling.right_skip hw xs _ h,Sampling.right]
  split
  · next hs => exact iff_of_true rfl ⟨h,by linarith⟩
  · next hs => exact iff_of_false (fun he => hny (scan_mem he)) (fun he => by linarith [he.2])

private theorem list_mass (w : J → ℝ) (xs : List J) (hn : xs.Nodup) :
    Sampling.mass w xs = ∑ j ∈ xs.toFinset, w j := by
  induction xs with
  | nil => simp [Sampling.mass]
  | cons j js ih =>
    obtain ⟨hj,hjs⟩ := List.nodup_cons.mp hn
    rw [Sampling.mass,ih hjs,List.toFinset_cons,sum_insert (by simpa using hj)]

variable [Fintype J]

/-- An arbitrary enumeration of the full assignments, without repetitions. -/
def Enumerates (xs : List J) : Prop := xs.Nodup ∧ ∀ j, j ∈ xs

private theorem total_mass (w : J → ℝ) {xs : List J} (hx : Enumerates xs) :
    Sampling.mass w xs = ∑ j, w j := by
  have he : xs.toFinset = univ := by
    ext j
    simp [hx.2 j]
  rw [list_mass w xs hx.1,he]

/-- The real-valued law of the first strictly exceeding cumulative sum. -/
def scanLaw (w : J → ℝ) (xs : List J) (j : J) :=
  unitDraw.real {u | Sampling.right w xs (u * (∑ k, w k)) = some j}

theorem scan_success (hm : 0 < ∑ j, w j)
    {xs : List J} (hx : Enumerates xs) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ j, Sampling.right w xs (u * (∑ k, w k)) = some j ∧ 0 < w j := by
  apply scan_pos xs (mul_nonneg hu.1 hm.le)
  rw [total_mass w hx]
  exact mul_lt_of_lt_one_left hm hu.2

theorem scan_probability (hw : ∀ j, 0 ≤ w j) (hm : 0 < ∑ j, w j)
    {xs : List J} (hx : Enumerates xs) (j : J) :
    scanLaw w xs j = w j / (∑ k, w k) := by
  obtain ⟨as,bs,rfl⟩ := List.mem_iff_append.mp (hx.2 j)
  let M := ∑ k, w k
  let L := Sampling.mass w as
  have hL : 0 ≤ L := Sampling.mass_nonneg hw _
  have hU : L + w j ≤ M := by
    have h := total_mass w hx
    rw [Sampling.mass_append,Sampling.mass] at h
    dsimp only [L,M]
    linarith [Sampling.mass_nonneg hw bs]
  have he : {u | Sampling.right w (as ++ j :: bs) (u*M) = some j} ∩
      Set.Ico (0 : ℝ) 1 = Set.Ico (L/M) ((L+w j)/M) := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_Ico]
    constructor
    · rintro ⟨hu,h₀,_⟩
      obtain ⟨hl,hr⟩ := (scan_iff hw as bs j hx.1 (mul_nonneg h₀ hm.le)).mp hu
      exact ⟨(div_le_iff₀ hm).mpr hl,(lt_div_iff₀ hm).mpr hr⟩
    · rintro ⟨hl,hr⟩
      have h₀ := (div_nonneg hL hm.le).trans hl
      have h₁ := hr.trans_le ((div_le_one hm).mpr hU)
      exact ⟨(scan_iff hw as bs j hx.1 (mul_nonneg h₀ hm.le)).mpr
        ⟨(div_le_iff₀ hm).mp hl,(lt_div_iff₀ hm).mp hr⟩,h₀,h₁⟩
  rw [scanLaw,unitDraw,measureReal_restrict_apply' measurableSet_Ico,he,
    Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (hw j)) hm.le),← sub_div,add_sub_cancel_left]

end Scan

section TwoDraws
variable {Ω A B J C : Type} [Fintype Ω] [Fintype J] (V : View Ω A B J C)
  {P : Ω → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
  {words : List Ω} {lasts : List J}

include hp hs in
theorem full_scan (hw : Enumerates words) (x : Ω) :
    scanLaw P words x = P x := by
  rw [scan_probability hp (by rw [hs]; exact zero_lt_one) hw,hs,div_one]

include hp in
theorem last_scan (hl : Enumerates lasts) (x : Ω) (hx : 0 < P x) (j : J) :
    scanLaw (t V P (V.middle x)) lasts j = redraw V P x j := by
  have hm := (input_support V hp x hx).2
  rw [redraw,if_pos hm]
  exact scan_probability (t_nonneg V hp _) hm hl j

include hp hs in
/-- For all pairs of uniform inputs in [0,1), each scan terminates at a
positive entry, including when the input equals a cumulative breakpoint. -/
theorem scans_succeed (hw : Enumerates words) (hl : Enumerates lasts)
    {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    ∃ x j, Sampling.right P words (u * (∑ y, P y)) = some x ∧
      Sampling.right (t V P (V.middle x)) lasts (v * mass V P (V.middle x)) = some j ∧
      0 < pre V P (V.middle x) (V.first x) ∧ 0 < mass V P (V.middle x) ∧
      0 < tail V P (V.middle x) (V.keep j) := by
  obtain ⟨x,hx,hpx⟩ := scan_success (w := P) (by rw [hs]; exact zero_lt_one) hw hu
  obtain ⟨ha,hb⟩ := input_support V hp x hpx
  obtain ⟨j,hj,hpj⟩ := scan_success (w := t V P (V.middle x)) hb hl hv
  exact ⟨x,j,hx,hj,ha,hb,tail_support V hp _ _ hpj⟩

/-- One independent uniform for each scan, with the second scan skipped
if either exterior observation is erased. -/
def scanDriver (P : Ω → ℝ) (words : List Ω) (lasts : List J) (z : B × C × A) :=
  if erased V then exact V (scanLaw P words) z else
    ∑ x, scanLaw P words x * ∑ j, if (V.middle x, V.keep j, V.first x) = z then
      scanLaw (t V P (V.middle x)) lasts j else 0

include hp hs in
theorem scan_driver (hw : Enumerates words) (hl : Enumerates lasts) :
    scanDriver V P words lasts = driver V P := by
  funext z
  rw [scanDriver,funext (full_scan hp hs hw),driver]
  split
  · rfl
  · refine sum_congr rfl fun x _ => ?_
    rcases (hp x).eq_or_lt with h | h
    · rw [← h,zero_mul,zero_mul]
    · simp only [last_scan V hp hl x h]

end TwoDraws
end
end Paper.Empirical.Patch.Prediction
