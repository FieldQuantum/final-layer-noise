import Paper.DepthCountPaths

/-!
# The growth factor for long and exceptional contours

After the first directed edge, the weights 176, 100, 214 are a positive
supersolution for the three successor types. The integer comparison below
is valid in either coordinate frame and for either starting parity.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Dir Finset

private def isV (r : Bool) : Dir → Bool
  | east | west => r
  | north | south => !r

private def col (P : Mode) (w : Path) : Bool :=
  decide ((if P.rotated then y w else x w) % 2 = (P.odd.toNat : ℤ))

private def pay (v c : Bool) : ℕ :=
  if v then 176 else if c then 214 else 100

private def score (P : Mode) : Path → ℕ
  | [] => 0
  | d :: w => pay (isV P.rotated d) (col P (d :: w))

private def mark (P : Mode) (d : Dir) (w : Path) : ℕ :=
  if w.getLast? = some d then score P w else 0

private def nextCol (v c : Bool) : Bool := if v then c else !c

private theorem available_eq (P : Mode) (d : Dir) (w : Path) :
    available P w d = (!isV P.rotated d || col P w) := by
  cases h : P.rotated <;> cases d <;>
    simp [available,permit,Mode.tangential,isV,col,h]

private theorem col_step (P : Mode) (w : Path) (d : Dir) :
    col P (d :: w) = nextCol (isV P.rotated d) (col P w) := by
  cases hr : P.rotated <;> cases ho : P.odd <;> cases d <;>
    simp [col,isV,nextCol,hr,ho,x,y,Bool.toNat] <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem finite_growth (r c : Bool) (d : Dir) (h : isV r d → c) :
    100 * ((directions.filter fun e => (!isV r e || c) && decide (some d ≠ some (opp e))).map
      (fun e => pay (isV r e) (nextCol (isV r e) c))).sum ≤ 214 * pay (isV r d) c := by
  cases r <;> cases c <;> cases d <;> revert h <;> decide +kernel

private theorem local_growth (P : Mode) (d : Dir) (w : Path) (hd : available P w d) :
    100 * branch P (d :: w) (score P) ≤ 214 * score P (d :: w) := by
  have hv : isV P.rotated d → col P (d :: w) := by
    intro he
    rw [col_step]
    rw [available_eq] at hd
    simpa [he,nextCol] using hd
  unfold branch extend choices
  rw [List.map_map]
  have hm (e : Dir) : (score P ∘ (fun i => i :: d :: w)) e =
      pay (isV P.rotated e) (nextCol (isV P.rotated e) (col P (d :: w))) := by
    simp only [Function.comp_apply,score, col_step P (d::w)]
  rw [funext hm]
  simp_rw [available_eq]
  exact finite_growth P.rotated (col P (d::w)) d hv

private theorem mark_growth (P : Mode) (d e : Dir) (w : Path) (he : available P w e) :
    100 * branch P (e :: w) (mark P d) ≤ 214 * mark P d (e :: w) := by
  have hm (j : Dir) : (j :: e :: w).getLast? = (e :: w).getLast? := by simp
  by_cases h : (e :: w).getLast? = some d
  · have hx : branch P (e::w) (mark P d) = branch P (e::w) (score P) := by
      unfold branch
      congr 1
      apply List.map_congr_left
      intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      simp only [mark,hm,h,if_true]
    rw [hx,mark,if_pos h]
    exact local_growth P e w he
  · have hx : branch P (e::w) (mark P d) = 0 := by
      unfold branch extend
      rw [List.map_map]
      simp [Function.comp_def,mark,hm,h]
    rw [hx,mul_zero]
    exact Nat.zero_le _

private theorem sum_marks (P : Mode) (d : Dir) (n : ℕ) :
    100 * mass P (n+2) (mark P d) ≤ 214 * mass P (n+1) (mark P d) := by
  rw [mass_succ P (n+1), ← mass_mul, ← mass_mul]
  unfold mass
  rw [← List.sum_toFinset _ (paths_nodup P (n+1)), ← List.sum_toFinset _ (paths_nodup P (n+1))]
  apply Finset.sum_le_sum
  intro t ht
  have hw := List.mem_toFinset.mp ht
  cases t with
  | nil => exact (nonempty hw).elim
  | cons e w => exact mark_growth P d e w (mem_paths.mp hw).2.1

private theorem mark_first (P : Mode) (d : Dir) : mass P 1 (mark P d) ≤ 214 := by
  unfold mass
  rw [← List.sum_toFinset _ (paths_nodup P 1)]
  by_cases hd : [d] ∈ (paths P 1).toFinset
  · rw [Finset.sum_eq_single_of_mem _ hd]
    · simp only [mark, List.getLast?_singleton, if_true, score]
      unfold pay
      split_ifs <;> decide
    · intro t ht hne
      have hw := List.mem_toFinset.mp ht
      have hl := length_path hw
      cases t with
      | nil => contradiction
      | cons e w =>
        have he : w = [] := by simpa using hl
        subst w
        have h : e ≠ d := by intro he; exact hne (by rw [he])
        simp [mark,h]
  · rw [Finset.sum_eq_zero]
    · decide
    · intro t ht
      have hl := length_path (List.mem_toFinset.mp ht)
      cases t with
      | nil => contradiction
      | cons e w =>
        have he : w = [] := by simpa using hl
        subst w
        have h : e ≠ d := by intro he; exact hd (he ▸ ht)
        simp [mark,h]

private theorem mark_bound (P : Mode) (d : Dir) (m : ℕ) :
    ((mass P m (mark P d) : ℕ) : ℝ) ≤ 100 * (214/100 : ℝ)^m := by
  induction m with
  | zero => norm_num [mass_zero,mark,score]
  | succ m ih =>
    cases m with
    | zero =>
      norm_num
      exact mark_first P d
    | succ n =>
      have h : 100*((mass P (n+2) (mark P d) : ℕ) : ℝ) ≤ 214*mass P (n+1) (mark P d) := by
        exact_mod_cast sum_marks P d n
      rw [pow_succ _ (n+1)]
      linarith only [h,ih]

/-- The bound is uniform in both the directed first edge and the starting
parity. Directions disallowed at the origin contribute zero walks. -/
theorem directed_bound (P : Mode) (d : Dir) (m : ℕ) :
    ((directedSet P d m).card : ℝ) ≤ (214/100 : ℝ)^m := by
  have hu : 100 * (directedSet P d m).card ≤ mass P m (mark P d) := by
    unfold mass directedSet
    rw [← List.sum_toFinset _ (paths_nodup P m),mul_comm,← Nat.nsmul_eq_mul,
      ← Finset.sum_const,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro w _
    unfold mark
    split
    · rename_i h
      cases w with
      | nil => simp at h
      | cons e w =>
        simp only [score,pay]
        split_ifs <;> decide
    · exact le_rfl
  have hx : 100 * ((directedSet P d m).card : ℝ) ≤ mass P m (mark P d) := by
    exact_mod_cast hu
  linarith only [hx,mark_bound P d m]

end Paper.DepthCount.Walk
