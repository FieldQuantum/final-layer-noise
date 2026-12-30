import Paper.DepthCountRows
import Paper.DepthCountNumerics

/-!
# The contour counts appearing in the pressure bound

The sets here consist of actual sequences of directed unit steps.
A fixed first edge means the last entry of the reverse list. The
short-contour test uses a certified integer threshold.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Dir Finset

theorem paths_nodup (P : Mode) (n : ℕ) : (paths P n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,List.nodup_flatMap]
    constructor
    · intro w _
      apply List.Nodup.map
      · exact fun _ _ e => (List.cons.inj e).1
      · exact List.Nodup.filter _ (by decide : directions.Nodup)
    · apply List.Pairwise.imp _ ih
      intro u w h
      apply List.disjoint_left.mpr
      intro t ht hw
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨e,_,he⟩ := List.mem_map.mp hw
      exact h (List.cons.inj he).2.symm

def normalLast : Path → Bool
  | north :: _ | south :: _ => true
  | _ => false

def loopSet (c m : ℕ) : Finset Path :=
  (paths Kernel.horizontal m).toFinset.filter fun w =>
    x w = 0 ∧ y w = 0 ∧ (Kernel.cut c m : ℤ) < area w

def arcSet (P : Mode) (c m : ℕ) : Finset Path :=
  (paths P m).toFinset.filter fun w =>
    y w = 0 ∧ normalLast w = true ∧ (Kernel.cut c m : ℤ) < area w

def directedSet (P : Mode) (d : Dir) (m : ℕ) : Finset Path :=
  (paths P m).toFinset.filter fun w => w.getLast? = some d

def loopCount (c m : ℕ) := (loopSet c m).card

def arcCount (P : Mode) (c m : ℕ) := (arcSet P c m).card

def maxArcCount (c m : ℕ) :=
  max (max (arcCount ⟨false,false⟩ c m) (arcCount ⟨false,true⟩ c m))
    (max (arcCount ⟨true,false⟩ c m) (arcCount ⟨true,true⟩ c m))

@[simp] theorem mem_loopSet {c m : ℕ} {w : Path} :
    w ∈ loopSet c m ↔ w ∈ paths Kernel.horizontal m ∧
      x w = 0 ∧ y w = 0 ∧ (Kernel.cut c m : ℤ) < area w := by
  simp [loopSet]

@[simp] theorem mem_arcSet {P : Mode} {c m : ℕ} {w : Path} :
    w ∈ arcSet P c m ↔ w ∈ paths P m ∧
      y w = 0 ∧ normalLast w = true ∧ (Kernel.cut c m : ℤ) < area w := by
  simp [arcSet]

@[simp] theorem mem_directedSet {P : Mode} {d : Dir} {m : ℕ} {w : Path} :
    w ∈ directedSet P d m ↔ w ∈ paths P m ∧ w.getLast? = some d := by
  simp [directedSet]

theorem arc_le_max (P : Mode) (c m : ℕ) : arcCount P c m ≤ maxArcCount c m := by
  rcases P with ⟨r,p⟩
  cases r <;> cases p <;> simp [maxArcCount,le_max_iff]

theorem cut_lt {c m : ℕ} {A : ℤ}
    (ha : (c : ℝ)/1000 * m < (A : ℝ) * Real.log 2) :
    (Kernel.cut c m : ℤ) < A := by
  by_contra! he
  have hk := Nat.div_mul_le_self (c*m*1000000) 693147181
  have ht : (Kernel.cut c m : ℝ) * 693147181 ≤ (c : ℝ) * m * 1000000 := by
    unfold Kernel.cut
    exact_mod_cast hk
  have hu : Real.log 2 ≤ 693147181/1000000000 := by
    linarith only [Real.log_two_lt_d9]
  have hv : (A : ℝ) ≤ Kernel.cut c m := by exact_mod_cast he
  have hl := mul_le_mul_of_nonneg_right hv (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hd := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (Kernel.cut c m))
  linarith only [ha,ht,hl,hd]

end Paper.DepthCount.Walk
