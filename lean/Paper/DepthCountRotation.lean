import Paper.DepthCountBoundary

/-!
# Rotation and the two area conventions

The second boundary direction can be handled in a rotated frame with the
same initial parity. The word bijection preserves orientation, maps
tangent steps to normal steps, and interchanges the two area formulas.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Digits

open Dir Finset

def turn : Dir → Dir
  | east => north
  | north => west
  | west => south
  | south => east

def undo : Dir → Dir
  | north => east
  | west => north
  | south => west
  | east => south

def rotate (w : Path) : Path := w.map turn

theorem rotate_injective : Function.Injective rotate := by
  apply Function.LeftInverse.injective (g := List.map undo)
  intro w
  simp [rotate,List.map_map,show undo ∘ turn = id by funext d; cases d <;> rfl]

theorem rotate_surjective : Function.Surjective rotate := by
  intro w
  exact ⟨w.map undo, by
    simp [rotate,List.map_map,show turn ∘ undo = id by funext d; cases d <;> rfl]⟩

theorem x_rotate (w : Path) : x (rotate w) = -y w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change x (turn d :: rotate w) = _
    cases d <;> simp only [turn,x,y,ih] <;> omega

theorem y_rotate (w : Path) : y (rotate w) = x w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change y (turn d :: rotate w) = _
    cases d <;> simp only [turn,x,y,ih]

theorem area_rotate (w : Path) : area (rotate w) = dualArea w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change area (turn d :: rotate w) = _
    cases d <;> simp only [turn,area,dualArea,ih,y_rotate]

theorem normal_rotate (w : Path) : normalLast (rotate w) = Pack.tangentLast w := by
  cases w with
  | nil => rfl
  | cons d w => cases d <;> rfl

theorem available_rotate (p : Bool) (w : Path) (d : Dir) :
    available ⟨true,p⟩ (rotate w) (turn d) = available ⟨false,p⟩ w d := by
  cases d <;> simp [available,permit,turn,Mode.tangential,y_rotate]

theorem head_rotate (w : Path) (d : Dir) :
    (rotate w).head? ≠ some (opp (turn d)) ↔ w.head? ≠ some (opp d) := by
  cases w with
  | nil => simp [rotate]
  | cons e w => cases d <;> cases e <;> simp [rotate,opp,turn]

theorem paths_rotate (p : Bool) (w : Path) (m : ℕ) :
    rotate w ∈ paths ⟨true,p⟩ m ↔ w ∈ paths ⟨false,p⟩ m := by
  induction m generalizing w with
  | zero => simp [paths,rotate]
  | succ n ih =>
    cases w with
    | nil => simp [rotate,nonempty]
    | cons d w =>
      change turn d :: rotate w ∈ _ ↔ _
      rw [mem_paths,mem_paths,ih,available_rotate,head_rotate]

theorem vertical_arc_digit (p : Bool) {L A m : ℕ} (ha : m ≤ A) (hm : m ≤ 104)
    (h₀ : 0 < m) (a : ℕ) :
    digit m a (returns ⟨true,p⟩ L A m) =
      ((paths ⟨false,p⟩ m).toFinset.filter fun w =>
        x w = 0 ∧ Pack.tangentLast w = true ∧ dualArea w = a).card := by
  rw [arc_digit _ ha hm h₀]
  symm
  apply Finset.card_bij (fun w _ => rotate w)
  · intro w hw
    simpa only [mem_filter,List.mem_toFinset,paths_rotate,y_rotate,normal_rotate,
      area_rotate] using hw
  · exact fun _ _ _ _ e => rotate_injective e
  · intro v hv
    obtain ⟨w,rfl⟩ := rotate_surjective v
    exact ⟨w,by simpa only [mem_filter,List.mem_toFinset,paths_rotate,y_rotate,normal_rotate,
      area_rotate] using hv,rfl⟩

theorem horizontal_arc_digit (p : Bool) {L A m : ℕ} (ha : m ≤ A) (hm : m ≤ 104)
    (h₀ : 0 < m) (a : ℕ) :
    digit m a (returns ⟨false,p⟩ L A m) =
      ((paths ⟨false,p⟩ m).toFinset.filter fun w =>
        y w = 0 ∧ normalLast w = true ∧ dualArea w = a).card := by
  rw [arc_digit _ ha hm h₀]
  congr 1
  ext w
  by_cases hy : y w = 0
  · simp [dualArea_axis w (.inr hy)]
  · simp [hy]

theorem closed_digit {L A m : ℕ} (hl : m ≤ L) (hm : m ≤ 104) (a : ℕ) :
    digit m a (visit Kernel.horizontal L A m 0 0) =
      ((paths Kernel.horizontal m).toFinset.filter fun w =>
        x w = 0 ∧ y w = 0 ∧ dualArea w = a).card := by
  rw [loop_digit hl hm]
  congr 1
  ext w
  by_cases hy : y w = 0
  · simp [dualArea_axis w (.inr hy)]
  · simp [hy]

def sumVertical (p : Bool) (L A m : ℕ) :=
  ∑ t ∈ Icc (-(m:ℤ)) m, visit ⟨false,p⟩ L A m 0 t

def tanVertical (p : Bool) (L A : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p then 0 else
      move (2*sumVertical p L A n - tanVertical p L A n) (delta (n+1) n)

def returnsVertical (p : Bool) (L A m : ℕ) :=
  sumVertical p L A m - tanVertical p L A m

theorem sumVertical_eq (p : Bool) {L A m : ℕ} (hm : m ≤ A) :
    sumVertical p L A m = sumAxis ⟨true,p⟩ L A m := by
  have hn (t : ℤ) : needed L A m 0 t := by
    simp only [needed,decide_eq_true_eq]
    right
    simpa using hm
  rw [axis_eq _ hm]
  let S := (paths ⟨false,p⟩ m).toFinset.filter fun w => x w = 0
  trans value m S
  · simp only [S,sumVertical,visit_eq _ (hn _),packed,vertices,value,sum_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro w hw
    have hi : y w ∈ Icc (-(m:ℤ)) m := by
      have := row_bound (List.mem_toFinset.mp hw)
      rw [mem_Icc]
      omega
    rw [sum_eq_single_of_mem _ hi]
    · simp
    · intro t _ h
      simp [Ne.symm h]
  · apply Finset.sum_bij (fun w _ => rotate w)
    · intro w hw
      simpa only [S,Pack.axis,mem_filter,List.mem_toFinset,paths_rotate,y_rotate] using hw
    · exact fun _ _ _ _ e => rotate_injective e
    · intro v hv
      obtain ⟨w,rfl⟩ := rotate_surjective v
      exact ⟨w,by
        simpa only [S,Pack.axis,mem_filter,List.mem_toFinset,paths_rotate,y_rotate] using hv,rfl⟩
    · intro w hw
      rw [area_rotate,dualArea_axis w (.inl (mem_filter.mp hw).2)]

theorem tanVertical_eq (p : Bool) {L A m : ℕ} (hm : m ≤ A) :
    tanVertical p L A m = tanAxis ⟨true,p⟩ L A m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    have hn : n ≤ A := by omega
    rw [tanVertical,tanAxis,sumVertical_eq p hn,ih hn]
    cases p <;> rfl

theorem returnsVertical_eq (p : Bool) {L A m : ℕ} (hm : m ≤ A) :
    returnsVertical p L A m = returns ⟨true,p⟩ L A m := by
  rw [returnsVertical,returns,sumVertical_eq p hm,tanVertical_eq p hm]

/-- The two-frame test of the independent depth audit. The comparison
holds for all nonnegative area indices, including omitted leading zeros. -/
theorem direct_small (p : Bool) {m : ℕ} (hm : m ≤ 12) (h₀ : 0 < m) (a : ℕ) :
    digit m a (visit Kernel.horizontal 12 12 m 0 0) =
      ((paths Kernel.horizontal m).toFinset.filter fun w =>
        x w = 0 ∧ y w = 0 ∧ dualArea w = a).card ∧
    digit m a (returns ⟨false,p⟩ (if p then 0 else 12) 12 m) =
      ((paths ⟨false,p⟩ m).toFinset.filter fun w =>
        y w = 0 ∧ normalLast w = true ∧ dualArea w = a).card ∧
    digit m a (returnsVertical p (if p then 0 else 12) 12 m) =
      ((paths ⟨false,p⟩ m).toFinset.filter fun w =>
        x w = 0 ∧ Pack.tangentLast w = true ∧ dualArea w = a).card := by
  rw [returnsVertical_eq p hm]
  exact ⟨closed_digit hm (by omega) a,horizontal_arc_digit p hm (by omega) h₀ a,
    vertical_arc_digit p hm (by omega) h₀ a⟩

theorem script_loops {m : ℕ} (hm : m ≤ 104) (c : ℕ) :
    accepted c m (visit ⟨false,false⟩ 104 56 m 0 0) = loopCount c m :=
  accepted_loops hm hm c

theorem script_arcs {m : ℕ} (hm : m ≤ 56) (h₀ : 0 < m) (c : ℕ) :
    max (max (accepted c m (returns ⟨false,false⟩ 104 56 m))
      (accepted c m (returns ⟨false,true⟩ 0 56 m)))
      (max (accepted c m (returnsVertical false 104 56 m))
        (accepted c m (returnsVertical true 0 56 m))) =
      maxArcCount c m := by
  simp only [returnsVertical_eq _ hm,accepted_arcs _ hm (by omega : m ≤ 104) h₀,
    maxArcCount]

end Paper.DepthCount.Walk.Digits
