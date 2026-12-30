import Paper.DepthCountArcs

/-!
# Vertex form of the Laurent recurrence (SM S11)

The recurrence is first proved against every test function of the signed
area. An indicator gives each coefficient separately. Taking the Laurent
monomials gives precisely the vertex update in the supplement. The packed
row calculation uses the same reversal identity.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Dir Finset

/-- The alternative area convention obtained by rotating the frame. -/
def dualArea : Path → ℤ
  | [] => 0
  | east :: w | west :: w => dualArea w
  | north :: w => dualArea w + x w
  | south :: w => dualArea w - x w

theorem discrete_parts (w : Path) : dualArea w = area w + x w * y w := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp only [dualArea,area,x,y,ih] <;> ring

theorem dualArea_axis (w : Path) (hw : x w = 0 ∨ y w = 0) : dualArea w = area w := by
  rcases hw with hw|hw <;> simp [discrete_parts,hw]

namespace Laurent

abbrev Test := ℤ → ℚ

def atVertex (s t : ℤ) (f : Test) (w : Path) : ℚ :=
  if x w = s ∧ y w = t then f (area w) else 0

def vertex (P : Mode) (m : ℕ) (s t : ℤ) (f : Test) : ℚ :=
  mass P m (atVertex s t f)

def vertical (P : Mode) (s : ℤ) : Bool := P.rotated || decide (s % 2 = P.odd.toNat)

def degree (P : Mode) (s t : ℤ) : ℕ :=
  2*(P.tangential t).toNat + 2*(vertical P s).toNat

def incoming (P : Mode) (m : ℕ) (s t : ℤ) (f : Test) : ℚ :=
  (if P.tangential t then
    vertex P m (s-1) t (fun a => f (a-t)) + vertex P m (s+1) t (fun a => f (a+t))
    else 0) +
  (if vertical P s then vertex P m s (t-1) f + vertex P m s (t+1) f else 0)

private theorem vertex_full (P : Mode) (m : ℕ) (s t : ℤ) (f : Test) :
    mass P m (fun w => full P w (atVertex s t f)) = incoming P m s t f := by
  have hite (b : Bool) (g : Path → ℚ) :
      (if b then mass P m g else 0) = mass P m (fun w => if b then g w else 0) := by
    cases b
    · exact (mass_eq_zero fun _ _ => rfl).symm
    · rfl
  unfold incoming vertex
  rw [← mass_add,← mass_add,hite,hite,← mass_add]
  apply mass_congr
  intro w _
  unfold full
  congr 1
  · by_cases h : y w = t
    · simp [atVertex,area,x,y,h,show x w + 1 = s ↔ x w = s-1 by omega,
        show x w - 1 = s ↔ x w = s+1 by omega]
    · simp [atVertex,y,h]
  · by_cases h : x w = s
    · simp [atVertex,area,x,y,h,vertical,show y w + 1 = t ↔ y w = t-1 by omega,
        show y w - 1 = t ↔ y w = t+1 by omega]
    · simp [atVertex,x,h]

theorem vertex_zero (P : Mode) (s t : ℤ) (f : Test) :
    vertex P 0 s t f = if s = 0 ∧ t = 0 then f 0 else 0 := by
  simp [vertex,mass_zero,atVertex,x,y,area,eq_comm]

theorem vertex_one (P : Mode) (s t : ℤ) (f : Test) :
    vertex P 1 s t f = incoming P 0 s t f := by
  rw [← vertex_full,vertex,mass_succ,mass_zero,mass_zero,branch_nil]

theorem vertex_step (P : Mode) (m : ℕ) (s t : ℤ) (f : Test) :
    vertex P (m+2) s t f = incoming P (m+1) s t f -
      ((degree P s t - (if 2 < m+2 then 1 else 0) : ℕ) : ℚ) * vertex P m s t f := by
  have hr (d : Dir) (w : Path) :
      atVertex s t f (opp d :: d :: w) = 1 * atVertex s t f w := by
    cases d <;> simp [atVertex,opp,x,y,area]
  rw [eq_sub_iff_add_eq,← vertex_full,reversal _ _ _ _ hr]
  unfold vertex
  rw [← mass_mul]
  congr 1
  apply mass_congr
  intro w hw
  by_cases h : x w = s ∧ y w = t
  · obtain ⟨rfl,rfl⟩ := h
    rw [one_mul]
    unfold Kernel.choices Mode.degree Mode.normal degree vertical
    rw [x_parity hw, show ((↑(m+2) : ℤ) + y w) % 2 = (m + y w) % 2 by omega]
  · simp [atVertex,h]

def poly (P : Mode) (m : ℕ) (s t : ℤ) (z : ℚ) := vertex P m s t fun a => z^a

theorem poly_shift (P : Mode) (m : ℕ) (s t k : ℤ) {z : ℚ} (hz : z ≠ 0) :
    vertex P m s t (fun a => z^(a+k)) = z^k * poly P m s t z := by
  unfold poly vertex
  rw [← mass_mul]
  apply mass_congr
  intro w _
  unfold atVertex
  split <;> simp [zpow_add₀ hz,mul_comm]

theorem poly_step (P : Mode) (m : ℕ) (s t : ℤ) {z : ℚ} (hz : z ≠ 0) :
    poly P (m+2) s t z =
      ((if P.tangential t then z^(-t) * poly P (m+1) (s-1) t z +
        z^t * poly P (m+1) (s+1) t z else 0) +
       (if vertical P s then poly P (m+1) s (t-1) z + poly P (m+1) s (t+1) z else 0)) -
      ((degree P s t - (if 2 < m+2 then 1 else 0) : ℕ) : ℚ) * poly P m s t z := by
  rw [poly,vertex_step,incoming]
  simp only [sub_eq_add_neg,poly_shift _ _ _ _ _ hz]
  rfl

def onAxis (f : Test) (w : Path) : ℚ := if y w = 0 then f (area w) else 0

def tangent (f : Test) (w : Path) : ℚ := if Pack.tangentLast w then onAxis f w else 0

def axisSum (P : Mode) (m : ℕ) (f : Test) := mass P m (onAxis f)

def tangentSum (P : Mode) (m : ℕ) (f : Test) := mass P m (tangent f)

private theorem tangent_east (f : Test) (w : Path) :
    tangent f (east :: w) = onAxis f w := by
  by_cases h : y w = 0 <;> simp [tangent,Pack.tangentLast,onAxis,y,area,h]

private theorem tangent_west (f : Test) (w : Path) :
    tangent f (west :: w) = onAxis f w := by
  by_cases h : y w = 0 <;> simp [tangent,Pack.tangentLast,onAxis,y,area,h]

private theorem tangent_reversal (f : Test) (w : Path) (d : Dir) :
    tangent f (opp d :: d :: w) = tangent f (d :: w) := by
  cases d with
  | east => exact tangent_west f (east :: w)
  | west => exact tangent_east f (west :: w)
  | north | south => rfl

theorem tangent_zero (P : Mode) (f : Test) : tangentSum P 0 f = 0 := mass_zero _ _

theorem tangent_step (P : Mode) (m : ℕ) (f : Test) :
    tangentSum P (m+1) f = (if P.tangential 0 then 2 else 0) * axisSum P m f -
      tangentSum P m f := by
  have hf (w : Path) : full P w (tangent f) =
      (if P.tangential 0 then 2 else 0) * onAxis f w := by
    rw [full,tangent_east,tangent_west,show tangent f (north :: w) = 0 by rfl,
      show tangent f (south :: w) = 0 by rfl]
    by_cases h : y w = 0
    · rw [h]
      split <;> simp [two_mul]
    · simp [onAxis,h]
  unfold axisSum tangentSum
  rw [eq_sub_iff_add_eq,mass_succ,← mass_add,← mass_mul]
  apply mass_congr
  intro w hw
  rw [← hf]
  cases w with
  | nil => rw [branch_nil]; exact add_zero _
  | cons d w =>
    cases m with
    | zero => simp [paths] at hw
    | succ m => rw [branch_back (mem_paths.mp hw).2.1,tangent_reversal]

theorem tangent_forbidden {P : Mode} (h : P.tangential 0 = false) (m : ℕ) (f : Test) :
    tangentSum P m f = 0 := by
  induction m with
  | zero => exact tangent_zero _ _
  | succ m ih => simp [tangent_step,h,ih]

theorem vertex_support (P : Mode) (m : ℕ) (s t : ℤ) (f : Test)
    (hfar : m < s.natAbs + t.natAbs) : vertex P m s t f = 0 := by
  apply mass_eq_zero
  intro w hw
  have h₁ : ∀ u : Path, (x u).natAbs ≤ h u := by
    intro u
    induction u with
    | nil => decide
    | cons d u ih => cases d <;> simp only [x,h] <;> omega
  apply if_neg
  rintro ⟨rfl,rfl⟩
  have := h₁ w
  have := y_le w
  have := hv w
  have := length_path hw
  omega

theorem coefficient (P : Mode) (m : ℕ) (s t a : ℤ) :
    vertex P m s t (fun b => if b = a then 1 else 0) =
      ((paths P m).toFinset.filter fun w => x w = s ∧ y w = t ∧ area w = a).card := by
  rw [vertex,mass,← List.sum_toFinset _ (paths_nodup P m)]
  generalize (paths P m).toFinset = S
  rw [← Finset.sum_boole]
  apply sum_congr rfl
  intro w _
  simp [atVertex,ite_and]

def above (c m : ℕ) : Test := fun a => if (Kernel.cut c m : ℤ) < a then 1 else 0

theorem loop_count (c m : ℕ) :
    vertex Kernel.horizontal m 0 0 (above c m) = (loopCount c m : ℚ) := by
  rw [vertex,mass,← List.sum_toFinset _ (paths_nodup _ _),loopCount,loopSet,
    ← Finset.sum_boole]
  apply sum_congr rfl
  intro w _
  simp [atVertex,above,ite_and]

theorem arc_count (P : Mode) (c m : ℕ) (hm : 0 < m) :
    axisSum P m (above c m) - tangentSum P m (above c m) = (arcCount P c m : ℚ) := by
  rw [sub_eq_iff_eq_add,axisSum,tangentSum,mass,mass,
    ← List.sum_toFinset _ (paths_nodup P m),← List.sum_toFinset _ (paths_nodup P m),
    arcCount,arcSet,← Finset.sum_boole,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  cases w with
  | nil =>
    have := length_path (List.mem_toFinset.mp hw)
    simp at this
    omega
  | cons d w =>
    cases d <;> simp [onAxis,tangent,above,Pack.tangentLast,normalLast,ite_and]

end Laurent

end Paper.DepthCount.Walk
