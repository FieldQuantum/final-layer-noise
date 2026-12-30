import Paper.RouteBondCurveCenter

/-!
# Opposite sides of the supporting line

The two dual endpoints are ordered by the varying coordinate across
the primal edge. A missing lower or upper cell is precisely a lower or
upper frame edge, respectively.
-/

set_option autoImplicit false

namespace Paper.RouteBond.Curve
open Finset unitInterval
open FinalLayer hiding Edge
open Paper.RouteDual (Edge Face cut_info)
open Paper.RouteCycle (Inc)

noncomputable section

variable {n : ℕ} {V : Finset Point} {e : Edge} {p : Point} {tag : Option Point}
  {b : Bool} {z : Plane}

def axis (e : Edge) (p : Point) := if e.1.1 = e.2.1 then p.1 else p.2

theorem axial_mid (hs : side e.1 e.2) : axial e (mid e) = (level e : ℝ) := by
  by_cases h : e.1.1 = e.2.1
  · simp only [axial,level,h,↓reduceIte,mid,segment,fixed_coord]
  simp only [axial,level,h,↓reduceIte,mid,segment,hs.2.resolve_left h,fixed_coord]

theorem axial_bounds (e : Edge) (hz : OnGrid n V z) :
    0 ≤ axial e z ∧ axial e z ≤ (n:ℝ)-1 := by
  unfold axial
  split
  · exact (grid_bounds hz).1
  exact (grid_bounds hz).2

theorem locate (n : ℕ) (V : Finset Point) (b : Bool) (hs : side e.1 e.2) :
    (endAt n V e b).map (fun f => axis e f.1) =
      if b then (if level e + 1 < n then some (level e) else none)
      else (if 0 < level e then some (level e - 1) else none) := by
  by_cases h : e.1.1 = e.2.1
  · cases b <;> simp only [endAt,RouteDual.ends,RouteDual.flat,RouteDual.base,
      RouteDual.refineCell,axis,level,h,min_self,↓reduceIte,Bool.false_eq_true] <;>
      split_ifs <;> rfl
  have h' := hs.2.resolve_left h
  cases b <;> simp only [endAt,RouteDual.ends,RouteDual.flat,RouteDual.base,
    RouteDual.refineCell,axis,level,h,h',min_self,↓reduceIte,Bool.false_eq_true] <;>
    split_ifs <;> rfl

theorem missing_level (hx : e.1 ∈ grid n) (hs : side e.1 e.2)
    (he : endAt n V e b = none) :
    if b then level e + 1 = n else level e = 0 := by
  have h := locate n V b hs
  rw [he] at h
  have hl : level e < n := by
    unfold level
    split
    · exact (grid_mem.mp hx).1
    exact (grid_mem.mp hx).2
  cases b
  · have h' : ¬ 0 < level e := by intro h'; simp [h'] at h
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  have h' : ¬ level e + 1 < n := by intro h'; simp [h'] at h
  simp only [↓reduceIte]
  omega

theorem cell_side (hs : side e.1 e.2) (he : endAt n V e b = some (p,tag))
    (hz : Interior p z) : Side e b z := by
  have h := locate n V b hs
  rw [he] at h
  have ha : ((axis e p):ℝ) < axial e z ∧ axial e z < ((axis e p):ℝ)+1 := by
    unfold axis axial
    split
    · exact hz.1
    exact hz.2
  cases b
  · have hm : level e = axis e p + 1 := by
      simp only [Bool.false_eq_true,↓reduceIte] at h
      split at h <;> simp at h
      omega
    simpa [Side,hm] using ha.2
  have hm : level e = axis e p := by
    simp only [↓reduceIte] at h
    split at h <;> simp at h
    omega
  simpa [Side,hm] using ha.1

theorem bounded_half (hv : V ⊆ grid n) (hc : e ∈ cut n V)
    (he : endAt n V e b = some (p,tag)) :
    Half n V e b (line (center (some (p,tag))) (mid e)) := by
  have h : Inc (RouteDual.ends n V) e (some (p,tag)) := by
    cases b
    · exact Or.inl he
    exact Or.inr he
  exact ⟨radius_clear hv hc h,fun t _ ht =>
    cell_side (mem_cut.mp hc).2.2 he (radius_inside hv hc h t ht)⟩

end
end Paper.RouteBond.Curve
