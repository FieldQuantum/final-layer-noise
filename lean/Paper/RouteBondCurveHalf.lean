import Paper.RouteBondCurveSide

/-!
# Routing the exterior dual edge and drawing every half edge

From the exterior vertex at (-1,-1), travel along the enlarged frame,
then turn toward the primal edge midpoint perpendicular to its side.
Only this final midpoint belongs to the embedded graph.
-/

set_option autoImplicit false

namespace Paper.RouteBond.Curve
open Finset unitInterval
open FinalLayer hiding Edge
open Paper.RouteDual (Edge Face cut_info)

noncomputable section

variable {n : ℕ} {V : Finset Point} {e : Edge} {b : Bool} {z : Plane}

private def put (e : Edge) (k : ℝ) (q : Plane) : Plane :=
  if e.1.1 = e.2.1 then (k,q.2) else (q.1,k)

private def outer (n : ℕ) (b : Bool) : ℝ := if b then n else -1

private def approach (n : ℕ) (e : Edge) (b : Bool) :=
  put e (outer n b) (mid e)

private def around (n : ℕ) (e : Edge) (b : Bool) : Path (center none) (approach n e b) :=
  let turn := put e (outer n b) (center none)
  (line (center none) turn).trans (line turn (approach n e b))

private theorem axial_line (e : Edge) (q r : Plane) (t : I) :
    axial e (line q r t) = blend t (axial e q) (axial e r) := by
  unfold axial
  split <;> rfl

private theorem axial_put (e : Edge) (q : Plane) (k : ℝ) :
    axial e (put e k q) = k := by
  unfold axial put
  split <;> rfl

private theorem first_clear (n : ℕ) (V : Finset Point) (e : Edge) (b : Bool) (t : I) :
    ¬ OnGrid n V (line (center none) (put e (outer n b) (center none)) t) := by
  intro hz
  have h := grid_bounds hz
  by_cases he : e.1.1 = e.2.1
  · have h' := h.2.1
    simp only [line_apply,put,he,↓reduceIte,center,blend] at h'
    linarith
  have h' := h.1.1
  simp only [line_apply,put,he,↓reduceIte,center,blend] at h'
  linarith

private theorem around_clear (n : ℕ) (V : Finset Point) (e : Edge) (b : Bool) (t : I) :
    ¬ OnGrid n V (around n e b t) := by
  unfold around
  rw [Path.trans_apply]
  split
  · exact first_clear _ _ _ _ _
  intro h
  have hh := axial_bounds e h
  rw [axial_line,approach,axial_put,axial_put] at hh
  cases b <;> simp only [blend,outer,Bool.false_eq_true,↓reduceIte] at hh <;> linarith

private theorem approach_side (hv : V ⊆ grid n) (hc : e ∈ cut n V)
    (he : endAt n V e b = none) (t : I) (ht : t.val < 1) :
    Side e b (line (approach n e b) (mid e) t) := by
  obtain ⟨hx,_,_,hs,_⟩ := cut_info hv hc
  have hl := missing_level hx hs he
  unfold Side
  rw [axial_line,approach,axial_put,axial_mid hs]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte] at hl
    simp only [Bool.false_eq_true,↓reduceIte,hl,outer,blend,Nat.cast_zero]
    linarith
  simp only [↓reduceIte] at hl
  have he' : (level e : ℝ) + 1 = n := by exact_mod_cast hl
  simp only [outer,↓reduceIte,blend,← he']
  linarith

private theorem exterior_clear (hv : V ⊆ grid n) (hc : e ∈ cut n V)
    (he : endAt n V e b = none) (h : Side e b z) : ¬ OnGrid n V z := by
  intro hz
  obtain ⟨hx,_,_,hs,_⟩ := cut_info hv hc
  have hl := missing_level hx hs he
  have ha := axial_bounds e hz
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte] at hl
    simp only [Side,Bool.false_eq_true,↓reduceIte,hl,Nat.cast_zero] at h
    exact (not_lt_of_ge ha.1) h
  simp only [↓reduceIte] at hl
  have he' : (level e : ℝ) + 1 = n := by exact_mod_cast hl
  simp only [Side,↓reduceIte] at h
  linarith

theorem exterior_half (hv : V ⊆ grid n) (hc : e ∈ cut n V) (he : endAt n V e b = none) :
    Half n V e b ((around n e b).trans (line (approach n e b) (mid e))) := by
  constructor
  · intro t ht
    rw [Path.trans_apply]
    split
    · exact around_clear _ _ _ _ _
    exact exterior_clear hv hc he (approach_side hv hc he _ (by dsimp; linarith))
  intro t h ht
  rw [Path.trans_apply,dif_neg (not_le_of_gt h)]
  exact approach_side hv hc he _ (by dsimp; linarith)

/-- Every prescribed face supplies a continuous path to the midpoint
from its own side, avoiding all vertices and edges before arrival. -/
theorem half_edge (hv : V ⊆ grid n) (he : e ∈ cut n V) (b : Bool) :
    ∃ γ : Path (center (endAt n V e b)) (mid e), Half n V e b γ := by
  cases h : endAt n V e b with
  | none => exact ⟨_,exterior_half hv he h⟩
  | some p => exact ⟨_,bounded_half hv he h⟩

end
end Paper.RouteBond.Curve
