import Paper.ReviewDepthCountEuler

/-!
# Local incidence at an exposed vertex

Bookkeep all four unit directions using the two neighbouring sites of
the corresponding ray. Distinct exposed incidences inject into exposed
edges marked by one of their two ends.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)

abbrev D := Bool × Bool
abbrev Quad := Bool × Bool × Bool × Bool

def degree (q : Quad) : ℤ :=
  q.1.toNat + (q.2.1.toNat:ℤ) + q.2.2.1.toNat + q.2.2.2.toNat

def around (q : Quad) : D → Bool × Bool
  | (true,false) => (q.1,q.2.2.1)
  | (true,true) => (q.2.1,q.2.2.2)
  | (false,false) => (q.1,q.2.1)
  | (false,true) => (q.2.2.1,q.2.2.2)

def inside (q : Quad) : Finset D :=
  univ.filter fun d => around q d = (true,true) ∧ degree q ≠ 4

def outside (q : Quad) : Finset D :=
  univ.filter fun d => (around q d).1 ≠ (around q d).2

theorem local_budget (q : Quad) :
    2 * ((inside q).card + turn (degree q)) ≤ ((outside q).card:ℤ) ∧
    (degree q = 1 → (inside q).card = 0) ∧
    (degree q = 2 → (inside q).card ≤ 1) ∧
    (degree q = 3 → (inside q).card = 2) ∧
    (degree q = 1 ∨ degree q = 3 →
      (∃ e, (true,e) ∈ outside q) ∧ (∃ e, (false,e) ∈ outside q)) := by
  rcases q with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

noncomputable section
open scoped Classical

def quad (W : Finset Point) (v : Vertex) : Quad :=
  (decide (cell W v),decide (cell W (v.1-1,v.2)),decide (cell W (v.1,v.2-1)),
    decide (cell W (v.1-1,v.2-1)))

theorem degree_eq (W : Finset Point) (v : Vertex) : degree (quad W v) = occupied W v := by
  have he (p : Prop) [Decidable p] : ((decide p).toNat:ℤ) = flag p := by
    by_cases hp : p <;> simp [hp,flag]
  simp only [degree,quad,he,occupied,seen]

def rayAt (v : Vertex) (d : D) := ray d.1 d.2 (axis d.1 v) (axis (!d.1) v)
def faceAt (v : Vertex) (d : D) :=
  wall (!d.1) (axis (!d.1) v) (inward d.2 (axis d.1 v))

variable {W : Finset Point} {v : Vertex} {d : D}

theorem arm_iff :
    Arm W (rayAt v d) ↔ d ∈ inside (quad W v) := by
  have none : degree (quad W v) = 4 ↔ interior W v := by
    rw [degree_eq]
    unfold occupied seen flag ContourSplit.interior
    split_ifs <;> first | omega | tauto
  simp only [inside,mem_filter,mem_univ,true_and,ne_eq,none,rayAt,Arm,ray_shared]
  rcases d with ⟨b,e⟩
  cases b <;> cases e <;>
    simp only [rayAt,Arm,ray_shared,ray,line,axis,quad,around,inward,ContourSplit.interior,Prod.mk.injEq,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;> tauto

theorem faceAt_iff : faceAt v d ∈ boundary W ↔ d ∈ outside (quad W v) := by
  simp only [faceAt,wall_boundary_iff,outside,mem_filter,mem_univ,true_and]
  rcases d with ⟨b,e⟩
  cases b <;> cases e <;> simp only [Bool.exists_bool,Cross,quad,around,inward,line,axis,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,ne_eq,decide_eq_decide] <;> tauto

end
end Paper.ContourShape.Corners
