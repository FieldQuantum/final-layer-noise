import Paper.DepthGeometryGridBounds
import Paper.DepthGeometryCut
import Paper.DepthNumbers
import Mathlib.Data.Real.Sqrt

/-!
# The recorded information for the first passing shell rectangle
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical
open Paper.DepthNumbers

def lowerCell (K w j : ℕ) := w*K-j
def upperCell (N K w j : ℕ) := min (N*K) ((w+1)*K+j)

/-- The clipped rectangle in cell coordinates. -/
def window (N K : ℕ) (v : Point) (j : ℕ) : Box :=
  ⟨fun b => lowerCell K (coord b v) j,
    fun b => upperCell N K (coord b v) j - 1⟩

variable {N K L ℓ : ℕ}

/-- The corresponding rectangle in physical site coordinates. -/
def region (P : Partition L (N*K) ℓ) (v : Point) (j : ℕ) : Box :=
  ⟨fun b => P.cut b (lowerCell K (coord b v) j),
    fun b => P.cut b (upperCell N K (coord b v) j) - 1⟩

def faces : Finset Face :=
  {⟨true,false⟩, ⟨true,true⟩, ⟨false,false⟩, ⟨false,true⟩}

@[simp] theorem mem_faces (f : Face) : f ∈ faces := by
  obtain ⟨b,h⟩ := f
  cases b <;> cases h <;> decide

def Face.bound (f : Face) (R : Box) : ℕ :=
  if f.high then R.hi f.normal else R.lo f.normal

def onFace (N K : ℕ) (v : Point) (j : ℕ) (f : Face) (c : Point) : Prop :=
  f.artificial (N*K) (window N K v j) ∧ coord f.normal c = f.bound (window N K v j)

def Partition.incidence {M : ℕ} (P : Partition L M ℓ) (f : Face) (c : Point) : Incidence :=
  ⟨f,(P.tile c).lo (!f.normal),(P.tile c).hi (!f.normal)⟩


/-- Boundary incidences of the cells in `D`. A corner contributes one
incidence for each artificial side it meets. -/
def signs (P : Partition L (N*K) ℓ) (v : Point) (j : ℕ) (D : Finset Point) :
    Finset Incidence :=
  faces.biUnion fun f => (D.filter (onFace N K v j f)).image (P.incidence f)

def incidences (P : Partition L (N*K) ℓ) (v : Point) (j : ℕ) : Finset Incidence :=
  signs P v j (window N K v j).sites

def occupied (P : Partition L (N*K) ℓ) (v : Point) (X : Finset Point) (j : ℕ) :
    Finset Point :=
  (X ∩ (region P v j).sites).image P.cell

structure Record where
  j : ℕ
  k : ℕ
  I : Finset Incidence
  deriving DecidableEq

/-- A record omits the population `k` when its incidence set is empty. -/
def record (P : Partition L (N*K) ℓ) (v : Point) (X : Finset Point) (j : ℕ) : Record :=
  let D := occupied P v X j
  let I := signs P v j D
  ⟨j,if I = ∅ then 0 else D.card,I⟩

/-- All output sites in the rectangle except the missed shell and the
prescribed empty artificial boundary cells. -/
def eligible (P : Partition L (N*K) ℓ) (v : Point) (Z : Finset Point) (ξ : Record) :
    Finset Point :=
  (region P v ξ.j).sites.filter fun x => x ∉ Z ∧
    ∀ f, onFace N K v ξ.j f (P.cell x) → P.incidence f (P.cell x) ∈ ξ.I

def perimeter (L : ℕ) (V : Box) : ℕ :=
  ∑ f ∈ faces, if f.artificial L V then (V.axis (!f.normal)).card else 0

def cap (L : ℕ) (V : Box) : ℝ := (6/25 : ℝ) * perimeter L V

def inverseCount (ℓ k : ℕ) : ℝ :=
  let u := (ℓ : ℝ) - 3
  2*u*(Real.sqrt (u^2 + k) - u)

def score (P : Partition L (N*K) ℓ) (v : Point) (ξ : Record) : ℝ :=
  min (inverseCount ℓ ξ.k) (cap L (region P v ξ.j))


def bandAt (z : ℝ) : Band :=
  if z < 18000 then .b1 else if z < 30000 then .b2
  else if z < 50000 then .b3 else if z < 100000 then .b4
  else if z < 250000 then .b5 else if z < 1000000 then .b6
  else if z < 4000000 then .b7 else if z < 20000000 then .b8
  else if z < 100000000 then .b9 else .b10

def rowAt (x F : ℝ) : Row := table (bandAt (F/x^2))

def Pass (P : Partition L (N*K) ℓ) (d : ℕ) (v : Point) (X : Finset Point) (j : ℕ) : Prop :=
  let ξ := record P v X j
  let F := score P v ξ
  let x := (d : ℝ)/550
  ξ.I = ∅ ∨ 10000 ≤ F ∧ (ξ.I.card : ℝ)*ℓ ≤ Real.sqrt x * (rowAt x F).p * F

def First (P : Partition L (N*K) ℓ) (d : ℕ) (v : Point) (X : Finset Point) (j : ℕ) : Prop :=
  12003 ≤ j ∧ j ≤ 49*K/100 ∧ Pass P d v X j ∧
    ∀ t, 12003 ≤ t → t < j → ¬ Pass P d v X t

theorem First.unique {P : Partition L (N*K) ℓ} {d j t : ℕ} {v : Point} {X : Finset Point}
    (hj : First P d v X j) (ht : First P d v X t) : j = t := by
  rcases lt_trichotomy j t with h | h | h
  · exact (ht.2.2.2 j hj.1 h hj.2.2.1).elim
  · exact h
  · exact (hj.2.2.2 t ht.1 h ht.2.2.1).elim


end

end Paper.DepthGeometry
