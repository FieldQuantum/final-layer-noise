import Paper.EmpiricalGeneratorLocal
import Paper.EmpiricalGeneratorCX

/-!
# Figure 4. Compiling a list of elementary Clifford gates to row updates

An arbitrary word in H₀, H₁, S₀, S₁ and controlled-NOT acts on a column
of the binary frame by swaps and binary additions. The gate list is in
execution order. The four components are X₀, X₁, Z₀, Z₁.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator

open FinalLayer Paper.Circuit
noncomputable section

inductive Op where
  | h0 | h1 | s0 | s1 | cx
  deriving DecidableEq

def gate : Op → Gate EdgeSpace
  | .h0 => liftLeft H
  | .h1 => liftRight H
  | .s0 => liftLeft S
  | .s1 => liftRight S
  | .cx => CX

def act : Op → PairLabel → PairLabel
  | .h0, a => (hLabel a.1,a.2)
  | .h1, a => (a.1,hLabel a.2)
  | .s0, a => (sLabel a.1,a.2)
  | .s1, a => (a.1,sLabel a.2)
  | .cx, a => cLabel a

theorem transport (g : Op) (a : PairLabel) : Transports (gate g) a (act g a) := by
  cases g with
  | h0 => exact (single_H a.1).left a.2
  | h1 => exact (single_H a.2).right a.1
  | s0 => exact (single_S a.1).left a.2
  | s1 => exact (single_S a.2).right a.1
  | cx => exact transport_CX a

theorem clifford (g : Op) : CliffordGate (gate g) := fun a => ⟨_,transport g a⟩

theorem involutive (g : Op) : ∀ a, act g (act g a) = a := by
  cases g <;> decide +kernel

theorem forward_gate (g : Op) (a : PairLabel) : forward (gate g) a = act g a := by
  apply forward_eq (clifford g)
  simpa only [involutive] using transport g (act g a)

theorem forward_mul {U W : Gate EdgeSpace} (hu : CliffordGate U) (hw : CliffordGate W)
    (a : PairLabel) : forward (U * W) a = forward U (forward W a) := by
  apply forward_eq (clifford_mul hu hw)
  unfold Transports
  rw [compose_gate]
  rcases forward_spec hu (forward W a) with h | h
  · rw [h]
    exact forward_spec hw a
  rw [h, show conjugate W (-pauli2 (forward W a)) = -conjugate W (pauli2 (forward W a))
    by simp [conjugate]]
  rcases forward_spec hw a with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])

def build : List Op → Gate EdgeSpace
  | [] => 1
  | g :: gs => build gs * gate g

theorem clifford_build (gs : List Op) : CliffordGate (build gs) := by
  induction gs with
  | nil => exact clifford_one
  | cons g gs ih => exact clifford_mul ih (clifford g)

theorem forward_build (gs : List Op) (a : PairLabel) :
    forward (build gs) a = gs.foldl (fun b g => act g b) a := by
  induction gs generalizing a with
  | nil =>
    apply forward_eq clifford_one
    exact Or.inl (by simp [conjugate])
  | cons g gs ih =>
    rw [build, forward_mul (clifford_build gs) (clifford g), forward_gate, ih, List.foldl_cons]

abbrev Quad := F × F × F × F

def quad (a : PairLabel) : Quad := (x a.1, x a.2, z a.1, z a.2)

def update : Op → Quad → Quad
  | .h0, (u,v,r,s) => (r,v,u,s)
  | .h1, (u,v,r,s) => (u,s,r,v)
  | .s0, (u,v,r,s) => (u,v,r+u,s)
  | .s1, (u,v,r,s) => (u,v,r,s+v)
  | .cx, (u,v,r,s) => (u,v+u,r+s,s)

theorem quad_act (g : Op) : ∀ a, quad (act g a) = update g (quad a) := by
  cases g <;> decide +kernel

def applyOps (gs : List Op) (q : Quad) : Quad := gs.foldl (fun b g => update g b) q

theorem quad_build (gs : List Op) (a : PairLabel) :
    quad (forward (build gs) a) = applyOps gs (quad a) := by
  rw [forward_build]
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih,quad_act]
    rfl

variable {V : Type}

def rows (p : Word V) : (V → F) × (V → F) := (xBits p,zBits p)

def read (r : (V → F) × (V → F)) (e : V × V) : Quad :=
  (r.1 e.1,r.1 e.2,r.2 e.1,r.2 e.2)

theorem read_rows (p : Word V) (e : V × V) : read (rows p) e = quad (readPair p e) := by
  rfl

variable [DecidableEq V]

def replace (r : (V → F) × (V → F)) (e : V × V) (q : Quad) : (V → F) × (V → F) :=
  (fun i => if i = e.1 then q.1 else if i = e.2 then q.2.1 else r.1 i,
   fun i => if i = e.1 then q.2.2.1 else if i = e.2 then q.2.2.2 else r.2 i)

theorem rows_writePair (p : Word V) (e : V × V) (a : PairLabel) :
    rows (writePair p e a) = replace (rows p) e (quad a) := by
  apply Prod.ext <;> funext i
  all_goals
    by_cases h : i = e.1
    · simp only [rows,xBits,zBits,writePair,quad,x,z,replace,if_pos h]
    by_cases g : i = e.2
    · simp only [rows,xBits,zBits,writePair,quad,x,z,replace,if_neg h,if_pos g]
    simp only [rows,xBits,zBits,writePair,quad,x,z,replace,if_neg h,if_neg g]

theorem build_step (p : Word V) (e : V × V) (gs : List Op) :
    rows (frameStep p (e.1,e.2,build gs)) =
      replace (rows p) e (applyOps gs (read (rows p) e)) := by
  simp only [frameStep,rows_writePair,read_rows,quad_build]

end
end Paper.Empirical.Binary.Generator
