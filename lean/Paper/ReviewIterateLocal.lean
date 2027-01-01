import Paper.ReviewIteratePacket

/-!
# Each physical transfer column factors through the exposed packet

Only the right endpoint of a horizontal gate can read from the second
column word. Both endpoint orders are allowed. The measurement event
and idle-wire conditions depend only on the first word.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Ports
open Finset FinalLayer Paper.TensorChain Paper.Circuit
open scoped Classical
noncomputable section

variable {L d χ : ℕ} (ls : Exact.Physical L d) (w : ℕ) (i : Site L)

def Near := ∀ t, ∀ g ∈ Exact.layout ls t, gridDist g.1 g.2.1 ≤ 1

def Matching := ∀ t, TensorCost.Matching (Exact.layout ls t)

def Support := ∀ t, ∀ g ∈ Exact.layout ls t,
  inside w d i g.1.1 ∧ inside w d i g.2.1.1

variable (h : Fits ls χ)

private theorem endpoint {c : ℕ} {b b' : Fin (dim w d i)}
    (he : code ls w i h (c+1) b = code ls w i h (c+1) b')
    (t : Fin d) (a : Fin (dim w d i)) (v : Site L)
    (hs : v.2.val ≠ c → (t,v.1) ∈ slots ls c) :
    adjacent w d i c a b v t.castSucc = adjacent w d i c a b' v t.castSucc ∧
    adjacent w d i c a b v t.succ = adjacent w d i c a b' v t.succ := by
  by_cases hv : v.2.val = c
  · simp [adjacent,hv]
  · simp only [adjacent,if_neg hv]
    exact readable ls w i h he t _ (hs hv)

theorem factors (hm : Matching ls) (hn : Near ls) (F : Exact.Values) (A : Finset (Site L))
    (x : Site L → Bool) (s : Bool) (c : ℕ) :
    Compress.Factors (code ls w i h) c (Exact.matrix ls F A w i x s c) := by
  intro a b b' he
  simp only [Exact.matrix,column]
  refine congrArg (_ * ·) (prod_congr rfl fun t _ => congrArg List.prod ?_)
  apply List.map_congr_left
  intro g hg
  obtain ⟨hmem,ht⟩ := List.mem_filter.mp hg
  have hadj := hn t g hmem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hmem
  have hcol := of_decide_eq_true ht
  change min u.1.2.val u.2.1.2.val = c at hcol
  change gridDist u.1 u.2.1 ≤ 1 at hadj
  unfold gridDist at hadj
  have h₁ : u.1.2.val ≠ c → (t,u.1.1) ∈ slots ls c := by
    intro hx
    exact mem_filter.mpr ⟨mem_univ _,u,hu,Or.inr ⟨by omega,by omega,rfl⟩⟩
  have h₂ : u.2.1.2.val ≠ c → (t,u.2.1.1) ∈ slots ls c := by
    intro hx
    exact mem_filter.mpr ⟨mem_univ _,u,hu,Or.inl ⟨by omega,by omega,rfl⟩⟩
  obtain ⟨ha,hb⟩ := endpoint ls w i h he t a u.1 h₁
  obtain ⟨ha',hb'⟩ := endpoint ls w i h he t a u.2.1 h₂
  rw [Exact.readGate_eq ls F t (hm t) u hu, Exact.readGate_eq ls F t (hm t) u hu]
  simp only [Exact.doubled,Exact.endpoints,ha,hb,ha',hb']

/-- One compact column has two indices, each at most 2^χ. Its entries
are local finite sums over unexposed coordinates of the current word. -/
def reduce (c : ℕ) (M : Sweep.Kernel (dim w d i) ℂ) : Sweep.Kernel (2^χ) ℂ :=
  Compress.pack (dim_pos w d i) (code ls w i h) c M

theorem exact (hm : Matching ls) (hn : Near ls) (hs : Support ls w i)
    (A : Finset (Site L)) (x : Site L → Bool) (s : Bool) :
    (transfer (2^χ) L (fun c => reduce ls w i h c
      (Exact.matrix ls Exact.actual A w i x s c))).1 =
      (FinitePrecision.joint
        (bornProb (applyGateList (List.ofFn ls).flatten (ketZero (Site L)))) A i x s : ℂ) := by
  exact (Compress.transfer_preserved (dim_pos w d i) (code ls w i h)
    (by positivity) L (Exact.matrix ls Exact.actual A w i x s)
    (factors ls w i h hm hn _ _ _ _) (right_pin ls w i h _)).trans
      (Exact.matrix_joint ls A i x s w hm hn hs)

end
end Paper.ReviewIterate.Ports
