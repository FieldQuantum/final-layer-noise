import Paper.DepthGeometryLow
import Paper.ShellTransferPath

/-!
# How far a support path must go to force the shell tests
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellJoint Paper.ShellTransfer

variable {L N K ℓ : ℕ} {v p q : Point}

/-- The path version uses distance from the original block. A path
reaching shell radius 12000 must meet every one of the 6000 shells. -/
theorem all_shells_on_path {I : Type*} {cell : I → Point} {E : I → I → Prop}
    {W : Finset I} {x y : I} (hstep : ∀ i j, E i j → touch (cell i) (cell j))
    (hxy : linked E W x y) (hx : blockDist K v (cell x) = 0)
    (hy : 12000 ≤ blockDist K v (cell y)) :
    ∀ a ∈ Icc 1 6000, ∃ z ∈ W, blockDist K v (cell z) = 2*a := by
  intro a ha
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  exact crosses (fun i => blockDist K v (cell i))
    (fun i j h => ⟨dist_step K v (hstep i j h),dist_step K v (touch_symm (hstep i j h))⟩)
    hxy (by dsimp only; omega) (by dsimp only; omega)

/-- A one-site step through the boundary of the center block does not
suffice on its own. These adjacent physical sites straddle a cut and
meet none of the tested shells. -/
theorem short_exit (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 0 < K) (hN : 2 ≤ N) :
    ∃ p ∈ grid L, ∃ q ∈ grid L,
      q = inc false p ∧ linked side {p,q} p q ∧
      blockDist K (0,0) (P.cell p) = 0 ∧ blockDist K (0,0) (P.cell q) = 1 ∧
      ∀ a ∈ Icc 1 6000, Disjoint (fullShell P (0,0) a) {p,q} := by
  have hn := Nat.mul_le_mul_right K hN
  have hm : K < N*K := by omega
  have hk : K-1 < N*K := by omega
  have hr := (P.width true K hm).1
  have hqL : P.cut true K < L := by have := P.cut_le true (show K+1 ≤ N*K from hm); omega
  have hl := (P.width true (K-1) hk).1
  rw [Nat.sub_add_cancel hK] at hl
  have hpL : P.cut true K-1 < L := by omega
  have hyL : 0 < L := by omega
  have hx := (P.loc_eq_iff true hpL hk).mpr (by rw [Nat.sub_add_cancel hK]; omega)
  have hx' := (P.loc_eq_iff true hqL hm).mpr ⟨le_rfl,by omega⟩
  have hy : P.loc false 0 = 0 := by
    have hz := (P.width false 0 (by omega)).1
    exact (P.loc_eq_iff false hyL (by omega : 0 < N*K)).mpr ⟨by rw [P.start],by omega⟩
  let p : Point := (P.cut true K-1,0)
  let q : Point := (P.cut true K,0)
  have hp : blockDist K (0,0) (P.cell p) = 0 := by
    simp only [blockDist,axisDist,p,Partition.cell,hx,hy,zero_mul,one_mul]
    omega
  have hq : blockDist K (0,0) (P.cell q) = 1 := by
    simp only [blockDist,axisDist,q,Partition.cell,hx',hy,zero_mul,one_mul]
    omega
  have hs : side p q := by simp [side,touch,p,q]; omega
  refine ⟨p,grid_mem.mpr ⟨hpL,hyL⟩,q,grid_mem.mpr ⟨hqL,hyL⟩,?_,?_,hp,hq,?_⟩
  · exact Prod.ext (show P.cut true K = P.cut true K-1+1 by omega) rfl
  · exact fun f hf => hf p (by simp) q (by simp) hs
  · intro a ha
    have ha₁ := (mem_Icc.mp ha).1
    apply disjoint_right.mpr
    intro z hz hz'
    have h := (mem_filter.mp hz').2
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
end

end Paper.DepthGeometry
