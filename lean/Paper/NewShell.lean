import Paper.DepthGeometryPaths
import Paper.DepthGeometryPeriods
import Paper.ShellTransferCircuit

/-!
# Shell crossings at block distance two

In arXiv S9 the first block is itself an endpoint block. Distance two
in the maximum-coordinate block metric is enough for its shell test.
The distance-three argument in the planar transfer concerns all visited
blocks, including blocks containing neither endpoint.
-/

set_option autoImplicit false
namespace Paper.NewShell

open FinalLayer hiding active
open Finset Paper.Circuit Paper.DepthGeometry Paper.DepthProof Paper.ShellTransfer

variable {L d K : ℕ}

/-- A cell whose block is two blocks away has at least one block width
of clearance in cells from the initial block. -/
theorem clearance {v p : Point} (hK : 0 < K)
    (hs : spanAtLeast v (parent K p) 2) : K ≤ blockDist K v p := by
  by_contra! h
  have ht := near_touch hK h
  obtain ⟨b,hb⟩ := hs
  unfold touch at ht
  cases b <;> simp [coord] at hb <;> omega

/-- Every path with the stated endpoint distance hits each shell of the
initial block. This only uses the edge displacement, without assuming
that every other block touched by the path is active. -/
theorem crossings {I : Type*} {cell : I → Point} {E : I → I → Prop}
    {W : Finset I} {x y : I} (hK : 12000 ≤ K)
    (hstep : ∀ i j, E i j → touch (cell i) (cell j))
    (hxy : linked E W x y)
    (hs : spanAtLeast (parent K (cell x)) (parent K (cell y)) 2) :
    ∀ a ∈ Icc 1 6000, ∃ z ∈ W,
      blockDist K (parent K (cell x)) (cell z) = 2*a := by
  have hk : 0 < K := by omega
  exact all_shells_on_path hstep hxy (dist_self hk _) (hK.trans (clearance hk hs))

theorem endpoint_active {I : Type*} [DecidableEq I] [Fintype I] {N : ℕ}
    {cell : I → Point} {E : I → I → Prop} {W U : Finset I} {x y : I}
    (hK : 12000 ≤ K) (hx : cell x ∈ grid (N*K))
    (hstep : ∀ i j, E i j → touch (cell i) (cell j))
    (hxy : linked E W x y)
    (hs : spanAtLeast (parent K (cell x)) (parent K (cell y)) 2) (hw : W ⊆ U) :
    (∀ a ∈ Icc 1 6000, ∃ z ∈ W, z ∈ shell K cell (parent K (cell x)) a) ∧
      parent K (cell x) ∈ active N (shell K cell) U := by
  have h := crossings hK hstep hxy hs
  constructor
  · intro a ha
    obtain ⟨z,hz,he⟩ := h a ha
    exact ⟨z,hz,mem_filter.mpr ⟨mem_univ z,he⟩⟩
  · have hk : 0 < K := (show 0 < 12000 by decide).trans_le hK
    have hv := parent_mem (N := N) (p := cell x) hk hx
    apply ShellTransfer.mem_active.mpr
    refine ⟨hv,?_⟩
    intro a ha hdis
    obtain ⟨z,hz,he⟩ := h a ha
    exact disjoint_left.mp hdis (mem_filter.mpr ⟨mem_univ z,he⟩) (hw hz)

/-- Apply the crossing statement to the support graph of measurement
sites. The witnesses lie inside the clipped, measured shells themselves.
The visited support may be a subset of a larger union of two supports. -/
theorem physical_path (hd : 550 ≤ d) (P : Tiling L d)
    {M : Finset (Site L)} {W U : Finset ↥M} {x y : ↥M}
    (hxy : linked (fun i j : ↥M => nearSite d i.val j.val) W x y)
    (hs : spanAtLeast (parent (cells d) (siteCell P x.val))
      (parent (cells d) (siteCell P y.val)) 2) (hw : W ⊆ U) :
    let v := parent (cells d) (siteCell P x.val)
    (∀ a ∈ Icc 1 6000, ∃ z ∈ W, z ∈ measuredShell P M v a) ∧
      v ∈ active (blocks L d) (measuredShell P M) U := by
  exact endpoint_active (N := blocks L d) (K := cells d) (cell := measuredCell P M)
    (E := fun i j : ↥M => nearSite d i.val j.val) (x := x) (y := y)
    (W := W) (U := U) (cells_lower hd).le (siteCell_mem P x.val)
    (fun i j h => siteCell_touch P (ell_gap hd) (p := i.val) (q := j.val) h)
    hxy hs hw

/-- A single exit can have block distance exactly one and still miss
all 6000 shells. This shows why the amended distance threshold matters. -/
theorem adjacent_miss {N ℓ : ℕ} (P : DepthGeometry.Partition L (N*K) ℓ)
    (hℓ : 0 < ℓ) (hK : 1 < K) (hN : 2 ≤ N) :
    ∃ p ∈ grid L, ∃ q ∈ grid L, q = inc false p ∧ linked side {p,q} p q ∧
      parent K (P.cell p) = (0,0) ∧
      spanAtLeast (parent K (P.cell p)) (parent K (P.cell q)) 1 ∧
      ¬ spanAtLeast (parent K (P.cell p)) (parent K (P.cell q)) 2 ∧
      ∀ a ∈ Icc 1 6000, Disjoint (ShellJoint.fullShell P (parent K (P.cell p)) a) {p,q} := by
  have hk : 0 < K := Nat.zero_lt_of_lt hK
  obtain ⟨p,hp,q,hq,hq',hc,hi,hj,hm⟩ := short_exit P hℓ hk hN
  have he : parent K (P.cell p) = (0,0) := by
    simp only [blockDist,axisDist,zero_mul,zero_add,one_mul] at hi
    exact Prod.ext (Nat.div_eq_of_lt (by omega)) (Nat.div_eq_of_lt (by omega))
  have hn : parent K (P.cell q) ≠ (0,0) := by
    intro he'
    have hh := dist_self hk (P.cell q)
    rw [he',hj] at hh
    exact Nat.one_ne_zero hh
  refine ⟨p,hp,q,hq,hq',hc,he,?_,?_,?_⟩
  · rw [he]
    by_cases hx : (parent K (P.cell q)).1 = 0
    · have hy : (parent K (P.cell q)).2 ≠ 0 := fun h => hn (Prod.ext hx h)
      exact ⟨false,Or.inl (Nat.pos_of_ne_zero hy)⟩
    · exact ⟨true,Or.inl (Nat.pos_of_ne_zero hx)⟩
  · rw [he]
    exact fun h => (Nat.not_le_of_gt hK) ((clearance hk h).trans_eq hj)
  · rw [he]
    exact hm

open Paper.ShellJoint Paper.ShellCut

/-- An accepted history has one common admissible output support.
For each assigned shell choose a hit of that support once. The nearby
nonzero label may vary with the slice, including at times zero and d. -/
theorem slice_hits {N ℓ : ℕ} {P : DepthGeometry.Partition L (N*K) ℓ}
    {v : Point} {A : Finset ℕ} {Z : Finset Point} {ξ : DepthGeometry.Record}
    {σ : ℕ → Fin 4} {S : ℕ → Labels}
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hσ : Cyclic σ)
    (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000) (hξ : ξ ∈ records P d v A Z)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d S)
    (hg : Good d (idle σ L d (region P v ξ.j) ξ.I (eligible P v Z ξ))
      (allowed P d v A Z ξ) (S d)) :
    ∃ X, allowed P d v A Z ξ X ∧ ∀ a ∈ A,
      ∃ x ∈ X, x ∈ fullShell P v a ∧ ∀ t ≤ d,
        ∃ p ∈ S t, p ∈ (core L d (region P v ξ.j)).sites ∧ Reach (fun _ => d+2) x p := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨X,hX,hw⟩ := record_witnesses hd hℓ hK hσ hv hξ hh hg
  refine ⟨X,hX,?_⟩
  intro a ha
  obtain ⟨x,hx,he⟩ := hX.2.1 a ha
  have hxg := region_sub_grid P hl hk hv ξ.j (eligible_sub _ _ _ _ (hX.1 hx))
  have hi := shell_interior hk hv hX.2.2.2.1.1 (P.cell_mem hxg) (mem_Icc.mp (hA ha)).2 he
  refine ⟨x,hx,mem_filter.mpr ⟨hxg,he⟩,?_⟩
  intro t ht
  obtain ⟨p,hp,hpg,hr⟩ := hw t ht x hx hi
  have ht' := (P.tile_mem hl (P.cell_mem hxg)).mpr ⟨hxg,rfl⟩
  exact ⟨p,hp,hi.core_witness P (by omega) hk hv ht' hpg hr,hr⟩

end Paper.NewShell
