import Paper.ShellTransferGeometry

/-!
# Paths through shell tests and the signed planar cover

An endpoint component in the original site graph yields a connected path
of active blocks. We use the planar alternative on this larger active set
and retain the exact signed union until after the exchange.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open FinalLayer hiding active
open Finset Paper.DepthGeometry Paper.DepthProof
noncomputable section

variable {I : Type*} [Fintype I] {N K R : ℕ}
variable {cell : I → Point} {E : I → I → Prop} {W U : Finset I} {i j : I}

omit [Fintype I] in
theorem mem_active {Q : Point → ℕ → Finset I} {v : Point} :
    v ∈ active N Q U ↔ v ∈ grid N ∧ ∀ a ∈ Icc 1 6000, ¬Disjoint (Q v a) U := by
  simp only [active, mem_filter]

/-- Each block visited by a connected component joining far endpoints has
one witness in every shell. The witness can lie outside the block itself. -/
theorem visited_active (hK : 12000 < K) (hgrid : ∀ x, cell x ∈ grid (N*K))
    (hstep : ∀ x y, E x y → touch (cell x) (cell y))
    (hr : 3 ≤ R) (hs : spanAtLeast (parent K (cell i)) (parent K (cell j)) R)
    (hc : island E W) (hw : W ⊆ U) (hi : i ∈ W) (hj : j ∈ W)
    (x : I) (hx : x ∈ W) : parent K (cell x) ∈ active N (shell K cell) U := by
  have hK0 : 0 < K := by omega
  let v := parent K (cell x)
  let f := fun z => blockDist K v (cell z)
  refine mem_active.mpr ⟨parent_mem hK0 (hgrid x), ?_⟩
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  have hfar : ∃ y ∈ W, K ≤ f y := by
    rcases far_endpoint hK0 hr hs v with h | h
    · exact ⟨i, hi, h⟩
    · exact ⟨j, hj, h⟩
  obtain ⟨y, hy, hyf⟩ := hfar
  have hfx : f x = 0 := dist_self hK0 _
  have hf (u z : I) (he : E u z) : f u ≤ f z + 1 ∧ f z ≤ f u + 1 :=
    ⟨dist_step K v (hstep u z he), dist_step K v (touch_symm (hstep u z he))⟩
  obtain ⟨z, hz, he⟩ := crosses (t := 2*a) f hf (hc.2 x hx y hy) (by omega) (by omega)
  exact fun hd => disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ z, he⟩) (hw hz)

omit [Fintype I] in
/-- The Boolean shell defect is exactly the relative side boundary of the
active set. This statement includes blocks at the physical boundary. -/
theorem marked (N : ℕ) (Q : Point → ℕ → Finset I) (U : Finset I) :
    markedBoundary (grid N) (active N Q U) (defects N Q U) := by
  intro x hx y hy hs
  simp only [defects, mem_filter]
  exact ⟨hx, y, (mem_sdiff.mp hy).1, hs, (mem_sdiff.mp hy).2⟩

/-- The actual projection onto active blocks preserves eight-connectivity.
Only the component of the support containing the endpoints is used. -/
theorem active_link (hK : 12000 < K) (hgrid : ∀ x, cell x ∈ grid (N*K))
    (hstep : ∀ x y, E x y → touch (cell x) (cell y))
    (hr : 3 ≤ R) (hs : spanAtLeast (parent K (cell i)) (parent K (cell j)) R)
    (hc : island E W) (hw : W ⊆ U) (hi : i ∈ W) (hj : j ∈ W) :
    linked touch (active N (shell K cell) U) (parent K (cell i)) (parent K (cell j)) := by
  have h := visited_active hK hgrid hstep hr hs hc hw hi hj
  intro f hf
  refine hc.2 i hi j hj (fun x => f (parent K (cell x))) ?_
  exact fun x hx y hy he => hf _ (h x hx) _ (h y hy)
    (parent_touch (by omega) (hstep x y he))

/-- The cover is a function of the support union, including its overlap term. -/
def planarCover (N R : ℕ) (P : Finset Point) (Q : Point → ℕ → Finset I) :=
  cover (fun S => truth (largeEvent R) (defects N Q S))
    (fun S => truth (holesEvent P) (defects N Q S))

/-- An endpoint path forces the signed cover to be one. -/
theorem cover_of_path (hK : 12000 < K) (hgrid : ∀ x, cell x ∈ grid (N*K))
    (hstep : ∀ x y, E x y → touch (cell x) (cell y))
    (hr : 3 ≤ R) (hs : spanAtLeast (parent K (cell i)) (parent K (cell j)) R)
    (hc : island E W) (hw : W ⊆ U) (hi : i ∈ W) (hj : j ∈ W)
    {P : Finset Point} (hp : P ⊆ grid N \ active N (shell K cell) U) :
    planarCover N R P (shell K cell) U = 1 := by
  have h := visited_active hK hgrid hstep hr hs hc hw hi hj
  have hlink := active_link hK hgrid hstep hr hs hc hw hi hj
  have he := separation (h _ hi) (h _ hj) (fun _ hv => (mem_active.mp hv).1) hlink hs hp
    (marked N (shell K cell) U)
  dsimp only [planarCover, cover]
  rcases he with h | h
  · rw [(truth_iff _ _).mpr h]
    ring
  · rw [(truth_iff _ _).mpr h]
    ring

variable [DecidableEq I]

omit [Fintype I] in
/-- Site components separate all moments factorizing between nonadjacent
site sets. The argument works for the signed moments at a fixed record. -/
theorem site_splits {m : Finset I → ℝ}
    (hf : ∀ A B : Finset I, (∀ x ∈ A, ∀ y ∈ B, ¬E x y) → m (A ∪ B) = m A * m B)
    (j : I) (U S : Finset I) (hS : S ⊆ U) : Splits m (piece E U j) S := by
  let C := piece E U j
  have he : ∀ x ∈ S \ C, ∀ y ∈ S ∩ C, ¬E x y := by
    intro x hx y hy hxy
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy, hy'⟩ := mem_inter.mp hy
    exact hx' ((piece_closed (hS hx) (hS hy) hxy).mpr hy')
  have hu : (S \ C) ∪ (S ∩ C) = S := by
    ext
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  exact (congrArg m hu.symm).trans (hf _ _ he)

omit [DecidableEq I] in
/-- A nonunit cover supplies the component cut required before bounding
the determinant. The endpoint j need not occur in the given support. -/
theorem cut_of_cover (hK : 12000 < K) (hgrid : ∀ x, cell x ∈ grid (N*K))
    (hstep : ∀ x y, E x y → touch (cell x) (cell y))
    (hr : 3 ≤ R) (hs : spanAtLeast (parent K (cell i)) (parent K (cell j)) R)
    {P : Finset Point} (hp : P ⊆ grid N \ active N (shell K cell) U)
    (hne : planarCover N R P (shell K cell) U ≠ 1) :
    i ∉ piece E U j ∧ (j ∈ U → j ∈ piece E U j) := by
  refine ⟨?_, piece_self⟩
  intro hi
  obtain ⟨hiU, hij⟩ := piece_mem.mp hi
  have hj : j ∈ U :=
    (hij (fun x => x ∈ U) (fun _ ha _ hb _ => iff_of_true ha hb)).mpr hiU
  exact hne (cover_of_path hK hgrid hstep hr hs (piece_island E hj)
    piece_subset hi (piece_self hj) hp)

/-- The signed determinant with the planar multiplier equals the original
one, prior to the root, absolute value, or gate average. -/
theorem signed_shell_union (hK : 12000 < K) (hgrid : ∀ x, cell x ∈ grid (N*K))
    (hstep : ∀ x y, E x y → touch (cell x) (cell y))
    (hr : 3 ≤ R) (hs : spanAtLeast (parent K (cell i)) (parent K (cell j)) R)
    {P : Finset Point} (hp : ∀ V, P ⊆ grid N \ active N (shell K cell) V)
    {m : Finset I → ℝ}
    (hf : ∀ A B : Finset I, (∀ x ∈ A, ∀ y ∈ B, ¬E x y) → m (A ∪ B) = m A * m B) :
    signedSum m i j (planarCover N R P (shell K cell)) = signedSum m i j (fun _ => 1) := by
  refine component_exchange _ _ _ _ (fun V => piece E V j) ?_
  intro V he
  obtain ⟨hi, hj⟩ := cut_of_cover hK hgrid hstep hr hs (hp V) he
  exact ⟨hi, hj, site_splits hf j V⟩

end
end Paper.ShellTransfer
