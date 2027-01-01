import Paper.DepthGeometryCorollaries
import Paper.ShellCutLink

/-!
# Metric meaning of the shells and the admissible sites at the record cut
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {L N K ℓ j r : ℕ} {P : Partition L (N*K) ℓ} {v p : Point}
  {X Z : Finset Point}

/-- The distance in cells is the exact distance to the underlying block interval. -/
theorem axisDist_iff {i w : ℕ} (hK : 0 < K) (hw : w < N) :
    axisDist K w i ≤ r ↔
      ∃ q, q < N*K ∧ axisDist K w q ≤ 0 ∧ Nat.dist i q ≤ r := by
  have hm := Nat.mul_le_mul_right K (show w+1 ≤ N from hw)
  rw [Nat.succ_mul] at hm
  simp only [axisDist,Nat.succ_mul,Nat.dist]
  constructor
  · intro h
    exact ⟨min (max i (w*K)) (w*K+K-1),by omega,by omega,by omega⟩
  · rintro ⟨q,_,hq,hd⟩
    omega

/-- A shell distance is the minimum maximum-coordinate distance to a cell in
the center block. No extension through a physical boundary is needed. -/
theorem blockDist_iff (hK : 0 < K) (hv : v ∈ grid N) :
    blockDist K v p ≤ r ↔
      ∃ q ∈ (window N K v 0).sites, Reach (fun _ => r) p q := by
  rw [blockDist,max_le_iff,axisDist_iff hK (grid_mem.mp hv).1,
    axisDist_iff hK (grid_mem.mp hv).2]
  constructor
  · rintro ⟨⟨x,hx,hx₀,hxp⟩,⟨y,hy,hy₀,hyp⟩⟩
    refine ⟨(x,y),(mem_window hK hv).mpr ⟨grid_mem.mpr ⟨hx,hy⟩,
      max_le hx₀ hy₀⟩,?_⟩
    rintro (_|_)
    · exact hyp
    · exact hxp
  · rintro ⟨q,hq,hh⟩
    obtain ⟨hg,hd⟩ := (mem_window hK hv).mp hq
    exact ⟨⟨q.1,(grid_mem.mp hg).1,(max_le_iff.mp hd).1,hh true⟩,
      ⟨q.2,(grid_mem.mp hg).2,(max_le_iff.mp hd).2,hh false⟩⟩

/-- A recorded incidence restores exactly its own boundary cell. -/
theorem eligible_characterization (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N) :
    p ∈ eligible P v Z (record P v X j) ↔
    p ∈ (region P v j).sites ∧ p ∉ Z ∧
      ∀ f, onFace N K v j f (P.cell p) → P.cell p ∈ occupied P v X j := by
  constructor
  · intro hp
    obtain ⟨hV,hZ,hI⟩ := mem_filter.mp hp
    refine ⟨hV,hZ,?_⟩
    intro f hf
    have hi : P.incidence f (P.cell p) ∈ signs P v j (occupied P v X j) := hI f hf
    obtain ⟨g,c,hc,hg,he⟩ := mem_signs.mp hi
    have hgf : g = f := congrArg Incidence.face he
    subst g
    have heq := incidence_eq_on_face hℓ
      (window_sub_grid hK hv j (occupied_sub P hℓ hK hv X j hc))
      (P.cell_mem (region_sub_grid P hℓ hK hv j hV)) (hg.2.trans hf.2.symm) he
    exact heq ▸ hc
  · rintro ⟨hp,hZ,hh⟩
    refine mem_filter.mpr ⟨hp,hZ,?_⟩
    intro f hf
    exact mem_signs.mpr ⟨f,P.cell p,hh f hf,hf,rfl⟩

/-- An inside input with a path to the record and a path crossing the
boundary is inactive. Both paths here start at the same input. -/
theorem crossing_inactive {V : Box} {A : Finset Point} {I : Finset Incidence}
    {a : Bool → ℕ} {x y : Point} (hcover : Covers L ℓ V A I)
    (hw : ∀ b, 2*a b + 1 < ℓ) (hx : x ∈ A) (hy : y ∈ grid L)
    (hout : y ∉ V.sites) (hpx : Reach a p x) (hpy : Reach a p y) :
    p ∉ active V I a := by
  intro hp
  exact active_separation hcover hw hp hp (by simp [side,touch]) hx hy hout hpx hpy


open Paper.ShellCut

/-- A swap label in the touched register avoids the idle outputs of every
rectangle, including those outside its own tagged part. -/
theorem idle_disjoint {d : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
    (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)
    (H : Finset (F.cut σ hw).Wire) (i : Fin r) :
    Disjoint (H.image (F.cut σ hw).point) (F.J σ i) := by
  apply disjoint_left.mpr
  intro p hp hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  have ha : (F.cut σ hw).point x ∈ F.A i := idle_subset _ _ _ _ _ _ hj
  exact (F.idle_iff σ hw x.1 i ha).mp hj x.2

end

end Paper.DepthGeometry
