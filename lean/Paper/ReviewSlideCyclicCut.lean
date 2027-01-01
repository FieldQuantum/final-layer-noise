import Paper.ShellCutOrder

/-!
# The S3 Manhattan cut for a prescribed physical schedule

An ancestor of an allowed output is separated from the exterior by the
static set of artificial-side sites within distance `2*d+1` of a target.
A later gate that shares an endpoint with that ancestor stays in the same
box. This gives a joint terminal cut even when the schedule has empty
layers. No periodicity is needed for these facts.
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit Paper.ShellCut
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4}

theorem path_dist {L d t₁ t₂ : ℕ} {x₁ x₂ : Site L}
    (h : FwdPath σ L d t₁ x₁ t₂ x₂) : gridDist x₁ x₂ ≤ t₂ - t₁ := by
  induction h with
  | refl => simp [gridDist]
  | stay hprev ih =>
    have := fwdPath_le_time hprev; omega
  | @cross t₂' x₁' x₂' y' hprev he ih =>
    have hle := fwdPath_le_time hprev
    have hstep : gridDist x₂' y' = 1 :=
      he.elim (fun h1 => (matchingEdges_proper h1).2)
        (fun h2 => by rw [gridDist_symm]; exact (matchingEdges_proper h2).2)
    have htri := gridDist_triangle x₁' x₂' y'
    omega

theorem path_exit {L d t₁ t₂ : ℕ} {x₁ x₂ : Site L} {V : Finset (Site L)}
    (h : FwdPath σ L d t₁ x₁ t₂ x₂) (hin : x₁ ∈ V) (hout : x₂ ∉ V) :
    ∃ u ∈ artSides V, gridDist x₁ u ≤ t₂ - 1 - t₁ := by
  induction h with
  | refl => exact absurd hin hout
  | stay hprev ih =>
    obtain ⟨u, hu, hdu⟩ := ih hin hout
    have := fwdPath_le_time hprev
    exact ⟨u, hu, by omega⟩
  | @cross t₂' x₁' x₂' y' hprev he ih =>
    have hle := fwdPath_le_time hprev
    by_cases hx2 : x₂' ∈ V
    · have hstep : gridDist x₂' y' = 1 :=
        he.elim (fun h1 => (matchingEdges_proper h1).2)
          (fun h2 => by rw [gridDist_symm]; exact (matchingEdges_proper h2).2)
      have hu : x₂' ∈ artSides V := mem_filter.mpr ⟨hx2, y', hout, hstep⟩
      have hdist := path_dist hprev
      exact ⟨x₂', hu, by omega⟩
    · obtain ⟨u, hu, hdu⟩ := ih hin hx2
      exact ⟨u, hu, by omega⟩


variable {L d r : ℕ} {k : Index σ L d} {V A : Finset (Site L)}

theorem incident_mem (he : inTerminalG V (Pstar V A d) d (layerOf σ L d k) ((edges σ L d).get k))
    {x : Site L} (hx : incident σ L d k x) :
    x ∈ V ∧ farFrom (Pstar V A d) (d - (layerOf σ L d k + 1)) x := by
  rcases hx with rfl | rfl
  · exact ⟨he.1, he.2.2.1⟩
  · exact ⟨he.2.1, he.2.2.2⟩

theorem incident_dist {x y : Site L} (hx : incident σ L d k x) (hy : incident σ L d k y) :
    gridDist x y ≤ 1 := by
  have he := (edges_proper (List.get_mem (edges σ L d) k)).2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [gridDist]
  · exact he.le
  · rw [gridDist_symm]; exact he.le
  · simp [gridDist]

theorem within (he : inTerminalG V (Pstar V A d) d (layerOf σ L d k) ((edges σ L d).get k))
    (hr : reaches σ L d A k) {x y : Site L} {t : ℕ} (ht : t ≤ d) (hx : incident σ L d k x)
    (hp : FwdPath σ L d (layerOf σ L d k + 1) x t y) : y ∈ V := by
  by_contra hy
  obtain ⟨a,ha,z,hz,hza⟩ := hr.over
  obtain ⟨hxV,hfar⟩ := incident_mem he hx
  obtain ⟨u,hu,hxu⟩ := path_exit hp hxV hy
  have hxz := incident_dist hx hz
  have hda := path_dist hza
  have h₁ := gridDist_triangle u x z
  have h₂ := gridDist_triangle u z a
  rw [gridDist_symm u x] at h₁
  have hU : u ∈ Pstar V A d := mem_filter.mpr ⟨hu,a,ha,by omega⟩
  have := hfar u hU
  omega

theorem forward (he : inTerminalG V (Pstar V A d) d (layerOf σ L d k) ((edges σ L d).get k))
    (hr : reaches σ L d A k) {j : Index σ L d} (hkj : k < j)
    {x : Site L} (hx : incident σ L d k x) (hx' : incident σ L d j x) :
    inTerminalG V (Pstar V A d) d (layerOf σ L d j) ((edges σ L d).get j) := by
  have ht := incident_later hkj hx hx'
  have hj := (layerOf_spec σ L d j).1
  have hfar := (incident_mem he hx).2
  have h (y : Site L) (hy : incident σ L d j y) :
      y ∈ V ∧ farFrom (Pstar V A d) (d - (layerOf σ L d j + 1)) y :=
    ⟨within he hr hj hx (Cut.adjacent hx' hy ht),
      farFrom_step (farFrom_mono hfar (by omega)) (incident_dist hx' hy)⟩
  exact ⟨(h _ (Or.inl rfl)).1, (h _ (Or.inr rfl)).1,
    (h _ (Or.inl rfl)).2, (h _ (Or.inr rfl)).2⟩

variable {V₀ A₀ : Fin r → Finset (Site L)}

theorem home (hA : ∀ i, A₀ i ⊆ V₀ i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ V₀ i, ∀ y ∈ V₀ j, 2*d < gridDist x y)
    {i : Fin r} (he : inTerminalG (V₀ i) (Pstar (V₀ i) (A₀ i) d) d
      (layerOf σ L d k) ((edges σ L d).get k))
    (hr : reaches σ L d (univ.biUnion A₀) k) : reaches σ L d (A₀ i) k := by
  obtain ⟨a,ha,hp⟩ := hr
  obtain ⟨j,_,haj⟩ := mem_biUnion.mp ha
  suffices i = j by subst j; exact ⟨a,haj,hp⟩
  by_contra hij
  rcases hp with hp|hp
  · have := hsep i j hij _ he.1 a (hA j haj)
    have := path_dist hp
    omega
  · have := hsep i j hij _ he.2.1 a (hA j haj)
    have := path_dist hp
    omega

/-- The retained coordinates use the S3 predicate on each rectangle,
including every time-tagged occurrence of its physical gates. -/
def staticCut (σ : ℕ → Fin 4) (V₀ A₀ : Fin r → Finset (Site L)) (hA : ∀ i, A₀ i ⊆ V₀ i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ V₀ i, ∀ y ∈ V₀ j, 2*d < gridDist x y) :
    Cut σ L d where
  region := univ.biUnion V₀
  allowed := univ.biUnion A₀
  retained := univ.filter fun k => ∃ i : Fin r, inTerminalG (V₀ i) (Pstar (V₀ i) (A₀ i) d) d
      (layerOf σ L d k) ((edges σ L d).get k)
  subset := biUnion_mono fun i _ => hA i
  inside := by
    intro k hk x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,(incident_mem hi hx).1⟩
  stays := by
    intro k hk hr a ha
    obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
    obtain ⟨y,hy,x,hx,hxy⟩ := ha.over
    rw [mem_singleton] at hy
    subst y
    exact mem_biUnion.mpr ⟨i,mem_univ _,within hi (home hA hsep hi hr) le_rfl hx hxy⟩
  forward := by
    intro k hk hr k' hkk x hx hx'
    obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,i,forward hi (home hA hsep hi hr) hkk hx hx'⟩

/-- Disintegrate the measured coefficients for the union of the S3
terminal subcircuits. One common conditional state and one exterior
measure work for all selected supports. -/
theorem terminal_disintegration (σ : ℕ → Fin 4)
    (M_sites : Finset (Site L))
    (V_rect A_star : Fin r → Finset (Site L))
    (hA_sub : ∀ i, A_star i ⊆ V_rect i)
    (hsep : ∀ i j : Fin r, i ≠ j → ∀ x ∈ V_rect i, ∀ y ∈ V_rect j, 2 * d < gridDist x y)
    (keep : Finset {x : Site L // x ∈ (univ.biUnion A_star) ∩ M_sites} → Prop) :
    let V_union : Finset (Site L) := univ.biUnion V_rect
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all : Finset (Fin (edges σ L d).length) :=
      univ.filter fun k => ∃ i : Fin r,
        inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
          (layerOf σ L d k) ((edges σ L d).get k)
    let gList_all : List (Fin (edges σ L d).length) :=
      (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (edges σ L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    let m_in : ((Fin (edges σ L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff (table σ L d M_sites) fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ₀ : Measure Ξ) (_ : IsProbabilityMeasure μ₀)
      (ψ_cond : Ξ → State (Site L)),
      (∀ ξ, normSqState (ψ_cond ξ) = 1) ∧
      (∀ x, Measurable (fun ξ => ψ_cond ξ x)) ∧
      let μ : Measure (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) :=
        μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
      let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
          Finset {x : Site L // x ∈ A_kept} → ℝ :=
        fun u S =>
          if keep S then
            (innerState (applyG u.2.1 (ψ_cond u.1))
              (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
          else 0
      FlipLaw μ b ∧
      avgNorm (flipMeasure σ L d M_sites) m_in = avgNorm μ b ∧
      (∑ S : Finset {x : Site L // x ∈ A_kept}, ∫ u, (b u S) ^ 2 ∂μ) =
        ∑ S ∈ univ.filter keep,
          ∫ ξ, (∫ U_G,
            ((innerState (applyG U_G (ψ_cond ξ))
              (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
            ∂circuitHaar ↥G_all) ∂μ₀ := by
  exact disintegration M_sites (staticCut σ V_rect A_star hA_sub hsep) keep

end
end Paper.ReviewSlideCyclic
