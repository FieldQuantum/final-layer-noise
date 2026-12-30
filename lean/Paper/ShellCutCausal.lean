import Paper.ShellCutGeometry

/-!
# Causal closure of the incidence cut

The unitary and integral identities need a cut which is terminal on
ancestors and cannot reach a measured exterior wire. We derive both
properties directly from the active regions on the physical grid.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.Circuit Paper.LocalGeometry Paper.CycleCircuit
open Paper.DepthGeometry
open scoped Classical

noncomputable section

variable {σ : ℕ → Fin 4} {L d t s ℓ : ℕ} {x y : Site L}
  {V : Box} {I : Finset Incidence} {A : Finset Point}

theorem pathReach (h : FwdPath σ L d s x t y) :
    Reach (remaining σ t s) (siteToPoint x) (siteToPoint y) := by
  induction h with
  | refl => exact Reach.refl _ _
  | @stay b x y h ih =>
    rw [remaining_add σ (fwdPath_le_time h) (Nat.le_succ b)]
    exact ih.trans (Reach.refl _ _)
  | @cross b x v y h hv ih =>
    rw [remaining_add σ (fwdPath_le_time h) (Nat.le_succ b),
      remaining_step σ (Nat.lt_succ_self b), remaining_end, zero_add]
    exact ih.trans (hv.elim matching_reach (fun he => (matching_reach he).symm))

theorem pathReach_le (h : FwdPath σ L d s x t y) (ht : t ≤ d) :
    Reach (remaining σ d s) (siteToPoint x) (siteToPoint y) := by
  rw [remaining_add σ (fwdPath_le_time h) ht]
  exact (pathReach h).mono fun _ => Nat.le_add_right _ _

def incident (σ : ℕ → Fin 4) (L d : ℕ) (k : Index σ L d) (x : Site L) : Prop :=
  x = ((edges σ L d).get k).1 ∨ x = ((edges σ L d).get k).2

theorem incident_reach {k : Index σ L d} (hx : incident σ L d k x)
    (hy : incident σ L d k y) :
    Reach (step (σ (layerOf σ L d k))) (siteToPoint x) (siteToPoint y) := by
  have h := matching_reach (layerOf_spec σ L d k).2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Reach.refl _ _
  · exact h
  · exact h.symm
  · exact Reach.refl _ _

theorem incident_side {k : Index σ L d} (hx : incident σ L d k x)
    (hy : incident σ L d k y) : side (siteToPoint x) (siteToPoint y) := by
  have h := ((gridDist_eq_one_iff_strictSide _ _).mp
    (edges_proper (List.get_mem (edges σ L d) k)).2).1
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [side, touch]
  · exact h
  · exact side_symm h
  · simp [side, touch]

def reaches (σ : ℕ → Fin 4) (L d : ℕ) (S : Finset (Site L)) (k : Index σ L d) : Prop :=
  ∃ a ∈ S, FwdPath σ L d (layerOf σ L d k + 1) ((edges σ L d).get k).1 d a ∨
           FwdPath σ L d (layerOf σ L d k + 1) ((edges σ L d).get k).2 d a

theorem reaches.over {k : Index σ L d} {S : Finset (Site L)} (h : reaches σ L d S k) :
    ∃ a ∈ S, ∃ x, incident σ L d k x ∧ FwdPath σ L d (layerOf σ L d k + 1) x d a := by
  obtain ⟨a,ha,hp|hp⟩ := h
  · exact ⟨a,ha,_,Or.inl rfl,hp⟩
  · exact ⟨a,ha,_,Or.inr rfl,hp⟩

/-- Conditions used by the conditional quantum factorization. -/
structure Cut (σ : ℕ → Fin 4) (L d : ℕ) where
  region : Finset (Site L)
  allowed : Finset (Site L)
  retained : Finset (Index σ L d)
  subset : allowed ⊆ region
  inside : ∀ k ∈ retained, ∀ x, incident σ L d k x → x ∈ region
  stays : ∀ k ∈ retained, reaches σ L d allowed k → ∀ a, reaches σ L d {a} k → a ∈ region
  forward : ∀ k ∈ retained, reaches σ L d allowed k → ∀ k', k < k' →
    ∀ x, incident σ L d k x → incident σ L d k' x → k' ∈ retained

theorem Kept.occurrence {k : Index σ L d}
    (he : Kept σ d V I (layerOf σ L d k) ((edges σ L d).get k))
    (hx : incident σ L d k x) :
    siteToPoint x ∈ active V I (remaining σ d (layerOf σ L d k + 1)) := by
  rcases hx with rfl | rfl
  · exact he.1
  · exact he.2

/-- No exit to an exterior site, even at an intermediate slice. -/
theorem Kept.within {k : Index σ L d}
    (he : Kept σ d V I (layerOf σ L d k) ((edges σ L d).get k))
    (hc : Covers L ℓ V A I) (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)
    (hr : reaches σ L d (physical L A) k)
    (hx : incident σ L d k x)
    (hxy : Reach (remaining σ d (layerOf σ L d k + 1)) (siteToPoint x) (siteToPoint y)) :
    siteToPoint y ∈ V.sites := by
  obtain ⟨a,ha,z,hz,hza⟩ := hr.over
  by_contra hout
  exact active_separation hc (hw _) (he.occurrence hz) (he.occurrence hx)
    (incident_side hz hx) (mem_physical.mp ha) (in_grid y) hout (pathReach hza) hxy

theorem incident_later {k k' : Index σ L d} (hk : k < k')
    (hx : incident σ L d k x) (hx' : incident σ L d k' x) :
    layerOf σ L d k + 1 ≤ layerOf σ L d k' := by
  refine Nat.succ_le_of_lt (lt_of_le_of_ne (layerOf_mono hk.le) fun heq => ?_)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := layer_disjoint hk.ne heq
  rcases hx with rfl | rfl <;> rcases hx' with h | h
  · exact h₁ h
  · exact h₂ h
  · exact h₃ h
  · exact h₄ h

/-- A later gate sharing a wire with such a gate is retained as well. -/
theorem Kept.next {k k' : Index σ L d}
    (he : Kept σ d V I (layerOf σ L d k) ((edges σ L d).get k))
    (hc : Covers L ℓ V A I) (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)
    (hr : reaches σ L d (physical L A) k) (hk : k < k')
    (hx : incident σ L d k x) (hx' : incident σ L d k' x) :
    Kept σ d V I (layerOf σ L d k') ((edges σ L d).get k') := by
  have ht := incident_later hk hx hx'
  have ht' := (layerOf_spec σ L d k').1
  have hle : ∀ b, remaining σ d (layerOf σ L d k') b ≤
      remaining σ d (layerOf σ L d k + 1) b := by
    rw [remaining_add σ ht ht'.le]
    exact fun _ => Nat.le_add_left _ _
  have hpre := active_mono hle (he.occurrence hx)
  rw [remaining_step σ ht'] at hpre hle
  have hpost : ∀ y, incident σ L d k' y →
      siteToPoint y ∈ active V I (remaining σ d (layerOf σ L d k' + 1)) := by
    intro y hy
    have hxy := incident_reach hx' hy
    exact active_forward hpre
      (he.within hc hw hr hx (hxy.mono fun b => (Nat.le_add_left _ _).trans (hle b))) hxy
  exact ⟨hpost _ (Or.inl rfl), hpost _ (Or.inr rfl)⟩

/-- A disjoint family of cuts. Separation by more than d in one
coordinate already prevents ancestors from reaching a second box. -/
structure Family (L d ℓ : ℕ) (ι : Type) where
  V : ι → Box
  A : ι → Finset Point
  I : ι → Finset Incidence
  hV : ∀ i, (V i).sites ⊆ grid L
  hA : ∀ i, A i ⊆ (V i).sites
  hc : ∀ i, Covers L ℓ (V i) (A i) (I i)
  sep : ∀ i j, i ≠ j → ∀ p ∈ (V i).sites, ∀ q ∈ (V j).sites,
    ∃ b, d < Nat.dist (coord b p) (coord b q)

namespace Family
variable {ι : Type} (F : Family L d ℓ ι)

theorem unique {i j : ι} {p : Point} (hi : p ∈ (F.V i).sites) (hj : p ∈ (F.V j).sites) :
    i = j := by
  by_contra h
  obtain ⟨b,hb⟩ := F.sep i j h _ hi _ hj
  simp [Nat.dist] at hb

variable [Fintype ι]

def regions : Finset (Site L) := univ.biUnion fun i => physical L (F.V i).sites
def outputs : Finset (Site L) := univ.biUnion fun i => physical L (F.A i)
def gates (σ : ℕ → Fin 4) : Finset (Index σ L d) :=
  univ.filter fun k => ∃ i, Kept σ d (F.V i) (F.I i)
    (layerOf σ L d k) ((edges σ L d).get k)

theorem outputs_sub : F.outputs ⊆ F.regions := by
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,mem_physical.mpr (F.hA i (mem_physical.mp hxi))⟩

theorem own_output {k : Index σ L d} {i : ι}
    (he : Kept σ d (F.V i) (F.I i) (layerOf σ L d k) ((edges σ L d).get k))
    (hr : reaches σ L d F.outputs k) : reaches σ L d (physical L (F.A i)) k := by
  obtain ⟨a,ha,hp⟩ := hr
  obtain ⟨j,_,haj⟩ := mem_biUnion.mp ha
  suffices i = j by subst j; exact ⟨a,haj,hp⟩
  by_contra hij
  have hbad : ∀ x, incident σ L d k x → FwdPath σ L d (layerOf σ L d k + 1) x d a →
      False := by
    intro x hx hx'
    obtain ⟨b,hb⟩ := F.sep i j hij _ (active_subset _ _ _ (he.occurrence hx))
      _ (F.hA j (mem_physical.mp haj))
    exact not_le_of_gt hb (((pathReach hx' b).trans (remaining_length _ _ _ _)).trans
      (Nat.sub_le _ _))
  exact hp.elim (hbad _ (Or.inl rfl)) (hbad _ (Or.inr rfl))

/-- The incidence strips on each box give a shared cut for all allowed
Walsh supports. This does not require a product conditional state. -/
def cut (σ : ℕ → Fin 4) (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) :
    Cut σ L d where
  region := F.regions
  allowed := F.outputs
  retained := F.gates σ
  subset := F.outputs_sub
  inside := by
    intro k hk x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_physical.mpr
      (active_subset _ _ _ (hi.occurrence hx))⟩
  stays := by
    intro k hk hr a ha
    obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
    obtain ⟨y,hy,x,hx,hxy⟩ := ha.over
    rw [mem_singleton] at hy
    subst y
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_physical.mpr
      (hi.within (F.hc i) hw (F.own_output hi hr) hx (pathReach hxy))⟩
  forward := by
    intro k hk hr k' hkk x hx hx'
    obtain ⟨i,hi⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,i,
      hi.next (F.hc i) hw (F.own_output hi hr) hkk hx hx'⟩

end Family

end
end Paper.ShellCut
