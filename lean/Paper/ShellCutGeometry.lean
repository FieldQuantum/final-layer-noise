import Paper.DepthGeometryCut
import Paper.ShellCutCircuit

/-!
# S11 retained gate list and its geometric coordinates

The list of one layer is written in the same orientation and enumeration
as the physical circuit. The swap calculation uses the reversed list.
-/

set_option autoImplicit false

namespace Paper.ShellCut
open FinalLayer Finset Paper.Circuit Paper.LocalGeometry Paper.DepthGeometry
open Paper.CircuitDisintegration
open scoped Classical

noncomputable section

variable {σ : ℕ → Fin 4} {L d t : ℕ} {V : Box} {I : Finset Incidence}
  {e : Site L × Site L} {m : Fin 4}

def physical (L : ℕ) (X : Finset Point) : Finset (Site L) :=
  univ.filter fun x => siteToPoint x ∈ X

@[simp] theorem mem_physical {X : Finset Point} {x : Site L} :
    x ∈ physical L X ↔ siteToPoint x ∈ X := by simp [physical]

theorem in_grid (x : Site L) : siteToPoint x ∈ grid L :=
  mem_product.mpr ⟨mem_range.mpr x.1.2, mem_range.mpr x.2.2⟩

theorem from_grid {p : Point} (hp : p ∈ grid L) : ∃ x : Site L, siteToPoint x = p := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact ⟨(⟨p.1, mem_range.mp h₁⟩, ⟨p.2, mem_range.mp h₂⟩), rfl⟩

theorem physical_image {X : Finset Point} (hX : X ⊆ grid L) :
    (physical L X).image siteToPoint = X := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_physical.mp hx
  · intro hp
    obtain ⟨x,rfl⟩ := from_grid (hX hp)
    exact mem_image.mpr ⟨x,mem_physical.mpr hp,rfl⟩

theorem matching_inc_iff :
    e ∈ matchingEdges L m ↔ siteToPoint e.2 = inc (fixedAxis m) (siteToPoint e.1) ∧
    coord (!(fixedAxis m)) (siteToPoint e.1) % 2 = m.val % 2 := by
  fin_cases m <;> simp only [matchingEdges, Fin.val_zero, Fin.val_one, Fin.val_two,
    mem_horizMatching, mem_vertMatching] <;>
    simp [siteToPoint, fixedAxis, inc, atLine, coord, Fin.ext_iff] <;> omega

theorem matching_reach (he : e ∈ matchingEdges L m) :
    Reach (step m) (siteToPoint e.1) (siteToPoint e.2) := by
  rw [(matching_inc_iff.mp he).1]
  exact fixed_reach _ _

/-- Both outputs survive the incidence-dependent omissions. -/
def Kept (σ : ℕ → Fin 4) (d : ℕ) (V : Box) (I : Finset Incidence)
    (t : ℕ) (e : Site L × Site L) : Prop :=
  siteToPoint e.1 ∈ active V I (remaining σ d (t+1)) ∧
  siteToPoint e.2 ∈ active V I (remaining σ d (t+1))

theorem Kept.inside (he : Kept σ d V I t e) :
    siteToPoint e.1 ∈ V.sites ∧ siteToPoint e.2 ∈ V.sites :=
  ⟨active_subset _ _ _ he.1, active_subset _ _ _ he.2⟩

def layers (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence)
    (t : ℕ) : List Edge :=
  ((matchingEdges L (σ t)).filter fun e => decide (Kept σ d V I t e)).map fun e =>
    (siteToPoint e.1, siteToPoint e.2)

def backward (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence) : List Edge :=
  ((List.range d).flatMap (layers σ L d V I)).reverse

def idle (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence)
    (A : Finset Point) : Finset Point :=
  A.filter fun p => ∀ e ∈ backward σ L d V I, p ≠ e.1 ∧ p ≠ e.2

theorem mem_layers {g : Edge} :
    g ∈ layers σ L d V I t ↔ ∃ e ∈ matchingEdges L (σ t), Kept σ d V I t e ∧
      (siteToPoint e.1, siteToPoint e.2) = g := by
  simp only [layers, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem mem_backward {g : Edge} :
    g ∈ backward σ L d V I ↔ ∃ t < d, ∃ e ∈ matchingEdges L (σ t), Kept σ d V I t e ∧
      (siteToPoint e.1, siteToPoint e.2) = g := by
  simp only [backward, List.mem_reverse, List.mem_flatMap, List.mem_range, mem_layers]

theorem idle_subset (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence)
    (A : Finset Point) : idle σ L d V I A ⊆ A := filter_subset _ _

theorem backward_inside {g : Edge} (hg : g ∈ backward σ L d V I) :
    g.1 ∈ V.sites ∧ g.2 ∈ V.sites := by
  obtain ⟨_,_,_,_,he,rfl⟩ := mem_backward.mp hg
  exact he.inside

theorem mem_layers_iff (hV : V.sites ⊆ grid L) {p q : Point} :
    (p,q) ∈ layers σ L d V I t ↔
      p ∈ active V I (remaining σ d (t+1)) ∧ q ∈ active V I (remaining σ d (t+1)) ∧
      q = inc (fixedAxis (σ t)) p ∧ coord (!(fixedAxis (σ t))) p % 2 = (σ t).val % 2 := by
  rw [mem_layers]
  constructor
  · rintro ⟨e,he,hk,hpq⟩
    rcases Prod.mk.inj hpq with ⟨rfl,rfl⟩
    exact ⟨hk.1,hk.2,matching_inc_iff.mp he⟩
  · rintro ⟨hp,hq,he⟩
    obtain ⟨x,rfl⟩ := from_grid (hV (active_subset _ _ _ hp))
    obtain ⟨y,rfl⟩ := from_grid (hV (active_subset _ _ _ hq))
    exact ⟨(x,y), matching_inc_iff.mpr he, ⟨hp,hq⟩, rfl⟩

theorem layers_nodup (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence)
    (t : ℕ) : (layers σ L d V I t).Nodup := by
  apply List.Nodup.map _ ((matchingEdges_nodup L (σ t)).filter _)
  intro e f h
  exact Prod.ext (siteToPoint_injective L (congrArg Prod.fst h))
    (siteToPoint_injective L (congrArg Prod.snd h))

theorem layers_disjoint {g h : Edge} (hg : g ∈ layers σ L d V I t)
    (hh : h ∈ layers σ L d V I t) (hne : g ≠ h) :
    g.1 ≠ h.1 ∧ g.1 ≠ h.2 ∧ g.2 ≠ h.1 ∧ g.2 ≠ h.2 := by
  obtain ⟨e,he,_,rfl⟩ := mem_layers.mp hg
  obtain ⟨f,hf,_,rfl⟩ := mem_layers.mp hh
  have hne' : e ≠ f := by rintro rfl; exact hne rfl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := matchingEdges_disjoint he hf hne'
  exact ⟨fun h => h₁ (siteToPoint_injective L h), fun h => h₂ (siteToPoint_injective L h),
    fun h => h₃ (siteToPoint_injective L h), fun h => h₄ (siteToPoint_injective L h)⟩

end
end Paper.ShellCut
