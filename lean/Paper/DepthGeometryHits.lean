import Paper.DepthGeometryWitness
import Paper.DepthGeometryGridBounds

/-!
# Producing the separated witness squares from shell locations
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {L M ℓ K r : ℕ} {B : Box} {x y p q v : Point} {b : Bool}
  {P : Partition L M ℓ} {S : Finset Point} {m : Fin 4}

def normalAxis (K : ℕ) (v c : Point) : Bool :=
  decide (axisDist K v.2 c.2 ≤ axisDist K v.1 c.1)

theorem normal_eq (K : ℕ) (v c : Point) :
    axisDist K (coord (normalAxis K v c) v) (coord (normalAxis K v c) c) =
    blockDist K v c := by
  unfold normalAxis blockDist
  by_cases h : axisDist K v.2 c.2 ≤ axisDist K v.1 c.1
  · simp [h,coord,max_eq_left h]
  · simp [h,coord,max_eq_right (le_of_not_ge h)]

theorem axis_le_block (K : ℕ) (v c : Point) (b : Bool) :
    axisDist K (coord b v) (coord b c) ≤ blockDist K v c := by
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem axisDist_change (K v i j : ℕ) (h : Nat.dist i j ≤ 1) :
    axisDist K v j ≤ axisDist K v i + 1 := by
  unfold Nat.dist at h
  unfold axisDist
  omega

theorem projection_gap (hx : x ∈ grid L) (hy : y ∈ grid L)
    (hxr : Reach (fun _ => r) x p) (hyr : Reach (fun _ => r) y q)
    (hℓ : 2*(r+100) ≤ ℓ)
    (hsep : blockDist K v (P.cell x) + 2 ≤
      axisDist K (coord b v) (coord b (P.cell y))) :
    Disjoint ((B.clip p 100).axis b) ((B.clip q 100).axis b) := by
  apply disjoint_left.mpr
  intro j hp hq
  have h₁ := (Box.mem_clip_axis.mp hp).2
  have h₂ := (Box.mem_clip_axis.mp hq).2
  have h₃ := hxr b
  have h₄ := hyr b
  have h₅ : Nat.dist (coord b x) (coord b y) ≤ ℓ := by
    simp only [Nat.dist] at h₁ h₂ h₃ h₄ ⊢
    omega
  have h₆ := axisDist_change K (coord b v) _ _ (P.cell_close hx hy b h₅)
  have := axis_le_block K v (P.cell x) b
  omega

theorem Box.disjoint_of_axis {C : Box}
    (h : Disjoint (B.axis b) (C.axis b)) : Disjoint B.sites C.sites :=
  disjoint_left.mpr fun _ hb hc => disjoint_left.mp h
    (Box.mem_sites.mp hb b) (Box.mem_sites.mp hc b)

/-- Each shell index has an output hit and an axis-normal buffer.
No assumption about emptiness of intervening layers is used. -/
structure LocatedHits (P : Partition L M ℓ) (B : Box) (K r : ℕ) (v : Point)
    (A : Finset ℕ) (X : ℕ → Point) : Prop where
  site : ∀ i ∈ A, X i ∈ grid L
  shell : ∀ i ∈ A, blockDist K v (P.cell (X i)) = 2*i
  normal : ∀ i ∈ A, Buffer B (normalAxis K v (P.cell (X i))) (X i) (r+6)

variable {A : Finset ℕ} {X : ℕ → Point}

def wallOf (P : Partition L M ℓ) (B : Box) (K r : ℕ) (v x : Point) : Wall :=
  chooseWall B (normalAxis K v (P.cell x)) r x



theorem LocatedHits.squares (h : LocatedHits P B K r v A X)
    (hℓ : 2*(r+100) ≤ ℓ) (hB : ∀ b, 2*r+101 ≤ (B.axis b).card)
    (hal : Aligned B.sites S m)
    (hw : ∀ i ∈ A, ∃ p ∈ B.sites, p ∈ S ∧ Reach (fun _ => r) (X i) p) :
    ∃ R, SquareFamily B S m A (fun i => wallOf P B K r v (X i)) R := by
  choose! p hp hb hr using hw
  let R := fun i => B.clip (p i) 100
  let n := fun i => normalAxis K v (P.cell (X i))
  have sep : ∀ i ∈ A, ∀ j ∈ A, i < j →
      Disjoint ((R i).axis (n j)) ((R j).axis (n j)) := by
    intro i hi j hj hij
    apply projection_gap (P := P) (K := K) (v := v) (h.site i hi) (h.site j hj)
      (hr i hi) (hr j hj) hℓ
    rw [h.shell i hi,show n j = normalAxis K v (P.cell (X j)) from rfl,normal_eq,h.shell j hj]
    omega
  refine ⟨R,fun i _ => B.clip_subset (p i) 100,?_,?_,?_⟩
  · intro i hi
    exact hitSquare_of_reach hal (hp i hi) (hb i hi) _ (h.normal i hi) hB (hr i hi)
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Box.disjoint_of_axis (sep i hi j hj hl)
    · exact (Box.disjoint_of_axis (sep j hj i hi hl)).symm
  · intro i hi j hj hne heq
    change n i = n j at heq
    change Disjoint ((R i).axis (n i)) ((R j).axis (n j))
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [heq]; exact sep i hi j hj hl
    · rw [← heq]; exact (sep j hj i hi hl).symm


/-- Shell period bound from support locations and genuine matching alignment.
The support, assignment of walls and endpoint parity do not vary with time. -/
theorem LocatedHits.period (h : LocatedHits P B K r v A X)
    (hℓ : 2*(r+100) ≤ ℓ) (hB : ∀ b, 2*r+101 ≤ (B.axis b).card)
    {σ : ℕ → Fin 4} {slice : ℕ → Finset Point} {t U : ℕ}
    (hσ : Cyclic σ) (hu : ∀ b, U ≤ (B.axis b).card) (hA : 5 * A.card ≤ U)
    (hs : ∀ j, t ≤ j → j < t+4 →
      Miss B (slice j) U ∧ Aligned B.sites (slice j) (σ j) ∧
      ∀ i ∈ A, ∃ p ∈ B.sites, p ∈ slice j ∧ Reach (fun _ => r) (X i) p) :
    4 * (379/100 : ℝ) * A.card ≤
      ∑ i ∈ range 4, (disagreements B.sites (slice (t+i)) : ℝ) := by
  apply shell_period (W := fun i => wallOf P B K r v (X i)) hσ hu hA
  intro j h₁ h₂
  obtain ⟨hm,ha,hw⟩ := hs j h₁ h₂
  exact ⟨hm,h.squares hℓ hB ha hw⟩


end

end Paper.DepthGeometry
