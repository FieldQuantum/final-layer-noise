import Paper.RouteContourOrdinary
import Paper.ContourWalkArea

/-!
# The rectangle and reflection cutoffs on an active slice

The short-arc hypothesis refers to the locations of actual turns of
the active boundary. The minimum lengths below use the number of physical
sites to be flipped. They apply even before the corresponding oriented
walks are encoded for the finite positive-area counts.
-/

set_option autoImplicit false

namespace Paper.RouteAreas
open ContourSplit ContourSplit.Winding ContourShape Finset
open FinalLayer (Point)
open RouteContour (Away away_iff_flat)
open DepthGeometry (Box Incidence active)

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex} {θ : ℝ} {m : Fin 4}
  {V : Box} {I : Finset Incidence} {a : Bool → ℕ} {ℓ : ℕ}

theorem ordinary_reflection (h : Slice ℓ V I a) (ha : Arc (active V I a) C l)
    (hk : C.card ≤ 56)
    (ho : Away (active V I a) C.card (start l) ∨ Away (active V I a) C.card (finish l)) :
    let sites := (enclosed (active V I a) l).image pos
    ∃ b z, axis b (start l) = z ∧ axis b (finish l) = z ∧
      List.Chain' step (doubled b z l) ∧ finish (doubled b z l) = start (doubled b z l) ∧
      (doubled b z l).length - 1 = 2 * C.card ∧
      Disjoint sites (sites.image (mirrorCell b z)) ∧
      ∀ r, (∀ p ∈ doubled b z l, p ∈ box r) →
        region (doubled b z l) r = sites ∪ sites.image (mirrorCell b z) ∧
        (region (doubled b z l) r).card = 2 * (enclosed (active V I a) l).card := by
  intro sites
  have hp := ho.imp (away_iff_flat h hk).mp (away_iff_flat h hk).mp
  obtain ⟨_,b,z,hs,hf,hd⟩ := ordinary_face ha hp
  have hc := arc_boundary ha hp
  obtain ⟨n,hn⟩ := box_exists l
  have he : sites = region l n := physical_region ha.toTrace ha.shared hc hn
  have hi : Function.Injective pos := by
    intro x y e
    simpa [pos,Prod.ext_iff] using e
  have hs' : (region l n).card = (enclosed (active V I a) l).card := by
    rw [← he]
    exact card_image_of_injective _ hi
  refine ⟨b,z,hs,hf,doubled_chain ha.chain hf,
    doubled_closed (trace_nonempty ha.toTrace) hs hf,?_,?_,?_⟩
  · rw [doubled_length,ha.card_edges]
  · rw [he]
    exact disjoint_mirror hd hn
  · intro r hr
    rw [he,← hs']
    exact ⟨reflected_region ha.chain hs hf hd hn hr,reflected_card ha.chain hs hf hd hn hr⟩

theorem loop_sites (hl : Loop (active V I a) C l) :
    ((enclosed (active V I a) l).card : ℤ) = |area l| ∧
    16 * (enclosed (active V I a) l).card ≤ C.card ^ 2 :=
  ⟨physical_card ⟨_,Or.inl hl⟩ hl.toTrace (loop_boundary hl),loop_area hl⟩

theorem ordinary_sites (h : Slice ℓ V I a) (ha : Arc (active V I a) C l)
    (hk : C.card ≤ 56)
    (ho : Away (active V I a) C.card (start l) ∨ Away (active V I a) C.card (finish l)) :
    ((enclosed (active V I a) l).card : ℤ) = |area l| ∧
    8 * (enclosed (active V I a) l).card ≤ C.card ^ 2 := by
  have hp := ho.imp (away_iff_flat h hk).mp (away_iff_flat h hk).mp
  exact ⟨physical_card ⟨_,Or.inr ha⟩ ha.toTrace (arc_boundary ha hp),arc_area ha hp⟩

private theorem parity (hc : List.Chain' step l) :
    ((l.length - 1 : ℕ) : ℤ) % 2 =
      ((start l).1 + (start l).2 - (finish l).1 - (finish l).2) % 2 := by
  induction l with
  | nil => rfl
  | cons u t ih =>
    cases t with
    | nil => simp [start,finish]
    | cons v t =>
      obtain ⟨huv,hc⟩ := List.chain'_cons.mp hc
      specialize ih hc
      have he : finish (u :: v :: t) = finish (v :: t) := rfl
      rw [he]
      unfold step at huv
      simp only [List.length_cons,start,List.headD_cons] at ih ⊢
      omega

theorem loop_even (hl : Loop W C l) : Even C.card := by
  have hp := parity hl.chain
  rw [hl.closed,← hl.card_edges] at hp
  rw [Nat.even_iff]
  omega

private theorem threshold {k s d : ℕ} (hθ : 0.867 ≤ θ) (hk : 0 < k)
    (hA : k * s ≤ d^2) (ht : θ * d < (s : ℝ) * Real.log 2) : 5*k < 4*d := by
  refine ContourWalk.length_test (c := 867) (A := s) le_rfl hk ?_ ?_
  · exact_mod_cast hA
  · have h : ((867 : ℕ) : ℝ) / 1000 ≤ θ := by norm_num; linarith
    simpa only [Int.cast_natCast] using
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d)).trans_lt ht

theorem loop_cutoff (hl : Loop W C l) (hθ : 0.867 ≤ θ)
    (ht : θ * C.card < (enclosed W l).card * Real.log 2) : 22 ≤ C.card := by
  have := threshold hθ (by decide) (loop_area hl) ht
  obtain ⟨k,hk⟩ := loop_even hl
  omega

theorem ordinary_cutoff (ha : Arc W C l)
    (ho : Flat W C.card (start l) ∨ Flat W C.card (finish l)) (hθ : 0.867 ≤ θ)
    (ht : θ * C.card < (enclosed W l).card * Real.log 2) : 11 ≤ C.card := by
  have := threshold hθ (by decide) (arc_area ha ho) ht
  omega

theorem survivor_sites (hc : C ∈ catalogue W m θ) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) :
    θ * C.card < (enclosed W l).card * Real.log 2 := by
  have h := mem_catalogue.mp hc
  exact lt_of_not_ge fun he => h.2.2 ⟨enclosed W l,level_subset _ _ _,enclosed_walls h.1 ht hs,he⟩

theorem survivor_loop (hc : C ∈ catalogue W m θ) (hl : Loop W C l) (hθ : 0.867 ≤ θ) :
    22 ≤ C.card :=
  loop_cutoff hl hθ (survivor_sites hc hl.toTrace hl.straight)

theorem survivor_ordinary (h : Slice ℓ V I a) (hc : C ∈ catalogue (active V I a) m θ)
    (ha : Arc (active V I a) C l) (hk : C.card ≤ 56)
    (ho : Away (active V I a) C.card (start l) ∨ Away (active V I a) C.card (finish l))
    (hθ : 0.867 ≤ θ) : 11 ≤ C.card := by
  have hp := ho.imp (away_iff_flat h hk).mp (away_iff_flat h hk).mp
  exact ordinary_cutoff ha hp hθ (survivor_sites hc ha.toTrace (arc_boundary ha hp).straight)

end Paper.RouteAreas
