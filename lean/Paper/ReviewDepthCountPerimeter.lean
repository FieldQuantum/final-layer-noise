import Paper.ReviewDepthCountArms

/-!
# Global count of directed starts at the boundary

Each exposed wall has two ends. At each vertex, the number of possible
starts plus its signed turn is bounded by half the number of exposed ends.
Sum this and use the exact excess of four convex turns.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {W : Finset Point} {v : Vertex} {b e : Bool} {z t : ℤ}

theorem hit_of_outside (h : (b,e) ∈ outside (quad W v)) : hit W (!b) v := by
  refine ⟨inward e (axis b v),?_,faceAt_iff.mpr h⟩
  cases e <;> simp [inward]

theorem is_turn (h : occupied W v = 1 ∨ occupied W v = 3) : v ∈ turns W := by
  rw [← degree_eq] at h
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := (local_budget _).2.2.2.2 h
  exact mem_turns.mpr ⟨hit_of_outside hf,hit_of_outside he⟩

def tag (p : Σ _ : Vertex, D) : Edge × Bool := (faceAt p.1 p.2,p.2.2)

theorem tag_injective : Function.Injective tag := by
  rintro ⟨v,b,e⟩ ⟨w,c,f⟩ h
  change (faceAt v (b,e),e) = (faceAt w (c,f),f) at h
  obtain ⟨h,rfl⟩ := Prod.mk.inj h
  obtain ⟨hbc,ht,hz⟩ := wall_inj h
  change (!b) = (!c) at hbc
  have he : b = c := by simpa using hbc
  subst c
  have hx : axis b v = axis b w := by
    change inward e (axis b v) = inward e (axis b w) at hz
    cases e <;> simp [inward] at hz <;> exact hz
  have hv : v = w := by rw [← line_axis b v,← line_axis b w,hx,ht]
  rw [hv]

theorem total_outside (V : Box) (W : Finset Point) :
    (∑ v ∈ vertices V, (outside (quad W v)).card) ≤ 2 * perimeter W := by
  let F := fun v => outside (quad W v)
  have hs : ((vertices V).sigma F).image tag ⊆ boundary W ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨⟨v,d⟩,hp,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨faceAt_iff.mpr (mem_sigma.mp hp).2,mem_univ _⟩
  have h := card_le_card hs
  rw [card_image_of_injective _ tag_injective,card_sigma,card_product,card_univ,
    Fintype.card_bool,mul_comm] at h
  exact h

theorem root_inside (ha : Arm (active V I a) (ray b e z t)) :
    line b z t ∈ vertices V := by
  have hp := line_cell.mp (ray_arm.mp ha).1
  have hn := hp.1.outer
  have ht := hp.2.outer
  rw [vertices,mem_product,side,side,mem_Icc,mem_Icc]
  cases b <;> cases e <;> simp [line,inward] at hn ht ⊢ <;> omega

theorem total_inside (h : Slice ℓ V I a) :
    (starts V I a).card ≤ ∑ v ∈ vertices V, (inside (quad (active V I a) v)).card := by
  let F := fun v => inside (quad (active V I a) v)
  let φ : (Σ _ : Vertex, D) → Vertex × Vertex := fun p => rayAt p.1 p.2
  have hs : starts V I a ⊆ ((vertices V).sigma F).image φ := by
    rintro ⟨v,x⟩ hv
    have ha := h.mem_starts.mp hv
    obtain ⟨b,e,z,t,he⟩ := ha.ray_cases
    rw [he] at ha ⊢
    have hf : rayAt (line b z t) (b,e) = ray b e z t := by simp [rayAt]
    refine mem_image.mpr ⟨⟨line b z t,b,e⟩,mem_sigma.mpr ⟨root_inside ha,?_⟩,hf⟩
    exact arm_iff.mp (by rwa [hf])
  have h' := (card_le_card hs).trans card_image_le
  rw [card_sigma] at h'
  exact h'

theorem starts_perimeter (h : Slice ℓ V I a) :
    (starts V I a).card + 4 ≤ perimeter (active V I a) := by
  have hc := sum_le_sum (s := vertices V) fun v _ =>
    (local_budget (quad (active V I a) v)).1
  simp_rw [degree_eq] at hc
  rw [← mul_sum,sum_add_distrib,signed_sum h,← Nat.cast_sum,← Nat.cast_sum] at hc
  have hi := total_inside h
  have he := total_outside V (active V I a)
  omega

theorem starts_at (h : Slice ℓ V I a) (v : Vertex) :
    let W := active V I a
    let n := ((starts V I a).filter fun p => p.1 = v).card
    (occupied W v = 1 → n = 0) ∧ (occupied W v = 2 → n ≤ 1) ∧
      (occupied W v = 3 → n ≤ 2) := by
  intro W n
  have hs : (starts V I a).filter (fun p => p.1 = v) ⊆ (inside (quad W v)).image (rayAt v) := by
    rintro ⟨u,x⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    change u = v at he
    subst u
    have ha := h.mem_starts.mp hp
    obtain ⟨b,e,z,t,hv⟩ := ha.ray_cases
    have hd : rayAt v (b,e) = (v,x) := by
      have h₀ : v = line b z t := congrArg Prod.fst hv
      rw [hv,h₀]
      simp [rayAt]
    exact mem_image.mpr ⟨(b,e),arm_iff.mp (by rwa [hd]),hd⟩
  have hle : n ≤ (inside (quad W v)).card := (card_le_card hs).trans card_image_le
  obtain ⟨_,hx,hy,hz,_⟩ := local_budget (quad W v)
  rw [degree_eq] at hx hy hz
  omega

end
end Paper.ContourShape.Corners
