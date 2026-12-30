import Paper.ReviewDepthCountStraight
import Paper.ContourPressure

/-!
# Count with the true perimeter and turn count of the slice

A start farther than the arc length from every reachable turn has a
planar neighbourhood of the same radius. The resulting chart uses the
actual geometric perimeter and number of turns before applying their
upper bounds in terms of original incidences.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open scoped Classical
noncomputable section

variable {ℓ k : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {t r j d : ℤ} {u x v y : Vertex}

theorem cap_zone (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (f : Face) (t : ℤ) :
    zone V a f.normal f.high (cap V I a f t) := by
  have := lower_bounds V I a f.normal t
  have := lower_bounds V I a f.normal (t-1)
  have := upper_bounds V I a f.normal t
  have := upper_bounds V I a f.normal (t-1)
  rcases f with ⟨b,e⟩
  cases e <;> simp only [cap,zone,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem ordinary_face (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hp : Ordinary V I a k (faceRay V I a f t)) :
    Flat (active V I a) k (faceRay V I a f t).1 := by
  refine ⟨f.normal,cap V I a f t,t,rfl,f.high,?_⟩
  intro r s hr hs
  have hc : Cross (active V I a) f.normal f.high (cap V I a f t) s :=
    ordinary_cross h hp hs
  have hz : cap V I a f t = level V I a f s := by
    rcases hc.kind with hx|⟨m,hj,_⟩
    · exact hx
    · have hm := hj.margin h
      simp only [Bool.not_not] at hm
      have := cap_zone V I a f t
      unfold zone at this
      split at this <;> omega
  have hr' : BoxNear k (level V I a f s) (inward f.high (cap V I a f t)) := by
    unfold BoxNear inward
    split <;> omega
  have hx := line_cell.mp hc.1
  have hy := (h.corner_band (near_collar hk hr' hx.1)).mp hx.2
  rw [hz] at hr ⊢
  rw [line_cell,← h.band_face hk hr]
  exact ⟨And.left,fun hb => ⟨hb,(h.corner_band (near_collar hk hr hb)).mpr hy⟩⟩

theorem ordinary_jump (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hj : Jump V I a f j) (hd : 1 ≤ d ∧ d ≤ depth a f.normal)
    (hp : Ordinary V I a k (jumpRay V I a f j d)) :
    Flat (active V I a) k (jumpRay V I a f j d).1 := by
  refine ⟨!f.normal,j,place V f d,rfl,rise I a f j,?_⟩
  intro r s hr hs
  have hc : Cross (active V I a) (!f.normal) (rise I a f j) j s :=
    ordinary_cross h hp hs
  have hm := hj.margin h
  have hx : strip V a f s := by
    rcases hc.kind with he|⟨m,_,_,hm'⟩
    · have := lower_bounds V I a (!f.normal) s
      have := upper_bounds V I a (!f.normal) s
      cases he' : rise I a f j <;> rw [he'] at he <;> omega
    · have := h.room f.normal
      simp only [Bool.not_not] at hm'
      rcases f with ⟨b,e⟩
      cases e <;> cases m <;>
        simp only [strip,BoxNear,place,Bool.false_eq_true,↓reduceIte] at hm' hs hd this ⊢ <;>
        omega
  have hb : band V I a (!f.normal) s r := band.inner (by unfold BoxNear at hr; omega)
  rw [line_cell,Bool.not_not,h.band_strip hx,and_iff_right hb]
  exact hj.side h (by unfold BoxNear at hr; omega)

theorem ordinary_flat (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hp : Ordinary V I a k (u,x)) : Flat (active V I a) k u := by
  rcases h.arm_cases (h.mem_starts.mp hp.1) with
    ⟨f,t,_,he⟩|⟨f,j,d,hj,hl,hu,he⟩
  · have hu : u = (faceRay V I a f t).1 := congrArg Prod.fst he
    rw [hu]
    exact ordinary_face h hk (he ▸ hp)
  · have hu' : u = (jumpRay V I a f j d).1 := congrArg Prod.fst he
    rw [hu']
    exact ordinary_jump h hk hj ⟨hl,hu⟩ (he ▸ hp)

theorem classify (h : Slice ℓ V I a) (hk : k ≤ 56) (hu : (u,x) ∈ starts V I a)
    (hv : (v,y) ∈ starts V I a) (hn : Near k u v) :
    ((u,x) ∈ nearTurns V I a k ∧ (v,y) ∈ nearTurns V I a k) ∨ Agree (active V I a) u x v y := by
  by_cases hx : (u,x) ∈ nearTurns V I a k
  · by_cases hy : (v,y) ∈ nearTurns V I a k
    · exact .inl ⟨hx,hy⟩
    · exact .inr ((ordinary_flat h hk ⟨hv,hy⟩).agree hn.symm
        (h.mem_starts.mp hv) (h.mem_starts.mp hu)).symm
  · exact .inr ((ordinary_flat h hk ⟨hu,hx⟩).agree hn (h.mem_starts.mp hu) (h.mem_starts.mp hv))

def geometricChart (h : Slice ℓ V I a) :
    Chart (active V I a) V.sites.card (perimeter (active V I a)) (turns (active V I a)).card where
  roots := V.sites.image pos
  F := (starts V I a).image Prod.fst
  pairs := starts V I a
  bad := nearTurns V I a
  axis := normal (active V I a)
  roots_card := card_image_le
  F_card := card_image_le.trans (Nat.le_of_add_right_le (starts_perimeter h))
  pairs_card := Nat.le_of_add_right_le (starts_perimeter h)
  bad_card := nearTurns_card h
  root_mem := fun _ => interior_root
  pair_mem := fun _ _ hu he => h.mem_starts.mpr ⟨hu,he⟩
  classify := by
    intro k hk u x v y hu hv h₁ h₂
    exact (classify h hk hu hv ⟨h₁,h₂⟩).imp_right fun ha =>
      ⟨mem_image_of_mem Prod.fst hu,mem_image_of_mem Prod.fst hv,ha⟩

theorem geometric_counts (h : Slice ℓ V I a) (m : Fin 4) {c : ℕ} (hc : 867 ≤ c) :
    let W := active V I a
    ContourPressure.Counts card (catalogue W m (c / 1000 : ℝ)) c V.sites.card
      (perimeter W) (turns W).card :=
  ContourWalk.counts (geometricChart h) hc

theorem physical_lengths (h : Slice ℓ V I a) {x : ℝ}
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) :
    let W := active V I a
    (turns W).card ≤ 4 + 4*I.card ∧
      (perimeter W : ℝ) ≤ 4*487872000*x^2 + I.card*(ℓ:ℝ) :=
  ⟨h.turns_le,(Nat.cast_le.mpr h.perimeter_le).trans (ContourPressure.perimeter hV)⟩

theorem geometric_pressure (h : Slice ℓ V I a) {x : ℝ} (hx : 1 ≤ x) (hℓ : 1320 ≤ ℓ)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) (m : Fin 4) :
    ContourPressure.SlicePressure (active V I a) m x I.card ℓ := by
  obtain ⟨hj,hp⟩ := physical_lengths h hV
  exact ContourPressure.pressure_exp hx (Nat.cast_nonneg I.card) (by exact_mod_cast hℓ)
    (ContourPressure.box_area hV) hp (by exact_mod_cast hj) (geometricChart h) h.island

end
end Paper.ContourShape.Corners
