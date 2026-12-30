import Paper.ReviewDepthCountChart

/-!
# Explicit side clearances

Endpoints of merged omissions are the changes of the union indicator.
A new omission persists for at least one full original cell width.
After a return to the original face there is a full original gap, less
the expansions at its two ends.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {j r : ℤ}

theorem endpoint_margin (h : Slice ℓ V I a) (hj : Jump V I a f j) :
    foot V (!f.normal) + ℓ - depth a (!f.normal) ≤ j ∧
      j + ℓ - depth a (!f.normal) ≤ top V (!f.normal) := by
  obtain ⟨i,hi,rfl,hr⟩ := hj.endpoint
  obtain ⟨hl,hu,_⟩ := hj
  have := h.inside i hi
  have := h.length i hi
  have := h.leftGap i hi
  have := h.rightGap i hi
  simp only [foot,top,depth] at hl hu hr ⊢
  omega

theorem jump_distance (h : Slice ℓ V I a) (hj : Jump V I a f j)
    (hr : Jump V I a f r) (hjr : j < r) :
    (cut I a f j → j + ℓ ≤ r) ∧ j + ℓ - 2 * depth a (!f.normal) ≤ r := by
  obtain ⟨i,hi,rfl,he⟩ := hj.endpoint
  have hl := h.length i hi
  rcases he with ⟨_,he⟩|⟨hn,he⟩
  · suffices hs : j + ℓ ≤ r from ⟨fun _ => hs,by have := depth_nonneg a (!i.face.normal); omega⟩
    by_contra hn
    have hx (s : ℤ) (hs : j ≤ s ∧ s ≤ r) : cut I a i.face s :=
      ⟨i,hi,rfl,by unfold along depth; unfold depth at he; omega⟩
    exact hr.2.2 (iff_of_true (hx _ (by omega)) (hx _ (by omega)))
  · refine ⟨fun hc => (hn hc).elim,?_⟩
    have hx : ∃ s, j < s ∧ s ≤ r ∧ cut I a i.face s := by
      rcases hr.split with ⟨_,hp⟩ | ⟨hp,_⟩
      · exact ⟨r,hjr,le_rfl,hp⟩
      · exact ⟨r-1,by have : j ≠ r-1 := fun he => hn (he.symm ▸ hp); omega,by omega,hp⟩
    obtain ⟨s,h₁,h₂,u,hu,hf,hp⟩ := hx
    have hm : ¬along u a j := fun h' => hn ⟨u,hu,hf,h'⟩
    have hs := h.separation i hi u hu hf.symm
    simp only [along,hf,depth] at hp hm he ⊢
    omega

theorem clearance {σ : ℕ → Fin 4} (hσ : Cyclic σ) {d : ℕ} (hd : 550 ≤ d)
    (hℓ : 12*d ≤ 5*ℓ) (t : ℕ) (b : Bool) :
    2 * remaining σ d t b ≤ d + 2 ∧ d + 2 + 768 ≤ ℓ ∧
      2 * remaining σ d t b + 768 ≤ ℓ ∧
      ∀ k : ℕ, k ≤ 56 → remaining σ d t b + 2*k < ℓ - remaining σ d t b := by
  have := hσ.remaining_bound d t b
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k hk
  omega

theorem indentation_gap {σ : ℕ → Fin 4} (hσ : Cyclic σ) {d t : ℕ} (hd : 550 ≤ d)
    (hℓ : 12*d ≤ 5*ℓ) (h : Slice ℓ V I (remaining σ d t))
    (hj : Jump V I (remaining σ d t) f j)
    (hr : Jump V I (remaining σ d t) f r) (hjr : j < r) :
    j + 768 ≤ r := by
  have := (jump_distance h hj hr hjr).2
  unfold depth at this
  have := clearance hσ hd hℓ t (!f.normal)
  omega

end
end Paper.ContourShape.Corners
