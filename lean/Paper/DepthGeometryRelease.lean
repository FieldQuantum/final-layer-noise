import Paper.DepthGeometryCut
import Paper.DepthGeometryCycle

/-!
# Counting wires released by a single growing-region step
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {V : Box} {p q : Point} {i : Incidence} {a : Bool → ℕ} {m : Fin 4}
  {ℓ k : ℕ} {I : Finset Incidence}

/-- Record depth from a face and the position parallel to it. -/
def Face.encode (f : Face) (V : Box) (p : Point) : ℕ × ℕ :=
  (f.depth V p, coord (!f.normal) p)

theorem Face.encode_injective (f : Face) (V : Box) :
    Set.InjOn (f.encode V) (↑V.sites : Set Point) := by
  intro p hp q hq he
  have h₁ := Box.mem_axis.mp (Box.mem_sites.mp hp f.normal)
  have h₂ := Box.mem_axis.mp (Box.mem_sites.mp hq f.normal)
  obtain ⟨hd,ht⟩ := Prod.mk.inj he
  have hn : coord f.normal p = coord f.normal q := by
    unfold depth at hd
    split at hd <;> omega
  rw [← line_coord f.normal p,← line_coord f.normal q,hn,ht]

/-- Superset of the sites released by removing one layer from one strip,
encoded by normal depth and tangential position. -/
def Incidence.release (i : Incidence) (a : Bool → ℕ) (m : Fin 4) : Finset (ℕ × ℕ) :=
  if fixedAxis m = i.face.normal then
    range (a i.face.normal) ×ˢ
      {i.lo - (a (!i.face.normal)+1), i.hi + (a (!i.face.normal)+1)}
  else
    {a i.face.normal} ×ˢ Icc (i.lo - a (!i.face.normal)) (i.hi + a (!i.face.normal))

theorem Incidence.released (ho : i.omits V (a + step m) p)
    (hn : ¬ i.omits V a p) :
    i.face.encode V p ∈ i.release a m := by
  by_cases h : fixedAxis m = i.face.normal
  · have he : step m (!i.face.normal) = 1 := by simp [step,h]
    have hf : step m i.face.normal = 0 := by simp [step,h]
    simp only [omits,contains, Pi.add_apply,he,hf] at ho hn
    simp only [Face.encode, release,h, ↓reduceIte,mem_product,mem_range,
      mem_insert,mem_singleton]
    omega
  · have he : step m (!i.face.normal) = 0 := by
      have ht := Bool.eq_not_of_ne h
      simp [step,ht]
    have hf : step m i.face.normal = 1 := by simp [step,Ne.symm h]
    simp only [omits,contains,Pi.add_apply,he,hf] at ho hn
    simp only [Face.encode,release,h,↓reduceIte,mem_product,mem_singleton,mem_Icc]
    omega

theorem Incidence.card_release (hwidth : i.hi + 1 ≤ i.lo + ℓ + 3)
    (ha : ∀ b, a b ≤ k/2+1) (m : Fin 4) :
    (i.release a m).card ≤ (ℓ+3) * step m i.face.normal + (k+2) := by
  by_cases h : fixedAxis m = i.face.normal
  · simp only [release,h,↓reduceIte,card_product,card_range,step,mul_zero,zero_add]
    have hh : ({i.lo - (a (!i.face.normal)+1),i.hi + (a (!i.face.normal)+1)} :
        Finset ℕ).card ≤ 2 := card_le_two
    exact (Nat.mul_le_mul_left _ hh).trans (by have := ha i.face.normal; omega)
  · simp only [release,h,↓reduceIte,card_product,card_singleton,one_mul,
      Nat.card_Icc,step,Ne.symm h,mul_one]
    have := ha (!i.face.normal)
    omega



theorem encoded_card (f : Face) (V : Box) (C : Finset (ℕ × ℕ)) :
    (V.sites.filter fun p => f.encode V p ∈ C).card ≤ C.card :=
  card_le_card_of_injOn (f.encode V) (fun _ hp => (mem_filter.mp hp).2)
    ((f.encode_injective V).mono (by
      intro p hp
      exact (mem_filter.mp hp).1))

theorem fresh_step (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3)
    (ha : ∀ b, a b ≤ k/2+1) (m : Fin 4) (V : Box) :
    (active V I a \ active V I (a + step m)).card ≤
    ∑ i ∈ I, ((ℓ+3) * step m i.face.normal + (k+2)) := by
  let T := fun i : Incidence => V.sites.filter fun p =>
    i.face.encode V p ∈ i.release a m
  have hs : active V I a \ active V I (a + step m) ⊆ I.biUnion T := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
    obtain ⟨hv,hout⟩ := mem_active.mp hp₁
    rw [mem_active] at hp₂
    have hn : ¬ ∀ i ∈ I, ¬ i.omits V (a + step m) p := fun h => hp₂ ⟨hv,h⟩
    push_neg at hn
    obtain ⟨i,hi,ho⟩ := hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv, Incidence.released ho (hout i hi)⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro i hi
  exact (encoded_card _ _ _).trans (Incidence.card_release (hwidth i hi) ha m)

/-- Number of new active wires when `k` later layers remain. -/
def fresh (σ : ℕ → Fin 4) (d : ℕ) (V : Box) (I : Finset Incidence) (k : ℕ) : ℝ :=
  ((active V I (remaining σ d (d-k)) \
    active V I (remaining σ d (d-k-1))).card : ℝ)

theorem fresh_bound {σ : ℕ → Fin 4} {d : ℕ} (hσ : Cyclic σ) (hk : k < d)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3) (V : Box) :
    fresh σ d V I k ≤
    ∑ i ∈ I, (((ℓ : ℝ)+3) * step (σ (d-k-1)) i.face.normal + ((k:ℝ)+2)) := by
  have ha (b : Bool) : remaining σ d (d-k) b ≤ k/2+1 := by
    have := hσ.interval_bound (d-k) k b
    rwa [Nat.sub_add_cancel hk.le] at this
  unfold fresh
  rw [remaining_step σ (show d-k-1 < d by omega), show d-k-1+1 = d-k by omega]
  exact_mod_cast fresh_step hwidth ha (σ (d-k-1)) V


end

end Paper.DepthGeometry
