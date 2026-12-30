import Paper.ReviewDepthCountTurns

/-!
# Exceptional short arc starts counted by actual turns

At a turn use its at most two starts. For each exposed direction, every
one of the next k positions on that line contributes at most one flat
start. Including positions after an intervening turn only enlarges the
cover. The separate chart bound used by the pressure theorem can also
count against the larger budget of original incidence endpoints.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open scoped Classical
noncomputable section

def pointAlong (v : Vertex) (d : D) (n : ℕ) : Vertex :=
  line d.1 (axis d.1 v + if d.2 then -((n:ℤ)+1) else n+1) (axis (!d.1) v)

def flatStarts (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (v : Vertex) :=
  (starts V I a).filter fun p => p.1 = v ∧ occupied (active V I a) v = 2

def nearby (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) (v : Vertex) :=
  ((starts V I a).filter fun p => p.1 = v) ∪
    (outside (quad (active V I a) v)).biUnion fun d =>
       (range k).biUnion fun i => flatStarts V I a (pointAlong v d i)

def nearTurns (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) :=
  (turns (active V I a)).biUnion fun v => nearby V I a k v

variable {ℓ k : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ} {v : Vertex}

theorem mem_nearTurns {p : Vertex × Vertex} :
    p ∈ nearTurns V I a k ↔ p ∈ starts V I a ∧
      ∃ v ∈ turns (active V I a), p.1 = v ∨
        ∃ d, faceAt v d ∈ boundary (active V I a) ∧
          ∃ i < k, p.1 = pointAlong v d i ∧ occupied (active V I a) p.1 = 2 := by
  simp only [nearTurns,nearby,mem_biUnion,mem_union,mem_filter,mem_range,flatStarts,
    faceAt_iff]
  constructor
  · rintro ⟨v,hv,hp|⟨d,hd,i,hi,hp,he,ho⟩⟩
    · exact ⟨hp.1,v,hv,.inl hp.2⟩
    · exact ⟨hp,v,hv,.inr ⟨d,hd,i,hi,he,he.symm ▸ ho⟩⟩
  · rintro ⟨hp,v,hv,he|⟨d,hd,i,hi,he,ho⟩⟩
    · exact ⟨v,hv,.inl ⟨hp,he⟩⟩
    · exact ⟨v,hv,.inr ⟨d,hd,i,hi,hp,he,he ▸ ho⟩⟩

theorem flatStarts_card (h : Slice ℓ V I a) (v : Vertex) :
    (flatStarts V I a v).card ≤ 1 := by
  by_cases hv : occupied (active V I a) v = 2
  · simpa [flatStarts,hv] using (starts_at h v).2.1 hv
  · simp [flatStarts,hv]

theorem nearby_card (h : Slice ℓ V I a) (hv : v ∈ turns (active V I a)) (k : ℕ) :
    (nearby V I a k v).card ≤ 2*(1+k) := by
  refine (card_union_le _ _).trans ?_
  rw [mul_add,mul_one]
  apply Nat.add_le_add (starts_at_most_two h v)
  apply card_biUnion_le.trans
  rw [← (turn_degree h hv).2, ← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d _
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun i _ => flatStarts_card h (pointAlong v d i))).trans ?_
  simp

theorem nearTurns_card (h : Slice ℓ V I a) (k : ℕ) :
    (nearTurns V I a k).card ≤ 2 * (turns (active V I a)).card * (1+k) := by
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun _ hv => nearby_card h hv k)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

end
end Paper.ContourShape.Corners
