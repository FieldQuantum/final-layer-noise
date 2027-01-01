import Paper.RouteDualDegree
import Paper.RouteCycleDegrees

/-!
# SM 1364–1366. Even face degrees and the selected cycle

On a square the number of side changes in a closed four-step walk is
even. On a triangle with a new diagonal the two old sides both cross and
the diagonal does not. The handshaking identity gives parity on the
remaining exterior face. Conversely an even set of dual edges has even
intersection with every triangle and every original square.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset Edge} {p x y : Point}

theorem weight_side (V : Finset Point) (hx : x ∈ grid n) (hy : y ∈ grid n) (hs : side x y) :
    weight (cut n V) x y = if (x ∈ V ↔ y ∈ V) then 0 else 1 := by
  by_cases ha : x ∈ V <;> by_cases hb : y ∈ V <;>
    simp [weight,mem_cut,ha,hb,hx,hy,hs,side_symm hs]

private theorem even_four (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    Even ((if a ↔ b then 0 else 1 : ℕ) + (if b ↔ c then 0 else 1) +
      (if c ↔ d then 0 else 1) + (if d ↔ a then 0 else 1)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp only [ha,hb,hc,hd,iff_true,true_iff,iff_false,false_iff,not_true,not_false_eq_true,
      if_true,if_false] <;> decide

theorem square_even (V : Finset Point) (n : ℕ) : SquareEven n (cut n V) := by
  intro i j hi hj
  have ha : (i,j) ∈ grid n := grid_mem.mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have hb : (i+1,j) ∈ grid n := grid_mem.mpr ⟨hi,by dsimp; omega⟩
  have hc : (i+1,j+1) ∈ grid n := grid_mem.mpr ⟨hi,hj⟩
  have hd : (i,j+1) ∈ grid n := grid_mem.mpr ⟨by dsimp; omega,hj⟩
  rw [weight_side V ha hb (by simp [side,touch]; omega),weight_side V hb hc (by simp [side,touch]; omega),
    weight_side V hc hd (by simp [side,touch]; omega),weight_side V hd ha (by simp [side,touch]; omega)]
  exact even_four _ _ _ _

theorem triangle_two (hv : V ⊆ grid n) (hd : diagonal V x y) :
    degree (ends n V) (cut n V) (some (base x y,some (elbow x y))) = 2 := by
  have hz := corner_grid (diagonal_cell hv hd)
    ((corners hd (elbow x y)).mpr (.inr (.inr (.inl rfl))))
  have hn : elbow x y ∉ V := hd.2.2.2.1
  rw [triangle_degree hv Subset.rfl hd,weight_side V (hv hd.2.1) hz (triangle_sides hd).1,
    weight_side V hz (hv hd.2.2.1) (triangle_sides hd).2]
  simp [hd.2.1,hd.2.2.1,hn]

theorem invalid_degree (hv : V ⊆ grid n) (hC : C ⊆ cut n V) (q : Face)
    (hq : ¬valid n V q) : degree (ends n V) C q = 0 := by
  obtain _ | ⟨p,tag⟩ := q
  · exact (hq trivial).elim
  rw [degree_inc hv hC]
  refine sum_eq_zero fun e he => ?_
  apply if_neg
  obtain ⟨ha,hb,hn,hs,_⟩ := cut_info hv (hC he)
  exact fun h => hq ((side_face ha hb hn hs V p tag).mp h).1

theorem bounded_even (hv : V ⊆ grid n) (p : Point) (tag : Option Point) :
    Even (degree (ends n V) (cut n V) (some (p,tag))) := by
  by_cases h : valid n V (some (p,tag))
  · by_cases hd : divided V p
    · obtain ⟨x,y,hd,rfl⟩ := hd
      rcases (divided_faces hv hd tag).mp h with rfl|rfl
      · rw [triangle_two hv hd]
        decide
      · rw [base_comm,triangle_two hv (diagonal_symm hd)]
        decide
    · cases tag with
      | none =>
        obtain ⟨i,j⟩ := p
        rw [undivided_degree hv Subset.rfl hd,square_degree hv Subset.rfl i j h.1.1 h.1.2]
        exact square_even V n i j h.1.1 h.1.2
      | some z => exact (hd h.2.1).elim
  · rw [invalid_degree hv Subset.rfl _ h]
    exact Even.zero

/-- The exterior counts incidences with multiplicity, including
parallel edges connecting it to the same bounded face. -/
theorem all_even (hv : V ⊆ grid n) (q : Face) : Even (degree (ends n V) (cut n V) q) := by
  have h (f : Face) (hf : f ≠ none) : Even (degree (ends n V) (cut n V) f) := by
    obtain _ | ⟨p,tag⟩ := f
    · exact (hf rfl).elim
    · exact bounded_even hv p tag
  by_cases hq : q = none
  · subst q
    exact exterior_even _ _ none h
  · exact h q hq

theorem selected_squares (hv : V ⊆ grid n) (hC : C ⊆ cut n V)
    (he : ∀ q, Even (degree (ends n V) C q)) : SquareEven n C := by
  intro i j hi hj
  rw [← square_degree hv hC i j hi hj]
  have h := map_even (ends n V) C (fun q : Face => q.map Prod.fst) he (some (i,j))
  simp only [forget_ends] at h
  exact h

theorem selected_triangles (hv : V ⊆ grid n) (hC : C ⊆ cut n V)
    (he : ∀ q, Even (degree (ends n V) C q)) : TriangleEven V C := by
  intro x y hd
  exact (triangle_degree hv hC hd) ▸ he (some (base x y,some (elbow x y)))

end
end Paper.RouteDual
