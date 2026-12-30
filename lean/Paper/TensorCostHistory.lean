import Paper.TensorCostDouble

/-! Change summation order from full configurations at each time to local
histories at each site. This is an exact identity on integer input data. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery

variable {L d : ℕ}

/-- Exchange space and time, pairing the forward and conjugate trajectories. -/
def histories (L d : ℕ) : (Fin (d+1) → Twin L) ≃ (Site L → Hist d) where
  toFun p v t := ((p t).1 v, (p t).2 v)
  invFun h t := (fun v => (h v t).1, fun v => (h v t).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transition_product (l : List (WordGate L)) (t : Fin d)
    (p : Fin (d+1) → Twin L) :
    transition l (p t.castSucc) (p t.succ) =
      (∏ v, if idle l v → histories L d p v t.castSucc = histories L d p v t.succ
        then 1 else 0) *
      (l.map (fun g => gate t g (histories L d p g.1) (histories L d p g.2.1))).prod := by
  let z := p t.castSucc
  let y := p t.succ
  have hi : (∀ v, idle l v → histories L d p v t.castSucc = histories L d p v t.succ) ↔
      (∀ v, idle l v → z.1 v = y.1 v) ∧ (∀ v, idle l v → z.2 v = y.2 v) :=
    ⟨fun h => ⟨fun v hv => congrArg Prod.fst (h v hv),
               fun v hv => congrArg Prod.snd (h v hv)⟩,
     fun h v hv => Prod.ext (h.1 v hv) (h.2 v hv)⟩
  have hg :
      (l.map (fun g => gate t g (histories L d p g.1) (histories L d p g.2.1))).prod =
      (l.map (fun g => element g z.1 y.1)).prod *
        star (l.map (fun g => element g z.2 y.2)).prod := by
    change (l.map (fun g => element g z.1 y.1 * star (element g z.2 y.2))).prod = _
    rw [List.prod_map_mul]
    exact congrArg (_ * ·) (List.prod_map_hom l (fun g => element g z.2 y.2)
      (starRingEnd GaussianInt))
  simp only [Fintype.prod_boole, hg, hi]
  change transition l z y = _
  rw [transition, matrix, matrix]
  by_cases h₁ : ∀ v, idle l v → z.1 v = y.1 v
  · by_cases h₂ : ∀ v, idle l v → z.2 v = y.2 v
    · rw [if_pos h₁, if_pos h₂, if_pos (And.intro h₁ h₂), one_mul]
    · rw [if_neg h₂, star_zero, mul_zero, if_neg (fun h => h₂ h.2), zero_mul]
  · rw [if_neg h₁, zero_mul, if_neg (fun h => h₁ h.1), zero_mul]

theorem path_eq_density (ls : Fin d → List (WordGate L)) (A : Finset (Site L))
    (i : Site L) (x : Site L → Bool) (s : Bool) (p : Fin (d+1) → Twin L) :
    path ls A i x s (histories L d p) =
      density [] (p 0) * (∏ t : Fin d, transition (ls t) (p t.castSucc) (p t.succ)) *
        finish A i x s (p (Fin.last d)) := by
  have hz : (∏ v, if histories L d p v 0 = 0 then (1 : GaussianInt) else 0) =
      density [] (p 0) := by rw [Fintype.prod_boole, density_initial]; rfl
  have he : (∏ v, if accept A i x s v (histories L d p v (Fin.last d))
      then (1 : GaussianInt) else 0) = finish A i x s (p (Fin.last d)) := by
    rw [Fintype.prod_boole]
    rfl
  simp only [path, wire, transition_product, prod_mul_distrib, hz, he]
  rw [prod_comm (s := (univ : Finset (Site L)))]
  ac_rfl

/-- The sum of the local doubled weights equals the event numerator of the
serial reference code. Neither nonzero event mass nor unitary entries are needed. -/
theorem paths_eq_numerator (ls : Fin d → List (WordGate L)) (hls : ∀ t, Matching (ls t))
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    (∑ h, path ls A i x s h) = (numerator (List.ofFn ls).flatten A i x s : GaussianInt) := by
  rw [← Equiv.sum_comp (histories L d)]
  simp only [path_eq_density]
  exact (density_paths ls hls (finish A i x s)).trans (density_trace _ A i x s)

end Paper.TensorCost
