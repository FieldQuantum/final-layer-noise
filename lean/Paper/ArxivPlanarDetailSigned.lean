import Paper.ArxivPlanarBits
import Paper.ArxivSigned

/-!
# SM S3, lines 1340–1394. The signed Möbius expansion at a fixed record

The indicator functions act on arbitrary defect patterns. The monomials
are actual products of dense/sparse marks of the two physical supports.
The last identity displays both linear terms and the full overlap term
of the determinant before taking an absolute value.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit
open Paper.CycleCircuit.WalshCost (D exterior unionWeight)
open Paper.ReviewSlide (block)
open Paper.ReviewWhole (allNear longFlag nearFlag)
open Paper.ArxivJoint (prescribed prescribed_mark determinant_sum)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)} {P : Labels}

def eventWeight (d K : ℕ) (J : Labels → ℝ) (p : SupportPair ↥M) : ℝ :=
  J (marks d K (occupied p))

theorem event_expansion (d K : ℕ) (J : Labels → ℝ) (p : SupportPair ↥M) :
    let F := family (grid (ReviewSlide.count L d K)) J
    eventWeight d K J p = ∑ A ∈ F, (mob J A • prescribed d K A) p := by
  simp only [eventWeight,Pi.smul_apply,smul_eq_mul,prescribed_mark]
  exact boolean_expansion (marks_sub d K (occupied p)) J

/-- Two unrelated families of monomials may prescribe the same block.
The two powersets in the sum are indexed independently. -/
theorem overlap_expansion (d K : ℕ) (G H : Labels → ℝ) (p : SupportPair ↥M) :
    let V := grid (ReviewSlide.count L d K)
    eventWeight d K G p * eventWeight d K H p =
      ∑ t ∈ family V G ×ˢ family V H,
        ((mob G t.1 * mob H t.2) • prescribed d K (t.1 ∪ t.2)) p := by
  intro V
  rw [event_expansion d K G p,event_expansion d K H p,sum_product,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,prescribed_mark,← mark_union]
  ring

private theorem scale_D (m : Finset ↥M → ℝ) (i j : ↥M) (g : SupportPair ↥M → ℝ) (a : ℝ) :
    D m i j (a • g) = a * D m i j g := by
  simp only [D,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem event_determinant (d K : ℕ) (J : Labels → ℝ) (m : Finset ↥M → ℝ) (i j : ↥M) :
    D m i j (eventWeight d K J) =
      ∑ A ∈ family (grid (ReviewSlide.count L d K)) J, mob J A * D m i j (prescribed d K A) := by
  simp_rw [← scale_D]
  exact determinant_sum m i j _ _ _ (event_expansion d K J)

theorem overlap_determinant (d K : ℕ) (G H : Labels → ℝ) (m : Finset ↥M → ℝ) (i j : ↥M) :
    let V := grid (ReviewSlide.count L d K)
    D m i j (fun p => eventWeight d K G p * eventWeight d K H p) =
      ∑ A ∈ family V G, ∑ B ∈ family V H,
        mob G A * mob H B * D m i j (prescribed d K (A ∪ B)) := by
  intro V
  rw [← sum_product']
  simp_rw [← scale_D]
  exact determinant_sum m i j _ _ _ (overlap_expansion d K G H)

/-- The exterior signs, gate values, basis, and marginal are the same
in all three sums. The empty family and complete overlap are included. -/
theorem measurement_mobius (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L)
    (hd : 4 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (W : Site L → Gate Qubit) (i j : ↥M) (U : Index σ L d → SpecialUnitary.SU4)
    (z : ↥M → Bool) :
    let m := exterior (walsh (Local.Plan.subLaw M (measurement σ L d W U))) z i j
    let V := grid (ReviewSlide.count L d K)
    let R := blockGap (block L d K i.val) (block L d K j.val)
    let G := truth (largeEvent R)
    let H := truth (allNear P)
    let E := fun A => D m i j (prescribed d K A)
    D m i j (fun _ => 1) =
      (∑ A ∈ family V G, mob G A * E A) + (∑ B ∈ family V H, mob H B * E B) -
        ∑ A ∈ family V G, ∑ B ∈ family V H, mob G A * mob H B * E (A ∪ B) := by
  intro m V R G H E
  calc
    _ = D m i j (unionWeight (weight d K i j P)) :=
      (measurement_identity hσ hL hd hk hn hp hu W i j U z).symm
    _ = D m i j (eventWeight d K G) + D m i j (eventWeight d K H) -
        D m i j (fun p => eventWeight d K G p * eventWeight d K H p) :=
      signed_cover m i j (longFlag R (marks d K)) (nearFlag P (marks d K))
    _ = _ := by rw [event_determinant,event_determinant,overlap_determinant]

end
end Paper.ArxivPlanar
