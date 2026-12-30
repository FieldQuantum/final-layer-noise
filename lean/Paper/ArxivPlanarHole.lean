import Paper.ArxivPlanarBits
import Paper.RouteRectanglesLattice

/-!
# SM S3. The physical unread-block bound at arbitrary width

The measured set is F together with the two endpoints. The input is the
joint cost bound for the dense/sparse marks of that physical circuit.
Only lattices with at least two blocks per axis need this estimate in
`all_sizes`. For a single block the spin bound suffices.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset MeasureTheory Real FinalLayer Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit
open Paper.ReviewSlide (block)
open Paper.ReviewWhole (factor beta)
open Paper.RouteRectangles (location)
open Paper.ShellCut (flipMeasure table)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {q : ℝ}

/-- Distance and hole decay for the physical SU(4) law in arbitrary
product measurement bases. The conditioning set excludes both endpoints. -/
theorem physical_hole (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d) (hk : 1 ≤ K)
    (hn : 1 ≤ ReviewSlide.count L d K) (hq : 0 < q) (hsmall : q ≤ exp (-49))
    (H : ∀ {M : Finset (Site L)} (i j : ↥M), i ≠ j →
      Joint (flipMeasure σ L d M) (table σ L d M) i j
        (grid (ReviewSlide.count L d K)) (marks d K) q)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : unread (block L d K) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (block L d K i) (block L d K j)
    let A := factor q (ReviewSlide.count L d K) R P.card
    specialCov σ L d W F i j ≤ 32 * A ∧ specialDelta σ L d W F i j ≤ 16 * A := by
  intro R A
  let S := insert i (insert j F)
  let a : ↥S := ⟨i,mem_insert_self _ _⟩
  let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
  have hab : a ≠ b := fun h => hij (congrArg Subtype.val h)
  have hq' := hsmall.trans (exp_le_one_iff.mpr (by norm_num))
  obtain ⟨h₁,_,_,h₂⟩ := physical_cover hσ hd hk hn hq.le hq' W F i j P hij hi hj hp hu (H a b hab)
  have hspin : specialCov σ L d W F i j ≤ 32 * A :=
    ReviewWhole.two_terms hq hsmall hs (specialCov_le_one hσ (size_of_endpoints hij) hd W hj i)
      (h₁.trans h₂)
  exact ⟨hspin,by rw [specialCov_eq_delta] at hspin; linarith only [hspin]⟩

/-- N = max(1, floor(L / (20 d K))). For N = 1 we use no assumption on
the density or defect cost of a hypothetical subdivision of the lattice. -/
theorem all_sizes (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d) (hk : 1 ≤ K)
    (hq : 0 < q) (hsmall : q ≤ exp (-49))
    (H : 2 ≤ ReviewSlide.count L d K → ∀ {M : Finset (Site L)} (i j : ↥M), i ≠ j →
      Joint (flipMeasure σ L d M) (table σ L d M) i j
        (grid (ReviewSlide.count L d K)) (marks d K) q)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (RouteRectangles.count L d K))
    (hu : unread (location L d K) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (location L d K i) (location L d K j)
    let A := factor q (RouteRectangles.count L d K) R P.card
    specialCov σ L d W F i j ≤ 32 * A ∧ specialDelta σ L d W F i j ≤ 16 * A := by
  by_cases h : 2 ≤ ReviewSlide.count L d K
  · have hn : 1 ≤ ReviewSlide.count L d K := by omega
    have he : location L d K = block L d K := funext fun _ => if_pos h
    rw [he] at hu
    rw [RouteRectangles.count,max_eq_right hn] at hp
    simp only [he,RouteRectangles.count,max_eq_right hn]
    exact physical_hole hσ hd hk hn hq hsmall (H h) W F i j P hij hi hj hp hu hs
  intro R A
  have hspin : specialCov σ L d W F i j ≤ 32 * A := by
    refine (specialCov_le_one hσ (size_of_endpoints hij) hd W hj i).trans ?_
    simp only [A,R,factor,RouteRectangles.count,max_eq_left (show ReviewSlide.count L d K ≤ 1 by omega),
      location,if_neg h,blockGap,natDist,Nat.sub_self,Nat.add_zero,max_self,
      Nat.cast_zero,Nat.cast_one,mul_zero,exp_zero,one_pow,one_mul]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right (exp_pos _).le)
  exact ⟨hspin,by rw [specialCov_eq_delta] at hspin; linarith only [hspin]⟩

/-- The logarithmic rate in the paper for q = exp(-c d). -/
theorem rate {c : ℝ} (h : 49 ≤ c * d) :
    let q := exp (-c * d)
    q ≤ exp (-49) ∧ beta (√(2*q)) = (c * d - log 2) / 24 ∧ 2 ≤ beta (√(2*q)) := by
  intro q
  have hq : q ≤ exp (-49) := exp_le_exp.mpr (by linarith)
  have hp : 0 < q := exp_pos _
  obtain ⟨_,_,hl,_,hb⟩ := ReviewWhole.small_activity hp hq
  refine ⟨hq,?_,hb⟩
  rw [beta,abs_of_nonpos (log_nonpos (by positivity) (by linarith)),
    Real.log_sqrt (by positivity),Real.log_mul (by norm_num) hp.ne']
  unfold q
  rw [log_exp]
  ring

end
end Paper.ArxivPlanar
