import Paper.ArxivConsistency
import Paper.CycleCircuitOrder
import Paper.ReviewTensorlocalGeometry

/-!
# Figure 1a and the site-level S3 estimate

Rows and columns start at zero at the upper left. The third layer in
the diagram is the lower vertical matching on the 3 × 3 grid. We use
the V2 schedule parameter without changing its numbering convention.
The site formulation below uses the two measured subsets directly.
-/

set_option autoImplicit false
namespace Paper.ArxivFigure
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.RouteRectangles (Lcost bitSum)
open scoped Classical
noncomputable section

def order := forward (Equiv.swap 2 3) 0

theorem admissible : DepthGeometry.Cyclic order := forward_cyclic _ _

def matching (L : ℕ) (r : Fin 4) : List (Site L × Site L) :=
  match r.val with
  | 0 => horizMatching L 0
  | 1 => horizMatching L 1
  | 2 => vertMatching L 1
  | _ => vertMatching L 0

theorem reindex (L : ℕ) (r : Fin 4) :
    matchingEdges L ((Equiv.swap (2 : Fin 4) 3) r) = matching L r := by
  fin_cases r <;> rfl

theorem figure_edges (L d : ℕ) :
    edges order L d = (List.range d).flatMap (fun t => matching L (standard t)) := by
  simp only [edges,order,forward,zero_add,reindex]

theorem distinct_third_layer : matchingEdges 3 2 ≠ matching 3 2 := by decide +kernel

variable {L d : ℕ} {M : Finset (Site L)}

/-- The actual site-level product of the defect indicators. -/
def product (d : ℕ) (W : Labels) (p : SupportPair ↥M) : ℝ :=
  ∏ v ∈ W, if v ∈ defectBlocks L d (p.1.image Subtype.val ∪ p.2.image Subtype.val)
           then 1 else 0

theorem product_eq (hd : 1 ≤ d) (W : Labels) :
    (product d W : SupportPair ↥M → ℝ) = ArxivJoint.prescribed d (K_of_d d) W := by
  funext p
  unfold product ArxivJoint.prescribed
  exact prod_congr rfl fun v _ => by
    rw [ArxivConsistency.site_masks hd,ShellJoint.flag]
    split <;> simp_all

/-- SM 452, 1096–1110 and Methods 522–530 for the cycle in the figure.
K is expressed as a real fourth-root ceiling. The integral uses one
SU(4) gate per occurrence. The estimate also covers the empty product. -/
theorem defect (hd : Local.threshold ≤ d)
    (hn : 2 ≤ max 1 (L / (20*d*⌈(d:ℝ)^((1:ℝ)/4)⌉₊)))
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels) :
    let B := bitSum order d R M i j (product d W)
    let C := Lcost order d R M i j (product d W)
    let E := ∫ S, B S ∂productHaar (Index order L d)
    Integrable B (productHaar (Index order L d)) ∧ E = C / 4 ∧
      C ≤ 8 * exp (-(1/4608000:ℝ)*d*W.card) ∧ E ≤ 2 * exp (-(1/4608000:ℝ)*d*W.card) := by
  rw [← Methods.cells_ceil] at hn
  have hn' : 1 ≤ N_of_Ld L d := by unfold N_of_Ld; omega
  simp only [product_eq (le_trans (by decide) (Local.depth_large hd) : 1 ≤ d)]
  exact ArxivDefect.fourth_root_joint admissible hd hn' R hij W

end
end Paper.ArxivFigure
