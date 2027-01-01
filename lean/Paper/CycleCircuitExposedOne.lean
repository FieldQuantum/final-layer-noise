import Paper.CycleCircuitExposedTuple

/-!
# One-copy suppression for separated exposed sides
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


open ShellJoint (flag flag_all pick projection_triangle)

def chosen {W : Labels} (f : ∀ v ∈ W, Record) (v : Point) : Record :=
  if h : v ∈ W then f v h else (0,∅)

theorem chosen_mem {W : Labels} {R : Point → Finset Record} {f : ∀ v ∈ W, Record}
    (hf : f ∈ W.pi R) (v : Point) (hv : v ∈ W) : chosen f v ∈ R v := by
  rw [chosen,dif_pos hv]
  exact mem_pi.mp hf v hv

theorem selected_proj (hK : 8 ≤ K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (hs : side v u) (A : Labels) :
    flag (selected K v u A) = ∑ ξ ∈ records N K v u, flag (fits N K v u ξ A) := by
  have hc := selected_iff (A := A) hK hv hu hs
  by_cases hg : selected K v u A
  · obtain ⟨ξ,hξ,hh⟩ := hc.mp hg
    rw [sum_eq_single_of_mem ξ hξ]
    · simp [flag,hg,hh]
    · intro η hη hne
      exact if_neg (fun h => hne (unique_record (by omega) hv hη h hξ hh))
  rw [flag,if_neg hg]
  exact (sum_eq_zero (fun ξ hξ => if_neg (fun h => hg (hc.mpr ⟨ξ,hξ,h⟩)))).symm

theorem selected_proj_all (hK : 8 ≤ K) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid N) (hu : ∀ v ∈ W, U v ∈ grid N) (hs : ∀ v ∈ W, side v (U v))
    (A : Labels) :
    flag (∀ v ∈ W, selected K v (U v) A) =
      ∑ f ∈ W.pi (fun v => records N K v (U v)),
        flag (∀ v ∈ W, fits N K v (U v) (chosen f v) A) := by
  rw [flag_all]
  have he := prod_congr (s₁ := W) rfl fun v hv =>
    selected_proj hK (hw hv) (hu v hv) (hs v hv) A
  rw [he,prod_sum W (fun v => records N K v (U v))
    (fun v ξ => flag (fits N K v (U v) ξ A))]
  refine sum_congr rfl fun f _ => ?_
  rw [flag_all,←prod_attach W (fun v => flag (fits N K v (U v) (chosen f v) A))]
  exact prod_congr rfl fun v _ => by rw [chosen,dif_pos v.property]

theorem one_copy (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (N_of_Ld L d)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v)) :
    avgNorm (circuitFlipMeasure L d M)
      (pick (circuitSignedWalsh L d M)
        (fun S => ∀ v ∈ W, selected (K_of_d d) v (U v) (pattern d S))) ≤
      exp (-(d:ℝ)/100000)^W.card := by
  let R := fun v => records (N_of_Ld L d) (K_of_d d) v (U v)
  let w := fun (_ : Point) (_ : Record) => exp (-(d:ℝ)/50000)
  have hcost : (∏ v ∈ W, ∑ ξ ∈ R v, w v ξ) ≤ exp (-(d:ℝ)/100000)^W.card := by
    have hc (v : Point) (hv : v ∈ W) : (∑ ξ ∈ R v, w v ξ) ≤ exp (-(d:ℝ)/100000) := by
      rw [sum_const, nsmul_eq_mul]
      exact total_record_cost hd (hw hv) (hs v hv)
    simpa only [prod_const] using prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) hc
  refine le_trans ?_ hcost
  rw [prod_sum W R w]
  refine (projection_triangle (circuitSignedWalsh_flipLaw L d M) (W.pi R) _
    (fun f => tupleTest d W U (chosen f)) ?_).trans (sum_le_sum ?_)
  · intro S
    exact selected_proj_all (cell_eight hd) W U hw hu hs (pattern d S)
  intro f hf
  simpa only [w,prod_const,card_attach] using
    tuple_bound hd hN M W U (chosen f) hw hsep hu hs (chosen_mem hf)

end
end Paper.CycleCircuit.Exposed
