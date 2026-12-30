import Paper.CycleCircuitExposedHits

/-!
# The S3 joint defect estimate for exposed blocks

The defects are exactly occupied blocks with at least one empty side
neighbor inside the grid. The factor 30 combines the nonempty neighbor
subsets and both alternatives for a hit.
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


open ShellJoint (charge_mark neighbor_expansion charge_signed)

def q (d : ℕ) := exp (-(d:ℝ)/10000000)

theorem q_small (hd : threshold ≤ d) : q d ≤ exp (-49) := by
  rw [q,exp_le_exp]
  linarith [large hd]

theorem absorb (hd : threshold ≤ d) (n : ℕ) :
    15^n * (2^n * (8 * exp (n * (-(d:ℝ)/5000000)))) ≤ 8 * (q d)^n := by
  have h : 30 * exp (-(d:ℝ)/5000000) ≤ q d := by
    have h' : (30:ℝ) ≤ exp 30 := by linarith [add_one_le_exp 30]
    refine (mul_le_mul_of_nonneg_right h' (exp_pos _).le).trans ?_
    rw [←exp_add,q,exp_le_exp]
    linarith [large hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h n)
    (by norm_num))
  rw [exp_nat_mul,show (30:ℝ) = 15 * 2 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

variable {M : Finset (Site L)}

theorem defect_cost (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : ↥M)
    (W : Labels) (hw : W ⊆ grid (N_of_Ld L d)) :
    (∫ u, rootCost (circuitSignedWalsh L d M) i j (fun S => mark W (defects d S)) u
      ∂circuitFlipMeasure L d M) ≤ 8 * (q d)^W.card := by
  have he := funext fun p : SupportPair ↥M => propext (defects_iff (d := d) W (occupied p))
  rw [charge_mark,he]
  refine le_trans ?_ (absorb hd W.card)
  exact neighbor_expansion (charge_signed (circuitSignedWalsh_flipLaw L d M) i j)
    (fun p => active d (occupied p)) (by positivity)
    (fun Z hz _ hs => prescribed_cost hd hN i j W Z hw hz hs)
    W ∅ (empty_subset _) (by simp) (fun _ hv hn => (hn hv).elim)

theorem joint (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : ↥M) :
    Joint (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (grid (N_of_Ld L d)) (defects d) (q d) := by
  refine ⟨?_,cost_integrable (circuitSignedWalsh_flipLaw L d M).bounded i j,
    defect_cost hd hN i j⟩
  intro S v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  exact blockOf_in_grid (le_trans (by decide) (depth_large hd)) hN x.1

end
end Paper.CycleCircuit.Exposed
