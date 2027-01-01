import Paper.RouteLogBits
import Paper.ReviewTensorGrid

/-!
# Real uniforms as a coupling of finite Boolean inputs

The real variables are used only in the proof. Reading the first b
binary digits gives exactly the finite tape distribution, with a fixed
half-open convention on dyadic boundaries. Keeping the second tape fixed
then couples two runs simultaneously for all later random choices.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
noncomputable section
open Finset MeasureTheory Paper.ReviewTensor
open Paper.LabelWords (empirical)

variable {V Y R Z : Type} {b : ℕ}

def digits (b : ℕ) (u : V → ℝ) : Blocks V b := fun i =>
  (word b).symm (if h : u i ∈ Set.Ico (0:ℝ) 1 then (cell_cover b h).choose
    else ⟨0,by positivity⟩)

theorem prefix_cell (b : ℕ) {u : V → ℝ} (hu : ∀ i, u i ∈ Set.Ico (0:ℝ) 1) (i : V) :
    u i ∈ cell (words V b (digits b u) i) := by
  change u i ∈ cell (word b (digits b u i))
  rw [digits,dif_pos (hu i),Equiv.apply_symm_apply]
  exact (cell_cover b (hu i)).choose_spec

private def box (r : Blocks V b) : Set (V → ℝ) :=
  Set.univ.pi fun i => cell (word b (r i))

private theorem box_iff {u : V → ℝ} {r : Blocks V b} :
    u ∈ box r ↔ (∀ i, u i ∈ Set.Ico (0:ℝ) 1) ∧ digits b u = r := by
  simp only [box,Set.mem_pi,Set.mem_univ,forall_true_left]
  constructor
  · intro h
    have hu (i : V) := cell_bounds _ (h i)
    refine ⟨hu,funext fun i => (word b).injective (Fin.ext ?_)⟩
    exact (cell_floor (prefix_cell b hu i)).symm.trans (cell_floor (h i))
  · rintro ⟨hu,rfl⟩
    exact prefix_cell b hu

variable [Fintype V]

theorem cube (V : Type) [Fintype V] :
    ∀ᵐ u ∂independent V, ∀ i, u i ∈ Set.Ico (0:ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine (coordinate_law i (Set.Ico (0:ℝ) 1)ᶜ).trans ?_
  rw [unitDraw,measureReal_restrict_apply' measurableSet_Ico]
  simp

private theorem box_mass (r : Blocks V b) :
    (independent V).real (box r) = 1/(2:ℝ)^(Fintype.card V * b) := by
  have he (a : Fin (2^b)) : unitDraw.real (cell a) = 1/(2:ℝ)^b := by
    rw [unitDraw,measureReal_restrict_apply' measurableSet_Ico,
      Set.inter_eq_self_of_subset_left (cell_bounds a),cell_volume]
  rw [box,measureReal_def,independent,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ i, unitDraw.real (cell (word b (r i)))) = _
  simp only [he,prod_const,card_univ,one_div,inv_pow,← pow_mul,Nat.mul_comm b]

variable [DecidableEq V]

/-- Every full block array has the same mass. Any function, including
a decision procedure with input-dependent branches, preserves this law. -/
theorem prefix_law [DecidableEq Y] (f : Blocks V b → Y) :
    law (independent V) (fun u => f (digits b u)) = empirical f := by
  funext y
  let W := univ.filter fun r => f r = y
  have he : {u | f (digits b u) = y} =ᵐ[independent V] ⋃ r ∈ W, box r := by
    filter_upwards [cube V] with u hu
    apply propext
    change f (digits b u) = y ↔ u ∈ ⋃ r ∈ W, box r
    exact ⟨fun h => Set.mem_iUnion₂.mpr
      ⟨digits b u,mem_filter.mpr ⟨mem_univ _,h⟩,box_iff.mpr ⟨hu,rfl⟩⟩,fun h => by
        obtain ⟨r,hr,hu'⟩ := Set.mem_iUnion₂.mp h
        rw [(box_iff.mp hu').2]
        exact (mem_filter.mp hr).2⟩
  have hd : (W : Set (Blocks V b)).PairwiseDisjoint box := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro r _ s _ ⟨u,hu,hv⟩
    exact (box_iff.mp hu).2.symm.trans (box_iff.mp hv).2
  have hbox (r : Blocks V b) : MeasurableSet (box r) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  rw [law,measureReal_congr he,measureReal_biUnion_finset hd
    (fun r _ => hbox r) (fun _ _ => measure_ne_top _ _),empirical,blocks_card]
  simp only [box_mass,sum_const,nsmul_eq_mul,W,← mul_div_assoc,mul_one,Nat.cast_pow,
    Nat.cast_ofNat]

/-- Exact mismatch identity for a shared downstream run. In particular,
one disagreement event covers every possible second tape. -/
theorem shared_run [DecidableEq Y]
    (F G : (V → ℝ) → Y) (C : Blocks V b → Y)
    (H : Y → R → Z) (K : Blocks V b → R → Z)
    (hc : ∀ u, (∀ i, u i ∈ Set.Ico (0:ℝ) 1) → G u = C (digits b u))
    (hk : ∀ r t, K r t = H (C r) t) :
    let μ := independent V
    law μ (fun u => C (digits b u)) = empirical C ∧
    μ.real {u | F u ≠ C (digits b u) ∨ ∃ t, H (F u) t ≠ K (digits b u) t} =
      μ.real {u | F u ≠ G u} := by
  refine ⟨prefix_law C,measureReal_congr ?_⟩
  filter_upwards [cube V] with u hu
  apply propext
  change (F u ≠ C (digits b u) ∨ ∃ t, H (F u) t ≠ K (digits b u) t) ↔ F u ≠ G u
  simp only [hc u hu,hk]
  exact ⟨fun h he => h.elim (fun h' => h' he) (fun ⟨_,h'⟩ => h' (by rw [he])),
    Or.inl⟩

end
end Paper.RouteLogBits
