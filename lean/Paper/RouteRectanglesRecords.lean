import Paper.RouteRectanglesPhysical

/-!
# Exact record counts and contraction of extra averages on the S3 density

Keep the cardinality of the actual tuple family in the first bound.
The following two inequalities replace it by the printed combinatorial
estimate and then absorb the entropy. Extra misses need no separation.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset Real FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.CircuitDisintegration
open Paper.ReviewWhole.Variable (Width tupleTest active selected_iff_active pattern)
open Paper.CycleCircuit.Exposed (records records_card selected_proj_all chosen chosen_mem)
open Paper.ShellJoint (flag flag_all)
open Paper.ShellCut (table flipMeasure table_flipLaw)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

theorem first_partition (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K)
    (W : Labels) (U : Point → Point) (hw : W ⊆ grid (ReviewSlide.count L d K))
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K))
    (hs : ∀ v ∈ W, side v (U v)) (S : Finset ↥M) :
    (∏ v ∈ W, flag (v ∈ active d K S ∧ U v ∉ active d K S)) =
      ∑ f ∈ W.pi (fun v => records (ReviewSlide.count L d K) K v (U v)),
        flag (tupleTest d K W U (chosen f) S) := by
  have hd : 1 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  have h := selected_proj_all H.eight W U hw hu hs (pattern d K S)
  rw [flag_all] at h
  simp_rw [selected_iff_active hd H.positive hN] at h
  exact h

theorem tuple_count (H : Width d K) (W : Labels) (U : Point → Point)
    {N : ℕ} (hw : W ⊆ grid N) (hs : ∀ v ∈ W, side v (U v)) :
    (W.pi (fun v => records N K v (U v))).card ≤ ((K/8)*2^(3*K^2))^W.card := by
  rw [card_pi,←prod_const]
  exact prod_le_prod' fun v hv => records_card H.positive (hw hv) (hs v hv)

/-- Raise the per-pair record budget to the number of prescribed centers. -/
theorem entropy_cost (H : Width d K) (a : ℕ) :
    (((K/8:ℕ):ℝ)*2^(3*K^2) * exp (-(d:ℝ)/46080))^a ≤ exp (-(d:ℝ)/92160*a) := by
  have hk := H.eight
  have hr : 0 < ((K/8:ℕ):ℝ) := by exact_mod_cast (show 0 < K/8 by omega)
  have hc : ((K/8:ℕ):ℝ)*2^(3*K^2) ≤ exp ((d:ℝ)/92160) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul hr.ne' (by positivity),log_pow]
    push_cast
    exact H.record_entropy.2
  rw [mul_comm _ (a:ℝ),exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ a
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem physical_records (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (R : Site L → Gate Qubit)
    (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (ReviewSlide.count L d K)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (ReviewSlide.count L d K)) (hs : ∀ v ∈ W, side v (U v)) :
    let J := W.pi (fun v => records (ReviewSlide.count L d K) K v (U v))
    let a := (J.card:ℝ) * exp (-(d:ℝ)/46080 * W.card)
    let b := (((K/8:ℕ):ℝ) * 2^(3*K^2) * exp (-(d:ℝ)/46080))^W.card
    L1 σ d R M (fun S => ∏ v ∈ W, flag (v ∈ active d K S ∧ U v ∉ active d K S)) ≤ a ∧
      a ≤ b ∧ b ≤ exp (-(d:ℝ)/92160 * W.card) := by
  intro J a b
  refine ⟨?_,?_,entropy_cost H W.card⟩
  · obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hN
    let G := fun S : Finset ↥M => ∀ v ∈ W, v ∈ active d K S ∧ U v ∉ active d K S
    have he (S : Finset ↥M) : flag (G S) =
        ∑ f ∈ J, flag (tupleTest d K W U (chosen f) S) := by
      rw [show flag (G S) = _ from flag_all W (fun v => v ∈ active d K S ∧ U v ∉ active d K S)]
      exact first_partition H hN W U hw hu hs S
    have hb := ShellJoint.projection_triangle (table_flipLaw σ L d M) J G
      (fun f => tupleTest d K W U (chosen f)) he
    rw [(L1_eq hσ hL hd R _).2]
    simp_rw [←flag_all]
    apply hb.trans
    unfold a
    rw [← nsmul_eq_mul,← sum_const,mul_comm _ (W.card:ℝ),exp_nat_mul]
    exact sum_le_sum fun f hf =>
      tuple_bound hσ H hN M W U (chosen f) hw hsep hu hs (chosen_mem hf)
  · have hc := (Nat.cast_le (α := ℝ)).mpr (tuple_count H W U hw hs)
    push_cast at hc
    unfold a b
    rw [mul_pow,mul_comm _ (W.card:ℝ),exp_nat_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem extra_averages (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (g : Finset ↥M → ℝ) (D : Finset ↥M) :
    L1 σ d R M (fun S => g S * flag (Disjoint D S)) ≤ L1 σ d R M g := by
  have he : scaleCoeff (table σ L d M) (fun S => g S * flag (Disjoint D S)) =
      offCell (scaleCoeff (table σ L d M) g) D := by
    funext u S
    by_cases hdS : Disjoint D S <;> simp [offCell,scaleCoeff,flag,hdS]
  rw [(L1_eq hσ hL hd R _).2,(L1_eq hσ hL hd R g).2,he]
  exact off_contract (flip_scaled (table_flipLaw σ L d M) g) D

end
end Paper.RouteRectangles
