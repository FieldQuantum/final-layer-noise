import Paper.WholeCostDistance
import Paper.GroupCostPair

/-!
# Physical distance shells for general group partitions

SM S4, lines 1633–1642, and S11, line 3296. The row and column cuts may
be different. The pair estimate has distance exponent one, so for β ≥ 1
the stated minimum for λ is 1/(2D). No window-size hypothesis enters
the sum over physical sites.
-/
set_option autoImplicit false
namespace Paper.RouteReveal
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.GroupOrder Paper.GroupCost Paper.BandClosure
open Paper.CoarseGrid (natDist natDist_comm)
open Paper.WholeCost (radius shell_card)
noncomputable section

variable {L N D w : ℕ}

/-- Maximum coordinate distance on the group grid. -/
def separation (G : Partition L N D) (i j : Site L) : ℕ :=
  max (natDist (blockOf G i).1 (blockOf G j).1)
      (natDist (blockOf G i).2 (blockOf G j).2)

theorem span (G : Partition L N D) (i j : Site L) :
    spanAtLeast (blockOf G i) (blockOf G j) (separation G i j) := by
  unfold separation
  rcases max_choice (natDist (blockOf G i).1 (blockOf G j).1)
      (natDist (blockOf G i).2 (blockOf G j).2) with h|h
  · rw [h]
    refine ⟨true,?_⟩
    simp only [coord,↓reduceIte,natDist]
    omega
  · rw [h]
    refine ⟨false,?_⟩
    simp only [coord,Bool.false_eq_true,↓reduceIte,natDist]
    omega

private theorem axis_le (G : Partition L N D) (b : Bool) (i j : Fin L) {R : ℕ}
    (hr : natDist (G.loc b i) (G.loc b j) ≤ R) : natDist i j ≤ D*(R+1) := by
  have step (x y : Fin L) (h : natDist (G.loc b x) (G.loc b y) ≤ R) :
      y.val ≤ x.val + D*(R+1) := by
    obtain ⟨hx,hx₀,_⟩ := G.locate b _ x.isLt
    obtain ⟨hy,_,hy₁⟩ := G.locate b _ y.isLt
    by_cases hp : G.loc b x ≤ G.loc b y+1
    · have hs := (G.gap b hp hy).2
      have hm := Nat.mul_le_mul_left D
        (show G.loc b y+1-G.loc b x ≤ R+1 by unfold natDist at h; omega)
      omega
    · have hs := G.monotone b (le_of_not_ge hp) hx.le
      omega
  have h₁ := step i j hr
  have h₂ := step j i ((natDist_comm _ _).le.trans hr)
  unfold natDist
  omega

theorem radius_le (G : Partition L N D) (i j : Site L) :
    radius i j ≤ D * (separation G i j+1) :=
  max_le (axis_le G true i.1 j.1 (le_max_left _ _))
    (axis_le G false i.2 j.2 (le_max_right _ _))

theorem rate_min (hD : 1 ≤ D) {β : ℝ} (hβ : 1 ≤ β) :
    min (1/(2*(D:ℝ))) (β/D) = rate D := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  rw [rate,min_eq_left]
  rw [div_le_div_iff₀ (by positivity) hd]
  nlinarith

/-- The factor remaining after pulling out the window exponential.
The sum is valid at edges and corners since the shell bound is an upper bound. -/
theorem weighted_shells (hD : 1 ≤ D) (i : Site L) (S : Finset (Site L))
    (hS : ∀ j ∈ S, 0 < radius i j) :
    ∑ j ∈ S, exp (-rate D * radius i j) ≤
      8 * (exp (-rate D) / (1-exp (-rate D))^2) := by
  have hr : ‖exp (-rate D)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_neg_of_pos (rate_pos hD)
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hr
  let R := S.image (radius i)
  have hm (j : Site L) (hj : j ∈ S) : radius i j ∈ R := mem_image_of_mem _ hj
  rw [← sum_fiberwise_of_maps_to (g := radius i) hm]
  have hb := hs.summable.sum_le_tsum R (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [Finset.mul_sum]
  refine sum_le_sum fun r hr' => ?_
  have hp : 0 < r := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr'
    exact hS j hj
  rw [sum_congr rfl (show ∀ j ∈ S.filter (fun j => radius i j = r),
    exp (-rate D*radius i j) = exp (-rate D*r) from fun _ h => by rw [(mem_filter.mp h).2]),
    sum_const,nsmul_eq_mul,← mul_assoc,← exp_nat_mul,mul_comm (-rate D)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card i S hp) (exp_pos _).le

/-- Direct tail for the distance term with c₀ = 1. -/
theorem distance_tail (G : Partition L N D) (i : Site L) (S : Finset (Site L))
    (hw : ∀ j ∈ S, w < radius i j) :
    ∑ j ∈ S, exp (-(separation G i j:ℝ)) ≤
      8 * exp 1 * exp (-rate D*w) * (exp (-rate D) / (1-exp (-rate D))^2) := by
  have hd : (0:ℝ) < D := by exact_mod_cast G.positive
  have hstep (j : Site L) (hj : j ∈ S) :
      exp (-(separation G i j:ℝ)) ≤ exp 1 * exp (-rate D*w) * exp (-rate D*radius i j) := by
    have h₁ : (radius i j:ℝ) ≤ D * ((separation G i j:ℝ)+1) := by
      exact_mod_cast radius_le G i j
    have h₂ : 2 * rate D * radius i j ≤ (separation G i j:ℝ)+1 := by
      rw [rate,← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [h₁]
    have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hw j hj).le) (rate_pos G.positive).le
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [h₂,h₃]
  refine (sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (weighted_shells G.positive i S
    (fun j hj => (Nat.zero_le _).trans_lt (hw j hj))) (by positivity)).trans_eq (by ring)

def distanceCoefficient (D : ℕ) : ℝ :=
  144*exp 1 * (8*exp 1) * (exp (-rate D)/(1-exp (-rate D))^2)

theorem distance_sum (G : Partition L N D) {i : Site L} {S : Finset (Site L)}
    (hw : ∀ j ∈ S, w < radius i j) :
    144*exp 1 * ((N:ℝ)^2 * ∑ j ∈ S, exp (-(separation G i j:ℝ))) ≤
      distanceCoefficient D * (sites L * exp (-rate D*w)) := by
  have hn : (N:ℝ)^2 ≤ sites L := by
    rw [sites,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (grid_bounds G).1) 2
  unfold distanceCoefficient
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hn (distance_tail G i S hw)
    (sum_nonneg fun _ _ => (exp_pos _).le) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring)

end
end Paper.RouteReveal
