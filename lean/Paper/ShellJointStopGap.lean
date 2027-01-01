import Paper.ShellJointStop
import Paper.DepthGeometryPass
import Paper.DepthGeometryHits

/-!
# Quantitative physical geometry of the stopping rectangles

This file records the numerical statements from SM S11 beyond the weaker
separation and boundary fraction sufficient for the common cut.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real Finset FinalLayer Paper.DepthGeometry
noncomputable section

variable {L N K ℓ d j k : ℕ} {v w x y : Point} {P : Partition L (N*K) ℓ}

private theorem axis_gap {a b i t : ℕ} (hab : a+1 < b)
    (ha : axisDist K a i ≤ 49*K/100) (hb : axisDist K b t ≤ 49*K/100) :
    K ≤ 50*(t-(i+1)) := by
  have h := Nat.mul_le_mul_right K (show a+1+1 ≤ b from hab)
  rw [Nat.succ_mul] at h
  unfold axisDist at ha hb
  omega

private theorem physical_axis_gap (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (hw : w ∈ grid N)
    (hj : j ≤ 49*K/100) (hk : k ≤ 49*K/100)
    (hx : x ∈ (region P v j).sites) (hy : y ∈ (region P w k).sites)
    (b : Bool) (hb : coord b v + 1 < coord b w) :
    K*ℓ ≤ 50*(Nat.dist (coord b x) (coord b y)-1) := by
  obtain ⟨hx,hix⟩ := (mem_region P hℓ hK hv).mp hx
  obtain ⟨hy,hiy⟩ := (mem_region P hℓ hK hw).mp hy
  have h := axis_gap hb ((axis_le_block K v (P.cell x) b).trans (hix.trans hj))
    ((axis_le_block K w (P.cell y) b).trans (hiy.trans hk))
  rw [P.coord_cell,P.coord_cell] at h
  obtain ⟨_,_,hr⟩ := P.locate b _ (coord_lt b hx)
  obtain ⟨hi,hl,_⟩ := P.locate b _ (coord_lt b hy)
  have hgap := (P.gap b
    (show P.loc b (coord b x)+1 ≤ P.loc b (coord b y) by omega) hi.le).1
  have hm := Nat.mul_le_mul_right ℓ h
  rw [Nat.mul_assoc] at hm
  unfold Nat.dist
  omega

/-- Number of intervening sites on one axis, with the rational factor
0.02 cleared by multiplying by 50. -/
theorem rectangle_gap (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (hw : w ∈ grid N) (hsep : ¬touch v w)
    (hj : j ≤ 49*K/100) (hk : k ≤ 49*K/100)
    (hx : x ∈ (region P v j).sites) (hy : y ∈ (region P w k).sites) :
    ∃ b, K*ℓ ≤ 50*(Nat.dist (coord b x) (coord b y)-1) := by
  have hb : ∃ b, coord b v + 1 < coord b w ∨ coord b w + 1 < coord b v := by
    by_contra! h
    exact hsep ⟨(h true).2,(h true).1,(h false).2,(h false).1⟩
  obtain ⟨b,hb⟩ := hb
  refine ⟨b,?_⟩
  rcases hb with hb | hb
  · exact physical_axis_gap hℓ hK hv hw hj hk hx hy b hb
  · rw [Nat.dist_comm]
    exact physical_axis_gap hℓ hK hw hv hk hj hy hx b hb

theorem gap_gt_depth (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) :
    50*(2*d) < K*ℓ := by
  have h : K ≤ K*ℓ := Nat.le_mul_of_pos_right K (by omega)
  omega

/-- The exact boundary fraction in the manuscript, including its strict
upper bound at all admissible depths. -/
theorem boundary_fraction {X : Finset Point} (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : 0 < K) (hv : v ∈ grid N)
    (hp : Pass P d v X j) (hne : (record P v X j).I ≠ ∅) :
    let D := occupied P v X j
    let r := (420/100)*√((d:ℝ)/550)/ℓ
    ((boundaryCells N K v j D).card:ℝ) / D.card ≤ r ∧ r < 4/1000 := by
  let x := (d:ℝ)/550
  let ξ := record P v X j
  let D := occupied P v X j
  let b := boundaryCells N K v j D
  let F := score P v ξ
  have hl : (0:ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  obtain ⟨hx,hlo,_⟩ := scale_widths hd hℓ
  change 1 ≤ x at hx
  have hs : √x ≤ x := by
    have he := sq_sqrt (by linarith : 0 ≤ x)
    nlinarith [one_le_sqrt.mpr hx]
  obtain ⟨hF,hB⟩ := hp.resolve_left hne
  have he : ξ.k = D.card := if_neg hne
  have hfk : F ≤ (D.card:ℝ) := he ▸ score_le_count P (by omega) v ξ
  have hk : 0 < (D.card:ℝ) := lt_of_lt_of_le (by norm_num) (hF.trans hfk)
  have hbs : (b.card:ℝ) ≤ ξ.I.card := by
    have h : 0 < ℓ := by omega
    exact_mod_cast (boundary_le_signs P h hK hv (occupied_sub P h hK hv X j))
  constructor
  · rw [div_le_div_iff₀ hk hl]
    apply ((mul_le_mul_of_nonneg_right hbs hl.le).trans hB).trans
    rw [mul_comm (420/100:ℝ), show (420/100:ℝ) = 21/5 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (row_slope_bound x F)
      (sqrt_nonneg x)) hfk (le_trans (by norm_num) hF) (by positivity)
  · rw [div_lt_iff₀ hl]
    change 1320*x ≤ ℓ at hlo
    change 420/100*√x < (4/1000)*(ℓ:ℝ)
    linarith only [hs,hlo,hx]

end
end Paper.ShellJoint.Stopping
