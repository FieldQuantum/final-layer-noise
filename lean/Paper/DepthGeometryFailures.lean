import Paper.DepthGeometryCap
import Paper.DepthGeometryGrowth

/-!
# The scalar conditions at every failed stopping test
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Real Paper.DepthNumbers
variable {L N K ℓ d j : ℕ} {v : Point}

theorem inverse_nonneg (hℓ : 3 < ℓ) (k : ℕ) : 0 ≤ inverseCount ℓ k := by
  have hl : (0 : ℝ) < (ℓ : ℝ)-3 := sub_pos.mpr (by exact_mod_cast hℓ)
  have h : (ℓ : ℝ)-3 ≤ √(((ℓ : ℝ)-3)^2 + k) := by
    apply (le_sqrt hl.le (by positivity)).mpr
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

theorem inverse_mono (hℓ : 3 < ℓ) : Monotone (inverseCount ℓ) := by
  intro k l h
  have hl : (0 : ℝ) < (ℓ : ℝ)-3 := sub_pos.mpr (by exact_mod_cast hℓ)
  unfold inverseCount
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_right
  apply sqrt_le_sqrt
  gcongr


theorem inverse_equation (hℓ : 3 < ℓ) (k : ℕ) :
    let t := inverseCount ℓ k
    (k : ℝ) = t + t^2/(4*((ℓ : ℝ)-3)^2) := by
  let u := (ℓ : ℝ) - 3
  have hu : 0 < u := sub_pos.mpr (by exact_mod_cast hℓ)
  have hs := sq_sqrt (show 0 ≤ u^2 + (k:ℝ) by positivity)
  change (k : ℝ) = 2*u*(√(u^2+k)-u) + (2*u*(√(u^2+k)-u))^2 / (4*u^2)
  have he : (2*u*(√(u^2+k)-u))^2 / (4*u^2) = (√(u^2+k)-u)^2 := by
    field_simp
    ring
  rw [he]
  nlinarith



theorem scale_widths (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) :
    let x := (d : ℝ)/550
    1 ≤ x ∧ 1320*x ≤ ℓ ∧ (ℓ:ℝ) ≤ 1321*x := by
  have h₁ : 550 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₂ : 12*(d:ℝ) ≤ 5*ℓ := by exact_mod_cast (by omega : 12*d ≤ 5*ℓ)
  have h₃ : 5*(ℓ:ℝ) ≤ 12*d + 4 := by exact_mod_cast (by omega : 5*ℓ ≤ 12*d + 4)
  dsimp only
  exact ⟨by linarith,by linarith,by linarith⟩

theorem width_number (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hu : j ≤ 49*K/100) :
    (((K+2*j)*(ℓ+3) : ℕ) : ℝ) ≤ 487872000*((d:ℝ)/550)^2 := by
  obtain ⟨hx,_,hl⟩ := scale_widths hd hℓ
  have hj : 100*(j : ℝ) ≤ 49*K := by exact_mod_cast (by omega : 100*j ≤ 49*K)
  have hk : (K:ℝ) = 140*ℓ := by exact_mod_cast hK
  have hh : (K:ℝ)+2*j ≤ (198/100)*140*1321*((d:ℝ)/550) := by linarith
  have ht : (ℓ : ℝ)+3 ≤ 1324*((d:ℝ)/550) := by linarith
  push_cast
  apply (mul_le_mul hh ht (by positivity) (by positivity)).trans
  linarith only [sq_nonneg ((d:ℝ)/550)]


theorem region_upper (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hv : v ∈ grid N)
    (hu : j ≤ 49*K/100) (b : Bool) :
    (((region P v j).axis b).card:ℝ) ≤ 487872000*((d:ℝ)/550)^2 := by
  apply le_trans _ (width_number hd hℓ hK hu)
  have hk : 0 < K := by omega
  exact_mod_cast (region_width P (by omega) hk hv j b).2.trans
    (Nat.mul_le_mul_right _ (window_width hk hv j b).2)



theorem cap_bounds (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    100000000*((d:ℝ)/550)^2 ≤ cap L (region P v j) ∧
    cap L (region P v j) ≤ 487872000*((d:ℝ)/550)^2 := by
  obtain ⟨hl,ht,_⟩ := perimeter_bounds P (by omega) (by omega) hN hv hj hu
  have hp : commonPad L (region P v j) j ≤ 2*j := by unfold commonPad; split <;> omega
  have hr := ht.trans (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_right (ℓ+3) (Nat.add_le_add_left hp K)))
  obtain ⟨_,hlo,_⟩ := scale_widths hd hℓ
  have h₁ : 2*((K : ℝ)*ℓ) ≤ perimeter L (region P v j) := by exact_mod_cast hl
  have h₂ : (perimeter L (region P v j):ℝ) ≤ 4*(((K+2*j)*(ℓ+3) : ℕ) : ℝ) := by
    exact_mod_cast hr
  have h₃ := pow_le_pow_left₀ (by positivity) hlo 2
  have hh : (K:ℝ) = 140*ℓ := by exact_mod_cast hK
  rw [hh] at h₁
  unfold cap
  constructor
  · nlinarith only [h₁,h₃,sq_nonneg ((d:ℝ)/550)]
  · linarith only [h₂,width_number hd hℓ hK hu,sq_nonneg ((d:ℝ)/550)]



theorem last_row {x F : ℝ} (hx : 1 ≤ x) (hf : 100000000*x^2 ≤ F) :
    rowAt x F = table .b10 := by
  have h₁ : 100000000 ≤ F/x^2 :=
    (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < x))).mpr hf
  unfold rowAt bandAt
  split_ifs <;> first | linarith | rfl

theorem cap_pass {x : ℝ} (hx : 1 ≤ x) (V : Box) (I : Finset Incidence)
    (hf : 100000000*x^2 ≤ cap L V) (hI : I.card * ℓ ≤ perimeter L V) :
    10000 ≤ cap L V ∧ (I.card:ℝ)*ℓ ≤ √x * ((rowAt x (cap L V)).p : ℝ) * cap L V := by
  have h₁ : 1 ≤ x^2 := one_le_pow₀ hx
  have hc : 10000 ≤ cap L V := by linarith
  refine ⟨hc,?_⟩
  rw [last_row hx hf]
  have he : (((table .b10).p):ℝ) = 21/5 := by norm_num [table]
  rw [he]
  have hp : (I.card : ℝ)*ℓ ≤ perimeter L V := by exact_mod_cast hI
  have hs : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hlo := mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ cap L V)
  unfold cap at *
  linarith



theorem failed_test (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100)
    (X : Finset Point) (hf : ¬ Pass P d v X j) :
    let t := inverseCount ℓ (occupied P v X j).card
    let B := (record P v X j).I.card
    let x := (d:ℝ)/550
    0 < B ∧ t < 487872000*x^2 ∧
      (10000 ≤ t → Real.sqrt x * (rowAt x t).p * t < (B:ℝ)*ℓ) := by
  let ξ := record P v X j
  let t := inverseCount ℓ (occupied P v X j).card
  let x := (d:ℝ)/550
  let V := region P v j
  have hn : ξ.I ≠ ∅ := fun he => hf (Or.inl he)
  have hm : ξ.k = (occupied P v X j).card := if_neg hn
  have he : score P v ξ = min t (cap L V) := by
    rw [score,hm]
    rfl
  have hp : ¬ (10000 ≤ score P v ξ ∧ (ξ.I.card:ℝ)*ℓ ≤
      √x * (rowAt x (score P v ξ)).p * score P v ξ) := fun h => hf (Or.inr h)
  rw [he] at hp
  obtain ⟨hlo,hhi⟩ := cap_bounds P hd hℓ hK hN hv hj hu
  have ht : t < cap L V := by
    by_contra! hg
    rw [min_eq_right hg] at hp
    have hsub := record_incidence_sub P (by omega) (by omega) hv X j
    exact hp (cap_pass (scale_widths hd hℓ).1 V ξ.I hlo
      (incidence_perimeter P (by omega) (by omega) hv hsub))
  rw [min_eq_left ht.le] at hp
  exact ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hn),ht.trans_le hhi,
    fun hh => lt_of_not_ge fun hg => hp ⟨hh,hg⟩⟩


end

end Paper.DepthGeometry
